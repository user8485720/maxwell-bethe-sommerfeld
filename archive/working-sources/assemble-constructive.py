"""Emit the historical assembly to stdout from the archived manuscript fragments."""
from pathlib import Path
import sys

w = Path(__file__).resolve().parent
base = (w.parent / "manuscripts" / "maxwell-3d-counterexample.tex").read_text()
preamble=base[:base.index(r"\begin{document}")].replace("A proposed counterexample to the three-dimensional Maxwell Bethe--Sommerfeld conjecture","A continuous scalar dielectric with infinitely many complete Maxwell gaps")
sep=base[base.index(r'\heading{Separating both Maxwell'):base.index(r'\heading{Excluding energies at the three')].strip()
sep=sep.replace(r'All potentials in the construction have \(\max_i\|V_i\|_\infty<1/100\).',r'For this lemma assume \(\max_i\|V_i\|_\infty\le1/32\).')
sep=sep.replace(r'All potentials in the construction have',r'For this lemma assume')
# The estimates only need smoothness and strict positivity of B and D.
sep=sep.replace('Once '+r'\(E\)'+' is chosen, the dielectric is fixed as '+r'\(\varepsilon=D/E\)'+'.',r'The permittivity at this test is $D/E$. In Section 3 the inputs $V_i$ of this lemma are scaled by $E$, so that $D/E$ is the same material throughout the energy window.')
grating=(w/'quantitative-gratings.tex').read_text().split(r'\subsection*{A period bound')[0]
grating=grating[grating.index(r'\subsection*{Uniform one-dimensional'):]
grating=grating.replace(r'\subsection*{Uniform one-dimensional thinning with specified blocks}',r'\section{A grating for both signs of the coupling}')
grating=grating.replace(r'There are $D=m+2$ elements.',r'Use the normalized smooth bump proportional to $\exp[-1/(1-t^2)]$ on $|t|<1$, zero outside, for the mollifier after rescaling. There are $D=m+2$ elements.')
grating=grating.replace('All profiles are evaluated in their original spatial phase.',r'For a definite interpolation at fractional cell position $t$, use the cumulative distribution of the same bump evaluated at $4t-2$. All profiles are evaluated in their original spatial phase.')
transfer=(w/'smooth-effective-transfer.tex').read_text().replace('on the unit cubic torus','on a cubic torus of integer period').replace('on the unit cell','on the period cell')
induct=(w/'constructive-induct.tex').read_text()
induct=induct.replace('Such tolerances follow from the finite-window\nstability proved in the scalar realization.', 'Such tolerances follow from the finite-window\nstability just proved.')
body='\n\n'.join([preamble+r'\begin{document}',(w/'constructive-front.tex').read_text(),sep,grating,(w/'fixed-energy-cover.tex').read_text(),transfer,(w/'constructive-bridge.tex').read_text(),induct,r'\end{document}'])
sys.stdout.write(body+'\n')
