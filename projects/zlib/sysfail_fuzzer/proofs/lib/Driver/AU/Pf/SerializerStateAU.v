(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Module G := ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Module ZG := SerializerGeometryAU.
Section Frame.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
    (RNG : footprint) (SPF f S lo W : Z).
Let sp := SPF + -160.
Let q := shadow_of f.
Let QS := shadow_of S.
Let BL := fb f :: LB.
Let win := ZG.child L SPF S lo.
Let writes := ZG.writes L SPF S lo.
Let N := ZG.geom SPF f S lo W.
Variable initial : mem.
Variable hdr : word.
Variable sav : list cell.
Hypothesis saved_length : Z.of_nat (cells_size sav) = 104.
Definition scalar := gz_scalar_preSAU AI L st BL RNG S QS sp lo W.
Record frame (s : list Z) (m : mem) : Prop := {
  scalar_at : scalar s m;
  kept : A_serKeptA.ser_keepA LB writes initial m;
  mono : wmono psegsAUS initial m;
  fake_header : rw_cells psegsAUS m f [C8 hdr];
  fake_tail : rw_cells psegsAUS m (f+504) [C8 (wz (AFake_iface.fflag L 3 f))];
  saves : rw_cells psegsAUS m (SPF + -104) sav
}.
Lemma start : scalar [] initial -> rw_cells psegsAUS initial f [C8 hdr] ->
  rw_cells psegsAUS initial (f+504) [C8 (wz (AFake_iface.fflag L 3 f))] ->
  rw_cells psegsAUS initial (SPF + -104) sav -> frame [] initial.
Proof. intros; constructor; auto using wmono_refl, A_serKeptA.ser_keep_refl. Qed.

Hypothesis F64 : f mod 64=0.
Hypothesis GE : N.
Hypothesis PROT : ZG.protect L LB SPF f S lo.
Local Ltac geometry := unfold N,ZG.geom,G.gz_geom_data in GE; unfold ZG.ranges in *; lia.
Lemma raw D m m' s s' : frame s m -> munch D m m' -> wmono psegsAUS m m' ->
  mem_inv psegsAUS m' -> A_serU32A.scellsA m' S s' ->
  Forall (fun i : Z*Z => ZG.ranges SPF f S (fst i) (snd i)) D -> frame s' m'.
Proof.
  intros [P K WM HD TL SV] M WM' MI SC FR.
  assert (A : forall a n, (forall l u, ZG.ranges SPF f S l u -> a+n<=l \/ u<=a) -> disjoint_from D a n)
    by (intros a n; apply ZG.away with (SPF:=SPF)(f:=f)(S:=S); assumption).
  constructor.
  - eapply G.gz_rebuild with (m:=m) (s:=s) (D:=D); try eassumption.
    + apply ZG.client with (SPF:=SPF)(S:=S)(lo:=lo)(W:=W); assumption.
    + apply A. intros. clear - GE H. geometry.
    + apply A. intros. clear - GE H. geometry.
    + apply A. intros. clear - GE H. geometry.
    + apply A. intros. clear - GE H. geometry.
    + apply A. intros. clear - GE H. geometry.
    + apply A. intros. clear - GE H. geometry.
  - eapply A_serKeptA.ser_keep_stepA; [exact K|exact M|].
    intros x XR XK. eapply ZG.outside_writes; [exact FR|exact (PROT x XR XK)].
  - eapply wmono_trans; eassumption.
  - eapply rw_cells_transport;[exact HD|exact M|exact WM'|]. change (disjoint_from D f 8).
    apply A. intros; clear - GE H; geometry.
  - eapply rw_cells_transport;[exact TL|exact M|exact WM'|]. change (disjoint_from D (f+504) 8).
    apply A. intros; clear - GE H; geometry.
  - eapply rw_cells_transport;[exact SV|exact M|exact WM'|]. rewrite saved_length.
    apply A. intros; clear - GE H; geometry.
Qed.
Lemma child_cell m m' s a cs : scalar s m -> rw_cells psegsAUS m a cs ->
  munch win m m' -> FrameA.fk_keep BL m m' ->
  (f<=a /\ a+Z.of_nat (cells_size cs)<=f+512) \/
  (q<=a /\ a+Z.of_nat (cells_size cs)<=q+64) \/
  (sp<=a /\ a+Z.of_nat (cells_size cs)<=SPF) ->
  rw_cells psegsAUS m' a cs.
Proof.
  intros P C M FK D. eapply A_serKeptA.ser_kept_cells; [exact C|exact M|exact FK|]. destruct D as [D|[D|D]].
  - intros x X. eapply (A_serKeptA.ser_kept_blk BL win (fb f));[left;reflexivity|]. cbn [ABase.ab_addr ABase.ab_size]. change (f<=x<f+512). lia.
  - intros x X. eapply (A_serKeptA.ser_kept_fshr BL win 3 f (AFake_iface.fk_fsize 3) 64);
      [left;reflexivity|clear - F64;Z.div_mod_to_equations;lia|reflexivity|change (q<=x<q+64);lia].
  - intros x X. left. unfold win,ZG.child,A_vnvA.vnv_entW;cbn [app outside].
    destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _ & FKR & _).
    pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & FI & FE).
    pose proof (@ATOP_lo rc) as AL. clear - GE D X FI FE FKR AL. unfold N,ZG.geom,G.gz_geom_data in GE. try unfold sp in *;try unfold q in *;try unfold QS in *.
    unfold AFake_iface.FAKESZ,ABase.ablk,ABase.KLS,ABase.AIMG_HI in *. rewrite !ShzArithA.shadow_of_div in *. unfold SHB in *.
    repeat split;try exact I;Z.div_mod_to_equations;lia.
Qed.
Lemma child_step m m' s s' : frame s m -> scalar s' m' -> munch win m m' ->
  FrameA.fk_keep BL m m' -> wmono psegsAUS m m' -> frame s' m'.
Proof.
  intros [P K WM HD TL SV] P' M FK WM'. constructor.
  - exact P'.
  - eapply A_serKeptA.ser_keep_callA; [exact K|exact M|exact FK|intros x H;exact (proj2 H)|intros;right;assumption].
  - eapply wmono_trans; eassumption.
  - eapply (child_cell _ _ _ _ _ P HD M FK). left. change (f<=f /\ f+8<=f+512). lia.
  - eapply (child_cell _ _ _ _ _ P TL M FK). left. change (f<=f+504 /\ f+504+8<=f+512). lia.
  - eapply (child_cell _ _ _ _ _ P SV M FK). right;right. rewrite saved_length. unfold sp. lia.
Qed.
End Frame.
