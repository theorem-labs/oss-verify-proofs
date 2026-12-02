(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzInitPfAU GzipInitFieldsAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation segs := DAUSImg.psegsAUS.

Section Output.
  Context {rc : runConstT}.
  Lemma setup : forall (RNG : footprint) (Q : machine_state -> Prop) (p want outp sp : Z) m
      (F : bvmap 5 word) (fc : bv 32) (ni sz ao no nx : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> mem_inv segs m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells segs m (p + 64) [C4 (wz 0)] -> rw_cells segs m (p + 136) [C8 ni] ->
    rw_cells segs m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    rw_cells segs m (p + 40) [C4 sz] -> rw_cells segs m (p + 168) [C4 ao] ->
    rw_cells segs m (p + 56) [C8 (wz outp)] -> rw_cells segs m (p + 160) [C8 no] ->
    rw_cells segs m (p + 8) [C8 nx] ->
    (forall m',
      munch [(p + 136,p + 144);(p + 40,p + 44);(p + 168,p + 172);(p + 160,p + 168);(p + 8,p + 16)] m m' ->
      wmono segs m m' -> mem_inv segs m' -> gz_blkA m' p ->
      rw_cells segs m' (p + 64) [C4 (wz 0)] -> rw_cells segs m' (p + 136) [C8 (wz 0)] ->
      rw_cells segs m' (p + 44) [C4 (wz want)] -> rw_cells segs m' (p + 40) [C4 (wz want)] ->
      rw_cells segs m' (p + 168) [C4 (wz want)] -> rw_cells segs m' (p + 56) [C8 (wz outp)] ->
      rw_cells segs m' (p + 160) [C8 (wz outp)] -> rw_cells segs m' (p + 8) [C8 (wz outp)] ->
      evtF segs RNG Q (gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (p + 8)) (wz outp) a3 a4 a5 a6 a7
        (wz (p + 64)) s3 (wz (p + 136)) s5 (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_620 fc m')) ->
    evtF segs RNG Q (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7
        (wz (p + 64)) s3 (wz (p + 136)) s5 (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_172 fc m).
  Proof.
    intros until t6. intros IMG MI P0 BLK FP CDI CNI CWT WR CSZ CAO COUT CNO CNX K.
    eapply (field_172AU RNG _ p want 0 sp m F fc ni sz);
      [exact IMG | exact MI | exact P0 | exact BLK | exact FP | exact CNI | exact CWT | exact WR | exact CSZ | exact CDI | lia |].
    intros m1 MU1 WM1 MI1 BLK1 CNI1 CWT1 CSZ1 CDI1. split; [|intros NE; contradiction].
    intros _ y0 y2. eapply (field_524AU RNG _ p want outp sp m1 F fc ao no nx);
      [exact IMG | exact MI1 | exact P0 | exact BLK1 | exact FP | | | | |].
    1-4: eapply rw_cells_transport; [eassumption | exact MU1 | exact WM1 | cbn; repeat split; lia].
    intros m2 MU2 WM2 MI2 BLK2 CAO2 COUT2 CNO2 CNX2. apply K.
    - eapply munch_trans; eapply munch_weaken; [|exact MU1| |exact MU2];
        cbn; intros x H; cbn [outside] in *; tauto.
    - exact (wmono_trans _ _ _ _ WM1 WM2).
    - exact MI2.
    - exact BLK2.
    - eapply rw_cells_transport; [exact CDI1 | exact MU2 | exact WM2 | cbn; repeat split; lia].
    - eapply rw_cells_transport; [exact CNI1 | exact MU2 | exact WM2 | cbn; repeat split; lia].
    - eapply rw_cells_transport; [exact CWT1 | exact MU2 | exact WM2 | cbn; repeat split; lia].
    - eapply rw_cells_transport; [exact CSZ1 | exact MU2 | exact WM2 | cbn; repeat split; lia].
    - exact CAO2.
    - exact COUT2.
    - exact CNO2.
    - exact CNX2.
  Qed.
End Output.
