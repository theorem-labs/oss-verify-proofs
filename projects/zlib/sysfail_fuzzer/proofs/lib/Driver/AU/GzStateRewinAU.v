(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
 
 
Lemma buf_okA_sub : forall (m : mem) (L : N -> option ablk3) o a lo hi lo' hi',
  GzStateAU.buf_okA m L o a lo hi -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> GzStateAU.buf_okA m L o a lo' hi'.
Proof.
  intros m L o a lo hi lo' hi' H H1 H2 H3. destruct o as [[b s]|]; [|exact I].
  destruct H as (Hblk & [H0 H01] & Hh & (j1 & j2 & Hc) & Hsh).
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HS & Hj2 & _).
  split; [exact Hblk|]. split; [lia|]. split; [lia|]. split; [|exact Hsh].
  assert (LW : length (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2) = length s) by (rewrite !length_app; lia).
  pose proof (GzStateP.slice_window s lo hi lo' hi' j1 j2 H0 H1 H2 H3 Hh Hj1) as SW.
  exists (firstn (Z.to_nat lo') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2)),
         (skipn (Z.to_nat hi') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2)).
  apply (InitMem.rw_cells_recast psegsAUS m a _ _ Hc).
  - cbn [cells_wf cell_wf]. rewrite <- SW. rewrite !length_firstn, !length_skipn, LW. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite <- SW.
    replace (skipn (Z.to_nat hi') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2))
      with (skipn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2)))
      by (rewrite skipn_skipn; f_equal; lia).
    rewrite firstn_skipn. rewrite firstn_skipn. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma buf_okA_empty : forall (m : mem) (L : N -> option ablk3) o a lo hi,
  GzStateAU.buf_okA m L o a lo hi -> GzStateAU.buf_okA m L o a 0 0.
Proof.
  intros m L o a lo hi H. destruct o as [[b s]|]; [|exact I].
  destruct H as (Hblk & [H0 H01] & Hh & (j1 & j2 & Hc) & Hsh).
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HS & Hj2 & _).
  split; [exact Hblk|]. split; [lia|]. split; [lia|]. split; [|exact Hsh].
  exists [], (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2).
  apply (InitMem.rw_cells_recast psegsAUS m a _ _ Hc).
  - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    rewrite !length_app. lia.
  - cbn [cells_bytes cbytes]. change (GzStateP.zbytes (gz_slice s 0 0)) with (@nil byte). cbn [app].
    rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma buf_okA_rewin : forall (m : mem) (L : N -> option ablk3) o a old new,
  GzStateAU.buf_okA m L o a (fst old) (snd old) -> GzStateP.gz_win_in old new ->
  GzStateAU.buf_okA m L o a (fst new) (snd new).
Proof.
  intros m L o a old new H [E|(H1 & H2 & H3)].
  - rewrite E. exact (buf_okA_empty _ _ _ _ _ _ H).
  - exact (buf_okA_sub _ _ _ _ _ _ _ _ H H1 H2 H3).
Qed.

 
 
 
Section GzStateRewinA.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma gzrestA_rewin_out : forall (m : mem) (L : N -> option ablk3) p g g' pa ma ia oa,
    GzStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa ->
    gz_path_blk g' = gz_path_blk g -> gz_path g' = gz_path g -> gz_msg g' = gz_msg g -> gz_err g' = gz_err g ->
    gz_in g' = gz_in g -> gz_out g' = gz_out g -> gz_size g' = gz_size g -> gz_in_live g' = gz_in_live g ->
    gz_strm g' = gz_strm g -> GzStateP.gz_win_in (gz_out_live g) (gz_out_live g') ->
    GzStateAU.gzrestA gz_defrep gz_infrep m L p g' pa ma ia oa.
  Proof.
    intros m L p g g' pa ma ia oa (Hpb & Hpc & Hpsh & Hm & Hb & Hs) E1 E2 E3 E4 E5 E6 E7 E8 E9 Hw.
    unfold GzStateAU.gzrestA, GzStateAU.msg_okA, GzStateP.gz_bufs, GzStateAU.gz_strm_okA in *.
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9.
    split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hm|]. split; [|exact Hs].
    intros Hb2. destruct (Hb Hb2) as [Hi Ho]. split; [exact Hi|].
    exact (buf_okA_rewin _ _ _ _ _ _ Ho Hw).
  Qed.
End GzStateRewinA.
