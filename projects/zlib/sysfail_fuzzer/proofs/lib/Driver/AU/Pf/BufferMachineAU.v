(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzBufferWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU GzRepsCKeepAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation footprint := ExecF.footprint.
#[local] Abbreviation rng := ExecF.rng.
#[local] Abbreviation gd := GzRepsCAU.gz_defrepCA.
#[local] Abbreviation gi := GzRepsCAU.gz_infrepCA.
#[local] Abbreviation rh := GzRhinvCAU.gz_rhinvCA.
#[local] Abbreviation wh := (GzCallAU.gz_whinvA psegsAUS).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require BufferCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferStmtP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferRepresentationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.

Lemma buffer_cells (m : mem) L p g :
  GzLeafStateAU.gzrepA gd gi m L p g -> 0<p -> p+248<=2^64 ->
  GzBufferStmtP.gzbuffer_cells psegsAUS m p (gz_mode g) (gz_size g).
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
          _ & CEL & _ & _ & _ & _ & R & _) HP TOP.
  destruct R as (_ & _ & MD & _ & SZ & _).
  split; [exact HP|]. split; [exact TOP|]. split; [exact MD|]. split;[exact SZ|].
  split; [exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 CEL)|].
  split; [exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 7 1 CEL)|].
  exists (Z_to_bv 64 (gz_want g)). exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 8 1 CEL).
Qed.

Section Call.
  Context {rc : runConstT}.
  Lemma survive_stack (m m' : mem) L p g LB lo sp :
    GzLeafStateAU.gz_handle_invA gd gi rh wh m L p g -> GzStateBlkA.gz_in_heapA L g LB ->
    (forall k, In k LB -> 0<=LibBlkMapA.ab3_addr k /\ 0<=LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) ->
    p+248<=ATOP -> ATOP <= lo -> lo<=sp-16 ->
    munch [(sp-16,sp)] m m' -> wmono psegsAUS m m' -> GzLeafStateAU.gz_handle_invA gd gi rh wh m' L p g.
  Proof.
    intros (REP & RHI & WHI) IH HB PB LT ST MU WM. split.
    - eapply (GzLeafStateAU.gzrepA_stk_chg gd gi m m' L p g LB lo sp
        (GzLeafKeepAU.gz_defrep_frame_of_keepA gd GzRepsCKeepAU.gz_defrepCA_keepA)
        (GzLeafKeepAU.gz_infrep_frame_of_keepA gi GzRepsCKeepAU.gz_infrepCA_keepA) REP IH HB LT WM).
      intros x HX. apply MU. cbn [outside]; split; [lia|exact I].
    - split;[exact RHI|]. intros MD. destruct (WHI MD) as (HV & WK & CW).
      split;[exact HV|]. split; [exact WK|]. intros SZ.
      destruct (CW SZ) as (b & bs & k & E1 & E2 & C). exists b, bs, k.
      split;[exact E1|]. split; [exact E2|]. eapply rw_cells_transport; [exact C | exact MU | exact WM |].
      change ((p+136+8<=sp-16 \/ sp<=p+136) /\ True). split;[left;lia|exact I].
  Qed.

  Lemma native_call (RNG : footprint) (Q : machine_state -> Prop) (p lo sz : Z) (m : mem)
      (fr : bvmap 5 word) (fc : bv 32) L LB g
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned x2) -> lo+16<=bv_unsigned x2 -> ATOP<=lo ->
    rng RNG lo (bv_unsigned x2-lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    0<=sz<=2^31 -> (sz<>2^31 -> sz<=65536) -> 0<p -> p+248<=ATOP ->
    shbase_ok psegsAUS m -> GzHandleSAU.gz_blkA m p -> GzHandleSAU.gz_fpA RNG p ->
    GzLeafStateAU.gz_handle_invA gd gi rh wh m L p g -> GzStateBlkA.gz_in_heapA L g LB ->
    (forall k, In k LB -> 0<=LibBlkMapA.ab3_addr k /\ 0<=LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) ->
    (forall m' rv g' (a1 a2 a3 a4 a5 : word),
       (rv,g') = GzBufferS.gzbuffer_m g sz -> (rv = 0 \/ rv = -1) ->
       gz_blks g'=gz_blks g -> gz_mode g'=gz_mode g -> (forall s, GzBoundS.gz_runU s g -> GzBoundS.gz_runU s g') ->
       GzLeafStateAU.gz_handle_invA gd gi rh wh m' L p g' ->
       munch [(p+44,p+48);(bv_unsigned x2-16,bv_unsigned x2)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned x2) ->
       ExecF.evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             fr (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (sx32 (Z_to_bv 64 sz)) x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          fr (Z_to_bv 64 AddrAUS.f_gzbuffer) fc None m (seg_rom psegsAUS)).
  Proof.
    intros MI ST SL LOT SFP IFP SZ CAP HP PT SH GB GF HI IH HB POST.
    pose proof (@ATOP_hi rc) as AH; unfold ATOP_MAX in AH.
    eapply (BufferCombined.lower RNG _ p (gz_mode g) (gz_size g) sz lo m fr fc);
      [exact MI|exact ST|exact SL|exact LOT|exact SFP|exact IFP|lia| | |].
    - right; split; [apply (buffer_cells m L p g (proj1 HI) HP);lia|].
      split; [exact SH|]. split; [exact GB|]. split;[exact GF|left;lia].
    - intros m' a1 a2 a3 a4 a5 NS MU WM MI' ST'.
      eapply (POST m' _ g a1 a2 a3 a4 a5).
      + unfold GzBufferS.gzbuffer_m, GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret in *. cbv zeta.
        rewrite (proj2 (Z.eqb_neq p 0)) in * by lia. rewrite NS. reflexivity.
      + unfold GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc.
        repeat match goal with |- context[if ?c then _ else _] => destruct c end; first [left;reflexivity|right;reflexivity].
      + reflexivity.
      + reflexivity.
      + intros s H;exact H.
      + exact (survive_stack m m' L p g LB lo (bv_unsigned x2) HI IH HB PT LOT ltac:(lia) MU WM).
      + intros x HX. apply MU. exact (proj2 HX).
      + exact WM.
      + exact MI'.
      + exact ST'.
    - intros m' a1 a2 a3 a4 a5 Y CW MU WM MI' ST'.
      assert (RC : GzBufferS.gzbuffer_rc (gz_mode g) (gz_size g) sz = 0).
      { unfold GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret in Y.
        rewrite (proj2 (Z.eqb_neq p 0)) in Y by lia. apply Z.eqb_eq;exact Y. }
      assert (SC : gz_size g=0 /\ sz<2^31).
      { revert RC. unfold GzBufferS.gzbuffer_rc.
        destruct (negb ((gz_mode g =? GZ_WRITE) || (gz_mode g =? GZ_READ))); [discriminate|].
        destruct (Z.leb_spec (2^31) sz);[discriminate|].
        destruct (Z.eqb_spec (gz_size g) 0); cbn [negb];[intros;split;assumption|discriminate]. }
      destruct SC as (G0 & S31).
      assert (VR : 8<=GzBufferS.gzbuffer_want sz<=65536).
      { specialize (CAP ltac:(lia)). unfold GzBufferS.gzbuffer_want. destruct (Z.ltb_spec 8 sz);lia. }
      apply (POST m' 0 (gz_set_want (GzBufferS.gzbuffer_want sz) g) a1 a2 a3 a4 a5).
      + unfold GzBufferS.gzbuffer_m. cbv zeta. rewrite RC. reflexivity.
      + left;reflexivity.
      + reflexivity.
      + reflexivity.
      + intros s H;exact H.
      + eapply (BufferRepresentationAU.set_want m m' L p g _ lo (bv_unsigned x2) LB HI IH HB); try assumption;lia.
      + exact MU.
      + exact WM.
      + exact MI'.
      + exact ST'.
  Qed.
End Call.
