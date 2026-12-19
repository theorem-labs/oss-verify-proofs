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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg GzCallA GzStateA GzStateRebuildA GzStateKeepA GzRepsCKeepA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation footprint := ExecF.footprint.
#[local] Abbreviation rng := ExecF.rng.
#[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
#[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
#[local] Abbreviation rh := GzRhinvCA.gz_rhinvCA.
#[local] Abbreviation wh := (GzCallA.gz_whinvA psegsAS).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require BufferAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferStmtP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.

Lemma buffer_cells (m : mem) L p g :
  GzStateA.gzrepA gd gi m L p g -> 0<p -> p+248<=2^64 ->
  GzBufferStmtP.gzbuffer_cells psegsAS m p (gz_mode g) (gz_size g).
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
          _ & CEL & _ & _ & _ & _ & R & _) HP TOP.
  destruct R as (_ & _ & MD & _ & SZ & _).
  split; [exact HP|]. split; [exact TOP|]. split; [exact MD|]. split;[exact SZ|].
  split; [exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 4 1 CEL)|].
  split; [exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 7 1 CEL)|].
  exists (Z_to_bv 64 (gz_want g)). exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 8 1 CEL).
Qed.

Section Call.
  Context {rc : runConstT}.
  Lemma survive_stack (m m' : mem) L p g LB lo sp :
    GzStateA.gz_handle_invA gd gi rh wh m L p g -> GzStateBlkA.gz_in_heapA L g LB ->
    (forall k, In k LB -> 0<=LibBlkMapA.ab3_addr k /\ 0<=LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) ->
    p+248<=ATOP -> ATOP <= lo -> lo<=sp-16 ->
    munch [(sp-16,sp)] m m' -> wmono psegsAS m m' -> GzStateA.gz_handle_invA gd gi rh wh m' L p g.
  Proof.
    intros (REP & RHI & WHI) IH HB PB LT ST MU WM. split.
    - eapply (GzStateA.gzrepA_stk_chg gd gi m m' L p g LB lo sp
        (GzStateKeepA.gz_defrep_frame_of_keepA gd GzRepsCKeepA.gz_defrepCA_keepA)
        (GzStateKeepA.gz_infrep_frame_of_keepA gi GzRepsCKeepA.gz_infrepCA_keepA) REP IH HB LT WM).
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
    mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned x2) -> lo+16<=bv_unsigned x2 -> ATOP<=lo ->
    rng RNG lo (bv_unsigned x2-lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    0<=sz<=2^31 -> (sz<>2^31 -> sz<=65536) -> 0<p -> p+248<=ATOP ->
    shbase_ok psegsAS m -> GzHandleSA.gz_blkA m p -> GzHandleSA.gz_fpA RNG p ->
    GzStateA.gz_handle_invA gd gi rh wh m L p g -> GzStateBlkA.gz_in_heapA L g LB ->
    (forall k, In k LB -> 0<=LibBlkMapA.ab3_addr k /\ 0<=LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) ->
    (forall m' rv g' (a1 a2 a3 a4 a5 : word),
       (rv,g') = GzBufferS.gzbuffer_m g sz -> (rv = 0 \/ rv = -1) ->
       gz_blks g'=gz_blks g -> gz_mode g'=gz_mode g -> (forall s, GzBoundS.gz_runU s g -> GzBoundS.gz_runU s g') ->
       GzStateA.gz_handle_invA gd gi rh wh m' L p g' ->
       munch [(p+44,p+48);(bv_unsigned x2-16,bv_unsigned x2)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned x2) ->
       ExecF.evtF psegsAS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             fr (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (sx32 (Z_to_bv 64 sz)) x12
               x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          fr (Z_to_bv 64 AddrAS.f_gzbuffer) fc None m (seg_rom psegsAS)).
  Proof.
    intros MI ST SL LOT SFP IFP SZ CAP HP PT SH GB GF HI IH HB POST.
    pose proof (@ATOP_hi rc) as AH; unfold ATOP_MAX in AH.
    eapply (BufferAsan.lower RNG _ p (gz_mode g) (gz_size g) sz lo m fr fc);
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
      + eapply (BufferRepresentationA.set_want m m' L p g _ lo (bv_unsigned x2) LB HI IH HB); try assumption;lia.
      + exact MU.
      + exact WM.
      + exact MI'.
      + exact ST'.
  Qed.
End Call.
