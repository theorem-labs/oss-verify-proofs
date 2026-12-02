(** * ZL2W.RtIinitJB — inflateInit2_ on the round trip's both image (RtImageB) at J, against the model act zc_iinit
      of ZL2/RtMSpecA's rzc_specA.  B 1.4 edition (            ,                  ; the 1.3.1 text:             ,
                ,           s3, the B twin of              ; at 1.4 it follows my ASan 1.4               r2,         ).

    1.4 (                                    ): the state block is 7176 bytes (SIZEOF_inflate_state, mcost 7176);
    inflateInit2_'s frame is 80, inflateReset2's 80 (popped before its tail call), inflateReset's 144.  The segments,
    all with the stream in the held FAKE FRAME (my 1.4 W5B/GzIA/IB_InitRF / IB_Reset2RF / IB_ResetRF):
    - [ii_w1RF] entry -> rt_zalloc (JM_bind on ZL2W/RtZallocJB.rtzallocJ, n = 7176, [ibr_raz]        ; the model's
      pick by JM_pick at the block's bytes as rt_zalloc left them);
    - [ii_w2aRF] -> __asan_memset(A, 0, 7176) (NEW at 1.4: the whole block is zeroed), memset by its V contract MSET;
    - [ii_w2bRF] -> the call of inflateReset2 (strm->state, state->strm, mode HEAD);
    - [ir2_wRF] inflateReset2 -> its tail call of inflateReset (wrap / reqwrap, wbits / reqbits);
    - [ir_wRF] inflateReset (no memset at B) -> its return to        ; [ii_w3RF] -> inflateInit2_'s return.
    The machine stretch from ZALLOC's return to inflateInit2_'s return is the lemma [iinit_tail14], at the round trip's
    allocator pair (B's IB_InitR is not generic in the pair).  The post reads (.. REP & LEN & ADL): REP is
    RtIinitJ14B_cells.ibr_repR14 at the round trip's allocator words (opaque 0); every byte of the block is then
    determined, so 1.3.1's KEPT (iar_keptR) is dropped, as at ASan 1.4.  Not ported: ibr_stateR / ibr_privR / ibr_repR /
    iar_keptR (1.3.1 layout; their 1.4 forms are RtIinitJ14B_cells' ibr_stateR14 / ibr_privR14 / ibr_repR14), and the
    Require of W5B/GzIA/IB_InitT (its ii_w3 is IB_InitRF's ii_w3RF at 1.4).  The cps step is ZL2W/RtC2KitB's
    JM_cpsV2, so this text no longer Requires ZL2W/RtDinitJB.
    r2 (                   ): the B init / reset r2 (IB_InitR's ibr_strm1 / ibr_strm2 and IB_ResetR's ibr_strm3_14 /
    ibr_strm4_14 take the allocator words; ir2_wRF / ir_wRF are generic under ibr_zpair), stated here at the round
    trip's pair (IBR_ZALLOC, IBR_ZFREE, ibr_zpair_rt).  The statement of inflateInit2_JA is unchanged from r1
    (3cce5bc4). *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtZallocJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtC2KitB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Module I3I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dresetA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
(*              B: Requires of GzI.GiReset2 / GzI.GiEnd dropped (as unit-d's IB_InitRT) *)
(*              B patch: Require of W5B.GzWA.WA_DInit2 dropped (unused; absent at B) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset.
(* B 1.4: the Require of W5B.GzIA.IB_InitT dropped (its ii_w3 is IB_InitRF's ii_w3RF at 1.4) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitRF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset2R.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_Reset2RF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_ResetR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_ResetRF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB U_rt_zalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtIinitJ14B_cells.
(* V class (g-residue           ,           option (i);               ): JM_cps at vmgrow_stable, memset at its V
   contract *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
(* B 1.4: the slia pin's P/Z_dkit, loaded at 1.3.1 through the dropped RtDinitJB Require *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** cell facts (1.3.1's, kept): a run of cells of a list at its byte offset; two cell lists at one address of one
    size have the same bytes; a cell list recast to the same bytes; a sub-block of a CB *)
Lemma iar_cells_sub : forall (m : mem) A cs i n (o : Z),
  rw_cells asegs m A cs -> Z.of_nat (cells_size (ib_cfirstn i cs)) = o -> rw_cells asegs m (A + o) (ib_cfirstn n (ib_cskipn i cs)).
Proof.
  intros m A cs i n o H Ho. subst o.
  rewrite <- (ib_cfirstn_cskipn i cs) in H. apply rw_cells_app in H as [_ H].
  rewrite <- (ib_cfirstn_cskipn n (ib_cskipn i cs)) in H. apply rw_cells_app in H as [H _].
  exact H.
Qed.

Lemma iar_nth_ext : forall l1 l2 : list byte,
  length l1 = length l2 -> (forall i, (i < length l1)%nat -> nth_error l1 i = nth_error l2 i) -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] L H; cbn [length] in L; try discriminate; [reflexivity|].
  f_equal.
  - specialize (H 0%nat ltac:(cbn [length]; lia)). cbn [nth_error] in H. injection H as E. exact E.
  - apply IH; [lia|]. intros i Hi. exact (H (S i) ltac:(cbn [length]; lia)).
Qed.

Lemma iar_cells_det : forall (m : mem) a cs1 cs2,
  rw_cells asegs m a cs1 -> rw_cells asegs m a cs2 -> cells_size cs1 = cells_size cs2 -> cells_bytes cs1 = cells_bytes cs2.
Proof.
  intros m a cs1 cs2 [[W1 (_ & _ & B1)] _] [[W2 (_ & _ & B2)] _] Hs.
  pose proof (cells_bytes_length cs1 W1) as L1. pose proof (cells_bytes_length cs2 W2) as L2.
  apply iar_nth_ext; [lia|]. intros i Hi.
  rewrite <- (B1 i Hi), <- (B2 i ltac:(lia)). reflexivity.
Qed.

Lemma iar_recast : forall (m : mem) A cs cs',
  rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells asegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb.
  assert (Es : cells_size cs' = cells_size cs).
  { rewrite <- (cells_bytes_length cs' Hwf'), <- (cells_bytes_length cs Hwf), Eb. reflexivity. }
  split; [split|]; [exact Hwf'| rewrite Eb; exact Hb| rewrite Es; exact Hw].
Qed.

Lemma iar_cb_subZ : forall (m : mem) A n bs o k (oz : Z),
  rw_cells asegs m A [CB n bs] -> (o + k <= n)%nat -> Z.of_nat o = oz -> rw_cells asegs m (A + oz) [CB k (sub bs o k)].
Proof.
  intros m A n bs o k oz H Hle Ho. subst oz.
  apply (rw_cells_split_CB asegs m A [] n bs [] [o; k; (n - o - k)%nat]) in H; [| cbn [sum_nat]; lia].
  cbn [app mk_CB_cells] in H.
  change (CB o (firstn o bs) :: CB k (firstn k (skipn o bs)) :: CB (n - o - k) (firstn (n - o - k) (skipn k (skipn o bs))) :: [])
    with ([CB o (firstn o bs)] ++ [CB k (firstn k (skipn o bs))] ++ [CB (n - o - k) (firstn (n - o - k) (skipn k (skipn o bs)))]) in H.
  apply rw_cells_app in H as [_ H].
  apply rw_cells_app in H as [H _].
  cbn [cells_size csize] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma ibr_wrap_cases : forall wb, ibr_wb_ok wb -> ibr_wrap wb = 0 \/ ibr_wrap wb = 5 \/ ibr_wrap wb = 6 \/ ibr_wrap wb = 7.
Proof.
  intros wb H. unfold ibr_wb_ok in H. unfold ibr_wrap.
  destruct (Z.ltb_spec wb 0) as [L|L].
  - left. reflexivity.
  - right. assert (E : Z.shiftr wb 4 = 0 \/ Z.shiftr wb 4 = 1 \/ Z.shiftr wb 4 = 2).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. Z.div_mod_to_equations. lia. }
    lia.
Qed.

(** 1.4: the wbits inflateReset2 stores is small and nonnegative (the 4-byte cells' sign extension) *)
Lemma ibr_wbits_range : forall wb, ibr_wb_ok wb -> 0 <= ibr_wbits wb < 2^31.
Proof.
  intros wb H. unfold ibr_wb_ok in H. unfold ibr_wbits.
  destruct (Z.ltb_spec wb 0) as [L|L]; [lia|].
  change 15 with (Z.ones 4). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound wb (2 ^ 4) ltac:(lia)). lia.
Qed.

(** rt_zalloc's malloc return address at RT-both (B 1.4: rt_zalloc        , malloc's return        , `84d14: jal
           `; 1.3.1        ; ZL2W/RtZallocJB's [RAZ]) is an allocation site of B's RT_iface *)
Lemma ibr_raz : In 0x85474 ALLOC_RAS.
Proof. unfold ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). Qed.

(** IA_Kit's [ia_ret_fc_ret_st] at B (IB_Kit's [ib_ret_fc] is B's [ret_st], body for body; unit-d's IB_InitRT) *)
Lemma ibr_ret_fc_ret_st : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms,
  ib_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms ->
  ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms.
Proof. intros until ms. intros H. exact H. Qed.

(** the frame's shadow against the stream, the stack and the user ranges (the frame is low or high: af_frames_hi) *)
Lemma shad_frame_facts : forall S Sf fsz lo,
  Sf <= S -> S + 112 <= Sf + fsz - 8 -> S mod 8 = 0 -> 0 < Sf ->
  (Sf + fsz <= 0x7fff7000 \/ 0x10007fff8000 <= Sf) -> Sf + fsz <= 2 ^ 47 -> 0x7fff7f800000 <= lo ->
  shad Sf <= shad S /\ shad S + 14 <= shad (Sf + fsz) /\ shad S + 14 <= lo /\ (S + 112 <= shad S \/ shad S + 14 <= S).
Proof. intros S Sf fsz lo H1 H2 H3 H4 H5 H6 H7. unfold shad, SHB. repeat split; Z.div_mod_to_equations; lia. Qed.

(** the windowBits the harness makes are rzc_specA's accepted ones *)
Lemma iwb_okb_iar : forall wb, ibr_wb_ok wb -> RMSp.iwb_okb wb = true.
Proof.
  intros wb H.
  assert (WBC : wb = 0 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15
             \/ wb = -15 \/ wb = -14 \/ wb = -13 \/ wb = -12 \/ wb = -11 \/ wb = -10 \/ wb = -9 \/ wb = 16
             \/ wb = 25 \/ wb = 26 \/ wb = 27 \/ wb = 28 \/ wb = 29 \/ wb = 30 \/ wb = 31 \/ wb = 32
             \/ wb = 41 \/ wb = 42 \/ wb = 43 \/ wb = 44 \/ wb = 45 \/ wb = 46 \/ wb = 47) by (unfold ibr_wb_ok in H; lia).
  repeat (destruct WBC as [->|WBC]; [reflexivity|]). subst wb. reflexivity.
Qed.

(** 1.4: runs of zero bytes (the memset) as cells *)
Lemma iar_skipn_repeat : forall (x : byte) n o, skipn o (repeat x n) = repeat x (n - o).
Proof. intros x n. induction n as [|n IH]; intros [|o]; cbn [skipn repeat Nat.sub]; try reflexivity. apply IH. Qed.
Lemma iar_firstn_repeat : forall (x : byte) n k, (k <= n)%nat -> firstn k (repeat x n) = repeat x k.
Proof. intros x n. induction n as [|n IH]; intros [|k] H; cbn [firstn repeat]; try reflexivity; try lia. f_equal. apply IH. lia. Qed.
Lemma iar_sub_repeat : forall (x : byte) n o k, (o + k <= n)%nat -> sub (repeat x n) o k = repeat x k.
Proof. intros x n o k H. unfold sub. rewrite iar_skipn_repeat. apply iar_firstn_repeat. lia. Qed.

Lemma iar_zeros_CB : forall (m : mem) A n, bytes_at asegs m A (repeat (Z_to_bv 8 0) n) -> wr_at asegs m A (Z.of_nat n) ->
  rw_cells asegs m A [CB n (repeat (Z_to_bv 8 0) n)].
Proof.
  intros m A n B W. split; [split|].
  - cbn [cells_wf cell_wf]. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

(** B 1.4: inflateInit2_'s state block after memset(A, 0, 7176): the head as IB_InitR's [ibr_head_z14], the tail as
    zero cells *)
Lemma ibr_head_z_of : forall (m : mem) A, rw_cells asegs m A [CB 168 (repeat (Z_to_bv 8 0) 168)] ->
  rw_cells asegs m A ibr_head_z14.
Proof.
  intros m A HZ. unfold ibr_head_z14, RtIinitJ14B_cells.ib_cellsA14.
  eapply iar_recast; [exact HZ| cbn; repeat split| vm_compute; reflexivity].
Qed.

Lemma ibr_tail_z_of : forall (m : mem) A, rw_cells asegs m (A + 7160) [CB 16 (repeat (Z_to_bv 8 0) 16)] ->
  rw_cells asegs m (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4)).
Proof.
  intros m A H. unfold RtIinitJ14B_cells.ib_tailA14. eapply iar_recast; [exact H| cbn; repeat split| vm_compute; reflexivity].
Qed.

Section IINITJ.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** the malloc core at J (            's wrapper,       's statement), the J instance's MR facts, memset's contract
    (B 1.4: USED, inflateInit2_'s memset(A, 0, 7176)) *)
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT ps_so RMSA.a_malloc_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable MR RT.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.
Local Ltac unf := unfold STACK_WIN, USTACK_TOP, RT_STACK in *.

(** IA_InitT's [ii_fresh_nclient] at B (IB_InitT keeps only [ii_w3] and the statement; unit-d's IB_InitRT) *)
Lemma ii_fresh_nclient : forall Σ1 (m : mem) A n live sp a,
  ART RT Σ1 m -> rt_live RT Σ1 = (A, n) :: live -> A + n <= sp ->
  aclient live (rt_frames RT Σ1) sp a -> ~ (A <= a < A + n).
Proof using AF.
  intros Σ1 m A n live sp a HA LV LE H. assert (INA : In (A, n) (rt_live RT Σ1)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ1 m A n HA INA) as (R0 & R1 & R2).
  destruct H as [H|[H|[H|[H|H]]]].
  - lia.
  - pose proof (client_static_range a H). lia.
  - destruct H as (p & k & Hin & Hx). pose proof (af_live_disj RT AF Σ1 m A n p k [] live HA LV Hin). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ1 m f k HA Hin) as (_ & _ & _ & FL). pose proof (FL A n INA). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (proj1 (af_fshadow_apart RT AF Σ1 m f k HA Hin) A n INA). lia.
Qed.

(** B 1.4: inflateInit2_ from ZALLOC's return with the block [A] (       ) to its own return, at the round trip's
    allocator pair: memset(A, 0, 7176), inflateInit2_'s stores, inflateReset2's stores and its tail call, inflateReset,
    the Z_OK return.  Machine only (a cps stretch).  The post: the return, the runtime facts at the same runtime state,
    the frame of client memory outside the stream and the block (at the caller's sp), the stream's public cells,
    ibr_repR14 at the pair, and the adler word at wrap 0. *)
Lemma iinit_tail14 : forall (Σ1 : rts RT) (PMc : Model -> Prop) (sp_ lo S Sf : Z) (kf : nat) (A wb : Z)
    (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 jstate : word)
    (jrest : list byte) (ni ai ti no ao to : Z) (p1 p2 : list byte) (F2 : bvmap 5 word) (fc : bv 32) (m2 : mem),
  vmgrow_stable PMc -> mat_stable PMc ->
  ibr_wb_ok wb ->
  lo + 224 + RT_STACK <= sp_ -> 0x7fff7f800000 <= lo -> sp_ + 16 <= 2^47 -> sp_ mod 16 = 0 ->
  0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo ->
  Sf <= S /\ S + 112 <= Sf + fs_size kf - 8 ->
  (S + 112 <= shad S \/ shad S + 14 <= S) -> shad S + 14 <= lo ->
  ART RT Σ1 m2 -> mem_inv asegs m2 -> stk asegs m2 lo (sp_ + -80) -> rt_sp0 RT Σ1 - STACK_WIN <= lo ->
  In (Sf, kf) (rt_frames RT Σ1) -> In (A, 7176) (rt_live RT Σ1) -> 0 < A -> A mod 16 = 0 ->
  wr_at asegs m2 A 7176 -> acc asegs m2 A 7176 ->
  rw_cells asegs m2 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells asegs m2 S (ibr_strm1 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 jstate jrest) ->
  zsh asegs m2 S 14 ->
  cps asegs (ASTA RT Σ1 PMc (eq (MS (mkR (wz IB_IINIT_RA1) (wz (sp_ + -80)) gp (wz TP_A) u0 u1 u2 (wz (S + 80)) (wz (S + 72))
                                        (wz A) b1 b2 b3 b4 b5 b6 b7 (wz 7176) s3 (wz wb) (wz SHB)
                                        (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz S) s9 s10 s11
                                        u3 u4 u5 u6)
                                    F2 (wz IB_IINIT_RA1) fc None m2 (seg_rom asegs))))
    (fun c => exists (Σ' : rts RT) (Pm : machine_state -> Prop), ASTA RT Σ' PMc Pm c /\ Σ' = Σ1
       /\ forall ms, Pm ms -> exists m' : mem,
            ib_ret_fc ra (wz sp_) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
            /\ ART RT Σ1 m' /\ mem_inv asegs m' /\ wmono asegs m2 m' /\ stk asegs m' lo sp_
            /\ (forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp_ (bv_unsigned a) ->
                  outside [(S, S + 112); (A, A + 7176)] (bv_unsigned a) -> m' a = m2 a)
            /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
            /\ RtIinitJ14B_cells.ibr_repR14 m' S A wb IBR_ZALLOC IBR_ZFREE 0
            /\ (ibr_wrap wb = 0 -> forall v : word, rw_cells asegs m2 (S + 96) [C8 v] -> rw_cells asegs m' (S + 96) [C8 v])).
Proof using AF MSET.
  intros Σ1 PMc sp_ lo S Sf kf A wb gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
    jstate jrest ni ai ti no ao to p1 p2 F2 fc m2.
  intros FDO MST WB LOR G_LOS G_SPH SPA RSx RGx SHF4 SHF3 ART2 MI2 ST2 LOW1 ING1 INA1 A0 A16 WRs ACCs FR2 CELLS2 ZSH2.
  intros T c2 Hc2' Hk.
  pose proof (af_live_range RT AF Σ1 m2 A 7176 ART2 INA1) as (_ & AR1 & _).
  pose proof (af_sp0_range RT AF Σ1 m2 ART2) as SP0R. pose proof (af_sp0_win RT AF Σ1 m2 ART2) as SP0W.
  pose proof (af_frames_range RT AF Σ1 m2 Sf kf ART2 ING1) as (Sg0 & SgR & SgI & FRL1). pose proof (FRL1 A 7176 INA1) as DJ. clear FRL1.
  pose proof (af_frames_hi RT AF Σ1 m2 Sf kf ART2 ING1) as FHI.
  pose proof (proj1 (af_fshadow_apart RT AF Σ1 m2 Sf kf ART2 ING1) A 7176 INA1) as FSA.
  pose proof (ibr_wbits_range wb WB) as WBR.
  pose proof RSx as (RSa & S8 & RSc & RSd). pose proof RGx as (RG1 & RG2).
  unf. unfold SEGTOP_A in SgI.
  assert (G_LO : lo + 80 <= sp_) by lia.
  pose proof (shad_frame_facts S Sf (fs_size kf) lo RG1 RG2 S8 Sg0 FHI ltac:(lia) G_LOS) as (SHF1 & SHF2 & _ & _).
  assert (SHS0 : 0 <= shad S /\ shad S + 14 < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).
  assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
  assert (RAx : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo) by (split; [lia| split; [exact A8| lia]]).
  assert (SAx : S + 112 <= A \/ A + 7176 <= S) by lia.
  assert (ALO : A + 7176 <= lo) by lia.
  assert (ASHx : A + 7176 <= shad S \/ shad S + 14 <= A) by lia.

  (* rt_zalloc's return to memset(A, 0, 7176) (no store) *)
  pose proof (ii_w2aRF RT sp_ lo S Sf kf gp (wz TP_A) G_LO G_LOS G_SPH RSx RGx
                Σ1 wb A u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s3 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 A0 ltac:(lia)) as W.
  walk_cps W c2 Hc2' Σ1 MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & -> & Hc3'). clear Hc3.

  (* memset(A, 0, 7176): the whole block *)
  eapply (cps_realizes asegs _ _ T c3).
  { apply (MSET Σ1 PMc (wz IBR_MEMSET_RA14) (wz (sp_ + -80)) gp (wz TP_A) u0 u1 u2 (wz (S + 80)) (wz (S + 72)) (wz A) (wz 0) (wz 7176)
             b3 b4 b5 b6 b7 (wz 7176) (wz A) (wz wb) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
             (wz (Z.shiftr (S + 80) 3 + SHB)) (wz S) s9 s10 s11 u3 u4 u5 u6
             F2 fc m2 A 7176 (Z_to_bv 8 0) lo FDO MST).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - lia.
    - lia.
    - split; [| split].
      + intros _. split.
        * exact ACCs.
        * left. exists A, 7176. split; [exact INA1| lia].
      + intros i Hi. rewrite EU80. right; right; left. exists A, 7176. split; [exact INA1| lia].
      + exact WRs.
    - exact ART2.
    - exact MI2.
    - unfold call_ok. rewrite EU80. split; [exact ST2|]. split; [exact LOW1|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia. }
  { exact Hc3'. }
  clear Hc3'. intros c4 Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & BZ4) & Hc4'). clear Hc4.
  destruct RS4 as (g0 & g1 & g2 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & g3 & g4 & g5 & g6 & F4 & ->).
  rewrite EU80 in ST4, PRES4.
  rewrite (ret_pc_even IBR_MEMSET_RA14) in Hc4' by (unfold IBR_MEMSET_RA14; solve [lia | reflexivity]).
  assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) x /\ ~ (A <= x < A + 7176)) (bv_unsigned a)
                -> m4 a = m2 a)
    by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
  assert (ZSH4 : zsh asegs m4 S 14).
  { apply (zsh_agree asegs m2 m4 S 14 ZSH2). intros a Ha. change (Z.of_nat 14) with 14 in Ha. apply PW4.
    unfold wa. rewrite unsigned_lit by lia. cbv beta.
    split; [right; right; right; right; exists Sf, kf; split; [exact ING1| lia]| lia]. }
  assert (FR4 : rw_cells asegs m4 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m2 m4 _ _ FR2). apply (agree_iv_of_pw _ m2 m4 _ _ PW4); [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. unfold ib_saved in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP; lia| lia]. }
  assert (CELLS4 : rw_cells asegs m4 S (ibr_strm1 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree asegs m2 m4 _ _ CELLS2). apply (agree_iv_of_pw _ m2 m4 _ _ PW4);
      [lia| unfold ibr_strm1, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ibr_strm1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    split; [right; right; right; left; exists Sf, kf; split; [exact ING1| lia]| lia]. }
  (* the zeroed block, carved: head (A .. A + 168), arrays (A + 168 .. A + 7160), tail (A + 7160 .. A + 7176) *)
  assert (Z4 : rw_cells asegs m4 A [CB (Z.to_nat 7176) (repeat (Z_to_bv 8 0) (Z.to_nat 7176))]).
  { apply iar_zeros_CB; [exact BZ4| rewrite Z2Nat.id by lia; exact (wr_at_transport asegs m2 m4 _ _ WRs WM4)]. }
  assert (ZH4 : rw_cells asegs m4 A [CB 168 (repeat (Z_to_bv 8 0) 168)]).
  { pose proof (iar_cb_subZ m4 A _ _ 0 168 0 Z4 ltac:(lia) eq_refl) as H. rewrite Z.add_0_r in H.
    rewrite iar_sub_repeat in H by lia. exact H. }
  assert (ZM4 : rw_cells asegs m4 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { pose proof (iar_cb_subZ m4 A _ _ 168 (Z.to_nat 6992) 168 Z4 ltac:(lia) eq_refl) as H.
    rewrite iar_sub_repeat in H by lia. exact H. }
  assert (ZT4 : rw_cells asegs m4 (A + 7160) [CB 16 (repeat (Z_to_bv 8 0) 16)]).
  { pose proof (iar_cb_subZ m4 A _ _ (Z.to_nat 7160) 16 7160 Z4 ltac:(lia) eq_refl) as H.
    rewrite iar_sub_repeat in H by lia. exact H. }
  clear Z4 BZ4.
  pose proof (ibr_head_z_of m4 A ZH4) as GA4. clear ZH4.
  pose proof (ibr_tail_z_of m4 A ZT4) as TL4. clear ZT4.
  clear FR2 CELLS2 PW4.

  (* memset's return to the call of inflateReset2 *)
  pose proof (ii_w2bRF RT AF sp_ lo S Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH RSx RGx SHF4 SHF3
                Σ1 wb A g0 g1 g2 (wz A) f1 f2 f3 f4 f5 f6 f7 s9 s10 s11 g3 g4 g5 g6 jstate jrest F4 fc m4
                MI4 ART4 LOW1 ING1 INA1 A0 A8 ALO SAx CELLS4 GA4 ZSH4 ASHx) as W.
  walk_cps W c4 Hc4' Σ1 MST. intros c5 Hc5. clear Hc4'.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (m5 & r5 & r6 & r7 & r8 & r9 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21
                                                 & r22 & r23 & r24 & r28 & r29 & r30 & r31 & -> & MU5 & WM5 & MI5 & CELLS5 & GA5) & Hc5').
  clear Hc5 CELLS4 GA4.
  assert (WC5 : wclient [(S + 56, S + 64); (A, A + 168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 LOW1 MU5 WM5 WC5) as ART5.
  assert (ZSH5 : zsh asegs m5 S 14).
  { apply (zsh_munch asegs _ m4 m5 S 14 ZSH4 MU5). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }
  pose proof (stk_wmono' m4 m5 _ _ ST4 WM5) as ST5.
  assert (FR5 : rw_cells asegs m5 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m4 m5 _ _ FR4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia| unfold ib_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (TL5 : rw_cells asegs m5 (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (rw_cells_agree asegs m4 m5 _ _ TL4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add]; lia
          | unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (ZM5 : rw_cells asegs m5 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_agree asegs m4 m5 _ _ ZM4). apply (agree_iv_of_munch _ m4 m5 _ _ MU5);
      [lia| cbn [cells_size csize]; lia| cbn [cells_size csize disjoint_from]; lia]. }
  clear FR4 TL4 ZM4.
  unfold ibr_head_1 in GA5.

  (* inflateReset2(strm, wb): its frame below inflateInit2_'s, to its tail call of inflateReset *)
  assert (LOr2 : lo + 80 <= sp_ + -80) by lia.
  assert (SPHr : sp_ + -80 + 16 <= 2^47) by lia.
  pose proof (ir2_wRF RT AF (sp_ + -80) lo S A Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 jrest LOr2 G_LOS SPHr RSx RGx SHF4 SHF3 RAx SAx ASHx
                Σ1 wb IBR_ZALLOC IBR_ZFREE (wz IBR_IRESET2_RA14) r5 r6 r7 r8 r9 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 s9 s10 s11 r28 r29 r30 r31
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                F4 fc m5 ibr_zpair_rt WB ST5 (af_client_consts RT AF Σ1 m5 ART5) MI5 ART5 LOW1 ING1 INA1 CELLS5 GA5 ZSH5) as W.
  walk_cps W c5 Hc5' Σ1 MST. intros c6 Hc6. clear Hc5'.
  destruct (ASTA_unpack RT Σ1 _ _ c6 Hc6) as (ms6 & (m6 & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & -> & MU6 & WM6 & MI6 & ST6
                                                 & CELLS6 & GA6) & Hc6').
  clear Hc6 CELLS5 GA5.
  assert (WC6 : wclient [(sp_ + -80 - 80, sp_ + -80); (A, A + 168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m5 m6 _ lo ART5 LOW1 MU6 WM6 WC6) as ART6.
  assert (ZSH6 : zsh asegs m6 S 14).
  { apply (zsh_munch asegs _ m5 m6 S 14 ZSH5 MU6). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }
  assert (FR6 : rw_cells asegs m6 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m5 m6 _ _ FR5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia| unfold ib_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (TL6 : rw_cells asegs m6 (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 4))).
  { apply (rw_cells_agree asegs m5 m6 _ _ TL5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add]; lia
          | unfold RtIinitJ14B_cells.ib_tailA14; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (ZM6 : rw_cells asegs m6 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_agree asegs m5 m6 _ _ ZM5). apply (agree_iv_of_munch _ m5 m6 _ _ MU6);
      [lia| cbn [cells_size csize]; lia| cbn [cells_size csize disjoint_from]; lia]. }
  clear FR5 TL5 ZM5.
  (* the stream's last 24 bytes cut 4 / 4 / 8 / 8 (1.4's inflateResetKeep stores data_type, 4 bytes) *)
  unfold ibr_strm2 in CELLS6.
  change (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz IBR_ZALLOC); C8 (wz IBR_ZFREE); C8 (wz 0); CB 24 jrest])
    with (zs_pub ni ai ti no ao to p1 p2 ++ ([C8 (wz 0); C8 (wz A); C8 (wz IBR_ZALLOC); C8 (wz IBR_ZFREE); C8 (wz 0)] ++ [CB 24 jrest])) in CELLS6.
  rewrite app_assoc in CELLS6.
  destruct (ibr_split24_4488 m6 S _ jrest CELLS6) as (jdt0 & jdt & jad & jrs & CELLS6s). clear CELLS6.
  rewrite <- app_assoc in CELLS6s. cbn [app] in CELLS6s.
  assert (CELLS6' : rw_cells asegs m6 S (ibr_strm3_14 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 A jdt0 jdt jad jrs)) by (unfold ibr_strm3_14; exact CELLS6s).
  clear CELLS6s.

  (* inflateReset(strm), tail-called with inflateInit2_'s sp - 80 and ra =        , to its return *)
  assert (LOr : lo + 144 <= sp_ + -80) by lia.
  pose proof (ir_wRF RT AF (sp_ + -80) lo S A Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 LOr G_LOS SPHr RSx RGx SHF4 SHF3 RAx SAx ASHx
                Σ1 (ibr_wrap wb) (ibr_wbits wb) IBR_ZALLOC IBR_ZFREE (wz IBR_IRESET2_RA14) y5 y6 y7 r8 r9 (wz (ibr_wbits wb)) y12 y13 y14 y15 y16 y17
                r18 r19 r20 r21 r22 r23 r24 s9 s10 s11 r28 r29 r30 r31
                jdt0 jdt jad jrs (repeat (Z_to_bv 8 0) 4)
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0)
                (wz 0) (wz 0) (wz 0) F4 fc m6 ibr_zpair_rt (ibr_wrap_cases wb WB) WBR
                ST6 (af_client_consts RT AF Σ1 m6 ART6) MI6 ART6 LOW1 ING1 INA1 CELLS6' GA6 TL6 ZSH6) as W.
  walk_cps W c6 Hc6' Σ1 MST. intros c7 Hc7. clear Hc6'.
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hc7) as (ms7 & (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & CELLS7 & GA7 & TL7) & Hc7'). clear Hc7.
  destruct RS7 as (z0 & z1 & z2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & z3 & z4 & z5 & z6 & F7 & ->).
  assert (WC7 : wclient [(sp_ + -80 - 144, sp_ + -80); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING1| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA1| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA1| lia]. }
  pose proof (ART_of_munch RT AF Σ1 m6 m7 _ lo ART6 LOW1 MU7 WM7 WC7) as ART7.
  assert (FR7 : rw_cells asegs m7 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m6 m7 _ _ FR6). apply (agree_iv_of_munch _ m6 m7 _ _ MU7);
      [lia| unfold ib_saved; cbn [cells_size csize Nat.add]; lia| unfold ib_saved; cbn [cells_size csize Nat.add disjoint_from]; lia]. }
  assert (ZM7 : rw_cells asegs m7 (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]).
  { apply (rw_cells_agree asegs m6 m7 _ _ ZM6). apply (agree_iv_of_munch _ m6 m7 _ _ MU7);
      [lia| cbn [cells_size csize]; lia| cbn [cells_size csize disjoint_from]; lia]. }
  (* at wrap 0, S+96 is written by no step up to m6, and inflateReset leaves m6's jad *)
  assert (ADL7 : ibr_wrap wb = 0 -> forall v : word, rw_cells asegs m2 (S + 96) [C8 v] -> rw_cells asegs m7 (S + 96) [C8 v]).
  { intros W0 v Hv.
    assert (Hv6 : rw_cells asegs m6 (S + 96) [C8 v]).
    { apply (rw_cells_agree asegs m2 m6 _ _ Hv). intros x Hx. change (Z.of_nat (cells_size [C8 v])) with 8 in Hx.
      assert (Hu : bv_unsigned (wa x) = x) by (unfold wa; rewrite unsigned_lit by lia; reflexivity).
      rewrite (MU6 (wa x)) by (rewrite Hu; cbn [outside]; repeat split; lia).
      rewrite (MU5 (wa x)) by (rewrite Hu; cbn [outside]; repeat split; lia).
      apply (PRES4 (wa x)); [rewrite Hu; right; right; right; left; exists Sf, kf; split; [exact ING1| lia]| rewrite Hu; lia]. }
    (* the adler cell is cell 15 (S + 96) of ibr_strm3_14 at m6 and of ibr_strm4_14 at m7 *)
    pose proof (iar_cells_sub m6 S _ 15 1 96 CELLS6' eq_refl) as HC6.
    pose proof (iar_cells_det m6 (S + 96) [C8 v] _ Hv6 HC6 eq_refl) as Eadl.
    pose proof (iar_cells_sub m7 S _ 15 1 96 CELLS7 eq_refl) as HC7.
    apply (iar_recast m7 (S + 96) _ [C8 v] HC7 (conj I I)).
    rewrite Eadl, W0. reflexivity. }
  clear FR6 ZM6 TL6 GA6.

  (* inflateReset's return (to        ) to inflateInit2_'s *)
  pose proof (ii_w3RF sp_ lo S gp (wz TP_A) G_LO G_LOS G_SPH RSx (wz IBR_IRESET2_RA14) z0 z1 z2 r8 r9 d1 d2 d3 d4 d5 d6 d7 r18 r19 r20 r21 r22
                r23 r24 s9 s10 s11 z3 z4 z5 z6 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra F7 fc m7 MI7 ST7 FR7) as W.
  walk_cps W c7 Hc7' Σ1 MST. intros c8 Hc8. clear Hc7'.

  apply Hk. exists Σ1. eexists. split; [exact Hc8|]. split; [reflexivity|].
  intros ms (RS8 & ST8).
  exists m7. split; [exact RS8|].
  split; [exact ART7|]. split; [exact MI7|].
  split; [exact (wmono_trans _ _ _ _ WM4 (wmono_trans _ _ _ _ WM5 (wmono_trans _ _ _ _ WM6 WM7)))|].
  split; [exact ST8|].
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (HoS & HoA & _).
    pose proof (aclient_low RT AF Σ1 m2 sp_ lo (bv_unsigned a) ART2 LOW1 Ha) as AL.
    assert (Ha2 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp_ + -80) (bv_unsigned a)).
    { apply (aclient_mono (rt_live RT Σ1) (rt_frames RT Σ1) sp_); [exact Ha| intros e He; exact He| intros e He; exact He| lia]. }
    rewrite (MU7 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU6 a) by (cbn [outside]; repeat split; lia).
    rewrite (MU5 a) by (cbn [outside]; repeat split; lia).
    apply (PRES4 a Ha2). lia. }
  unfold ibr_strm4_14 in CELLS7. apply rw_cells_app in CELLS7 as [PUB7 PRIV7].
  split; [exact PUB7|].
  split; [| exact ADL7].
  unfold RtIinitJ14B_cells.ibr_repR14, RtIinitJ14B_cells.ibr_stateR14. split; [split; [| split]|].
  - change (RtIinitJ14B_cells.ibr_wrap14 wb) with (ibr_wrap wb). change (RtIinitJ14B_cells.ibr_wbits14 wb) with (ibr_wbits wb).
    exact GA7.
  - exact ZM7.
  - exact TL7.
  - exists jdt, jad, jrs. cbn [cells_size csize Nat.add zs_pub app] in PRIV7. unfold RtIinitJ14B_cells.ibr_privR14.
    change (RtIinitJ14B_cells.ibr_wrap14 wb) with (ibr_wrap wb). unfold RtIinitJ14B_cells.ibr_adler14.
    unfold ibr_adler in PRIV7. exact PRIV7.
Qed.

(** the post: the model's result (Z_OK, the state block at the walk's address, the junk the model picked: the block's
    bytes as rt_zalloc left them), the state block and the stream's private cells at 1.4 (REP), the junk's length
    (LEN), the adler word at wrap 0 (ADL), and the stdout state *)
Definition iinitJ_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo : Z) (m : mem)
    (S wb ni ai no ao : Z) (p1 p2 : list byte) (s : PState)
  : Z * RMP.zIS (RMSA.rzc_specA cu u2win) -> PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => exists (A : Z) (junk : list byte),
    r = (0, I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb)
    /\ (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms'
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ RtIinitJ14B_cells.ibr_repR14 m' S A wb IBR_ZALLOC IBR_ZFREE 0
         /\ Z.of_nat (length junk) = 7176
         /\ (ibr_wrap wb = 0 -> forall v : word, rw_cells asegs m (S + 96) [C8 v] -> rw_cells asegs m' (S + 96) [C8 v]))
    /\ rt_live RT Σ' = (A, 7176) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ - mcost 7176
    /\ 0 < A /\ A mod 16 = 0 /\ A + 7176 < USTACK_TOP /\ ps_so s' = ps_so s.

(** inflateInit2_cpsR's pre at J, with the stream in the frame [(Sf, kf)] and its shadow accessible.  B 1.4: the
    frames below sp are 80 (inflateInit2_), then 80 (inflateReset2) or 144 (inflateReset, after inflateReset2 pops
    its own), so 224 *)
Definition inflateInit2_JMstmt (wb : Z) : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : bv 32) (m : mem) (S Sf : Z) (kf : nat) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word)
         (jrest : list byte) (lo : Z) (s : PState),
  ibr_wb_ok wb ->
  a0 = wz S -> a1 = wz wb -> a2 = wz IBR_ZVERSION -> a3 = wz 112 -> tp = wz TP_A ->
  rw_cells asegs m S (ibr_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  ro_cells asegs m IBR_ZVERSION [C1 (Z_to_bv 8 49)] -> acc asegs m IBR_ZVERSION 1 ->
  In (Sf, kf) (rt_frames RT Σ) -> Sf <= S -> S + 112 <= Sf + fs_size kf - 8 -> S mod 8 = 0 -> acc asegs m S 112 ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost 7176 <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 224 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  JM step nexit silent MR RT (St := PState) (RMP.zc_iinit (RMSA.rzc_specA cu u2win) wb) s
    (iinitJ_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo m S wb ni ai no ao p1 p2 s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              IB_INFLATE_INIT2 m).

Theorem inflateInit2_JA : forall wb, inflateInit2_JMstmt wb.
Proof using CE__ AR__ step nexit silent MR RT AF MALLC MR_mat MR_P MSET cu u2win.
  intros wb. unfold inflateInit2_JMstmt.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S Sf kf ni ai ti no ao to p1 p2
    jmsg jstate jrest lo s0st.
  intros WB -> -> -> -> -> STRM VBY VACC ING G1 G2 S8 SACC LIVB CRED ART0 MI0 ST0 LOW LOR SPT SPA.
  unfold RMSA.rzc_specA. cbn [RMP.zc_iinit].
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m Sf kf ART0 ING) as (Sg0 & SgR & SgI & _).
  pose proof (af_frames_hi RT AF Σ m Sf kf ART0 ING) as FHI.
  unf. unfold SEGTOP_A in SgI.
  assert (G_LO : lo + 80 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by (unfold ZA_SEGTOP; lia).
  assert (RGx : Sf <= S /\ S + 112 <= Sf + fs_size kf - 8) by lia.
  pose proof (shad_frame_facts S Sf (fs_size kf) lo G1 G2 S8 Sg0 FHI ltac:(lia) G_LOS) as (SHF1 & SHF2 & SHF3 & SHF4).
  assert (SHS0 : 0 <= shad S /\ shad S + 14 < 2 ^ 64) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (ZSH0 : zsh asegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact SACC]).
  destruct (VACC 0 ltac:(lia)) as (vb & VBSH & VBOK). rewrite Z.add_0_r in VBSH, VBOK. clear VACC.
  assert (VB : ro_cells asegs m (shad IBR_ZVERSION) [C1 vb]).
  { split; [cbn; split; [reflexivity| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r. exact VBSH. }
  assert (HV8 : IBR_ZVERSION mod 8 = 0) by reflexivity.
  assert (VBOK' : bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) by (unfold sh_ok in VBOK; rewrite HV8 in VBOK; lia).

  (* entry to rt_zalloc's entry *)
  pose proof (ii_w1RF RT AF sp_ lo S Sf kf gp (wz TP_A) ni ai ti no ao to p1 p2 G_LO G_LOS G_SPH RSx RGx SHF4 SHF3
                Σ wb ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 jmsg jstate jrest vb F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW ING VB VBOK' VBY STRM ZSH0) as W.
  rewrite <- ESP in W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W.
  intros ms1 (m1 & x4 & x5 & x6 & x7 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1). clear VB VBSH VBOK VBOK'.
  assert (EU80 : bv_unsigned (wz (sp_ + -80)) = sp_ + -80) by (apply unsigned_lit; lia).
  assert (WC1 : wclient [(sp_ - 80, sp_); (S + 48, S + 88)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Sf, kf. split; [exact ING| lia]. }
  pose proof (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1) as ART1.
  assert (ZSH1 : zsh asegs m1 S 14).
  { apply (zsh_munch asegs _ m m1 S 14 ZSH0 MU1). cbn [disjoint_from]. change (Z.of_nat 14) with 14. repeat split; lia. }

  (* rt_zalloc(opaque, 1, 7176) at J: the model's zalloc_sA (B 1.4's registers: s2 = 7176, s4 = wb, s8 = strm;
     s9 / s10 / s11 kept) *)
  eapply (JM_bind step nexit silent MR RT).
  { apply (rtzallocJ step nexit silent MR RT AF MR_mat ibr_raz MALLC Σ (wz IB_IINIT_RA1) (wz (sp_ + -80)) gp (wz TP_A) t0 t1 t2
             (wz (S + 80)) (wz (S + 72)) (wz 0) (wz 1) (wz 7176) (wz IBR_ZALLOC)
             x4 x5 x6 x7 (wz 7176) s3 (wz wb) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) (wz S)
             s9 s10 s11 t3 t4 t5 t6 F fc m1 _ _ 7176 lo).
    - reflexivity.
    - lia.
    - vm_compute. reflexivity.
    - reflexivity.
    - exact LIVB.
    - exact CRED.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU80. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. subst sp_. Z.div_mod_to_equations. lia.
    - rewrite EU80. unfold RT_STACK. lia.
    - rewrite EU80, unsigned_lit by lia. lia. }
  intros bq1 st1 Σ1 ms2 (A & m2 & -> & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WRs & ACCs & LV1 & FRS1 & SP1 & VSH1 & CR1 & A0 & A16 & AT & SO1).
  cbv beta.
  destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU80 in ST2, PRES2. rewrite (ret_pc_even IB_IINIT_RA1) by (unfold IB_IINIT_RA1; solve [lia | reflexivity]).
  destruct (wr_at_rw_CB m2 A 7176 WRs ltac:(lia)) as (junk & CBs).
  assert (LJ : Z.of_nat (length junk) = 7176) by (pose proof CBs as [[[LW _] _] _]; cbn [cell_wf] in LW; rewrite LW; reflexivity).
  clear CBs.
  (* the model's pick: the state block's bytes as rt_zalloc left them; the accepted windowBits *)
  apply JM_pick with (bs := map bv_unsigned junk). cbv beta.
  rewrite (iwb_okb_iar wb WB). cbv iota.
  (* the rest is machine only: a cps contract (the model's act is its final return).  1.4: RtC2KitB's JM_cpsV2 (a
     light carry), not RtDinitJB's JM_cps *)
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.JM_cpsV2P step nexit silent MR RT MR_mat MR_P) with
    (Rp := fun Σ' Pm => Σ' = Σ1 /\ forall ms, Pm ms -> exists m', ret_st ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
               /\ rt_after RT Σ1 (bv_unsigned sp) lo m m'
               /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
               /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2) /\ RtIinitJ14B_cells.ibr_repR14 m' S A wb IBR_ZALLOC IBR_ZFREE 0
               /\ Z.of_nat (length junk) = 7176
               /\ (ibr_wrap wb = 0 -> forall v : word, rw_cells asegs m (S + 96) [C8 v] -> rw_cells asegs m' (S + 96) [C8 v])).
  2: { intros Σ' Pm HR mo HM0. cbv beta in HR. rewrite (proj1 HR). exact HM0. }
  2: { intros Σ' Pm ms' (-> & HP) Pms. destruct (HP ms' Pms) as (m' & RET & AFT & PRS & PUBm & REP & LEN & ADL).
       apply JM_ret. unfold iinitJ_post.
       exists A, junk. split; [reflexivity|].
       split; [exists m'; split; [exact RET|]; split; [exact AFT|]; split; [exact PRS|]; split; [exact PUBm|];
               split; [exact REP|]; split; [exact LEN| exact ADL]|].
       split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|]. split; [exact VSH1|]. split; [exact CR1|].
       split; [exact A0|]. split; [exact A16|]. split; [exact AT| exact SO1]. }
  intros PMc FDO MST.
  assert (INA1 : In (A, 7176) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
  assert (ING1 : In (Sf, kf) (rt_frames RT Σ1)) by (rewrite FRS1; exact ING).
  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (NCs : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) sp_ a -> ~ (A <= a < A + 7176)).
  { pose proof (af_live_range RT AF Σ1 m2 A 7176 ART2 INA1) as (_ & AR1 & _). rewrite SP1 in AR1.
    intros a Ha. apply (ii_fresh_nclient Σ1 m2 A 7176 (rt_live RT Σ) sp_ a ART2 LV1 ltac:(unf; lia)). rewrite FRS1. exact Ha. }
  assert (KEEP2 : forall P : Z -> Prop, (forall x, P x -> aclient (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -80) x) -> agree_on P m1 m2)
    by (intros P HP; exact (agree_of_pres _ _ _ _ _ _ PRES2 HP)).
  assert (FR2 : rw_cells asegs m2 (sp_ + -80) (ib_saved s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ FR1). apply KEEP2. intros x Hx. unfold ib_saved in Hx. cbn [cells_size csize Nat.add] in Hx.
    left. unfold USTACK_TOP. lia. }
  assert (CELLS2 : rw_cells asegs m2 S (ibr_strm1 IBR_ZALLOC IBR_ZFREE ni ai ti no ao to p1 p2 jstate jrest)).
  { apply (rw_cells_agree_nw asegs m1 m2 _ _ CELLS1). apply KEEP2. intros x Hx. unfold ibr_strm1, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; right; left. exists Sf, kf. split; [exact ING| lia]. }
  clear KEEP2 FR1 CELLS1.
  assert (ZSH2 : zsh asegs m2 S 14).
  { apply (zsh_agree asegs m1 m2 S 14 ZSH1). intros a Ha. change (Z.of_nat 14) with 14 in Ha. apply PRES2.
    unfold wa. rewrite unsigned_lit by lia. right; right; right; right. exists Sf, kf. split; [exact ING| lia]. }

  (* the rest of inflateInit2_: iinit_tail14 *)
  eapply cps_conseq.
  { exact (iinit_tail14 Σ1 PMc sp_ lo S Sf kf A wb gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 jstate jrest ni ai ti no ao to p1 p2 F2 fc m2
             FDO MST WB LOR G_LOS G_SPH SPA RSx RGx SHF4 SHF3 ART2 MI2 ST2 LOW1 ING1 INA1 A0 A16 WRs ACCs FR2 CELLS2 ZSH2). }
  { intros c0 H0. exact H0. }
  intros c (Σ' & Pm & HA & -> & HP). exists Σ1, Pm. split; [exact HA|]. split; [reflexivity|].
  intros ms Pms. destruct (HP ms Pms) as (m' & RET & ART' & MI' & WM' & ST' & PRT & PUB' & REP' & ADL').
  exists m'. split; [rewrite ESP; exact (ibr_ret_fc_ret_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RET)|].
  split.
  { split; [exact ART'|]. split; [exact MI'|]. split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM2 WM'))| exact ST']. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _).
    pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
    pose proof (NCs _ Ha) as NA.
    rewrite (PRT a).
    - rewrite (PRES2 a) by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
      apply MU1. cbn [outside]. repeat split; lia.
    - apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) sp_); [exact Ha| intros e He; rewrite LV1; right; exact He| intros e He; rewrite FRS1; exact He| lia].
    - cbn [outside]. repeat split; lia. }
  split; [exact PUB'|]. split; [exact REP'|]. split; [exact LJ|].
  intros W0 v Hv. apply (ADL' W0 v).
  apply (rw_cells_agree asegs m m2 _ _ Hv). intros x Hx. change (Z.of_nat (cells_size [C8 v])) with 8 in Hx.
  assert (Hu : bv_unsigned (wa x) = x) by (unfold wa; rewrite unsigned_lit by lia; reflexivity).
  rewrite (PRES2 (wa x)) by (rewrite Hu; right; right; right; left; exists Sf, kf; split; [exact ING| lia]).
  apply MU1. rewrite Hu. cbn [outside]. repeat split; lia.
Qed.
End IINITJ.
