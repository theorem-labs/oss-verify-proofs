(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s1 (B)): THIN.  1.4's uncompress2_z has no 1-byte buffer: at
   *destLen = 0 it runs the same loop with avail_out = 0 into an empty range of the harness's live dest chunk.  The
   whole J walk is RtU2J's general one (RtU2J.uncompress2_JAG: the room in a live chunk at every destLen, inflate
   bound by RtU2TwinsS's 2I, which the consumers' RtU2Twin0S WI gives by inflate_JdMstmtI_of_WI).  This text keeps the
   names its consumers read (u2_room, u2J_postR, uncompress2_JMstmtF, uncompress2_JAF, ZHC_U2_COSTn); F's room premise
   is `in_chunk (rt_live RT Σ) U dlen` (1.3.1: `0 < dlen -> In (U, dlen) ..`).  1.3.1's destLen-0 walk (Section U20,
   uncompress2_JA0, the RtU2J0W / Zc_u2walkP arms) is retired with the buffer.  Its Require block is RtU2J's, byte for
   byte, plus RtU2J and RtU2Twin0S. *)
(** * ZL2W.RtU2J0 — uncompress2 at every *destLen on the ASan round-trip image at J (       ,           ;   
             s2a: destLen 0 IS reached). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Spec.Canon ubsan_halts.Spec.Stdio
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec Core.ZL2W.RtCuSpecEq
  Asan.ZL2W.RtU2BytesF Core.ZL2W.RtU2Arm AsanOnly.ZL2W.RtU2TwinsS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Zc_iface.
(* [        r20,           s3] the uncompress2 stream's window bits stay 15 (            's         ) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtU2Wbits.
(* [        ASan 1.4]        's consumed count at every return code (          s4a;         ) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Z.InflateConsumedC.


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  Asan.Lib.ImageA Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZInst
  ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.P.Z_deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Zc_u2facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Zc_ibridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZApiOkC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.Z.ZLoopFactsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zc_iface.
(* [        ASan 1.4] Zc_iendA (unused here) and Zc_u2walkP (no K site at 1.4) dropped *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zc_u2walk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation za := the_zapiC.
#[local] Transparent the_zapiC the_zapi.

(* [        ASan 1.4] the whole J walk is RtU2J's, at every destLen (its uncompress2_JAG) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtU2J.
(* the inflate J twin the consumers hand in (RtU2JAX: RtU2InflBr's WI over RtInflJd's RWE) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtU2Twin0S.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier):
  winner P/Z_dkit.v *)

Notation ZA_INFL_COSTn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZA_INFL_COSTn.
Notation ZHC_U2_COSTn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn.

Section U2Main0.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable R : zrepsA.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable
  MR RT.
Hypothesis SM2V : stack_malloc_contractV RT 2.
Hypothesis MSETV : memset_icontractV RT e_asan_memset.
Hypothesis IINITJ :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2TwinsS.inflateInit_JdMstmt step nexit
  silent MR RT R.
Hypothesis INFLJW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2Twin0S.inflate_JdMstmtWI
  step nexit silent MR RT R.
Hypothesis IENDJ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2TwinsS.inflateEnd_JdMstmt
  step nexit silent MR RT R.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Hypothesis HCU : forall cb n, cu cb n =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.cu_spec cb n.
Hypothesis HUW : forall cb n, u2win cb n =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtCuSpec.u2win_spec cb n.

(** the room the consumers' cost terms read: 1 at *destLen = 0 (1.3.1's buf; 1.4 has none, and the run at destLen 0
    costs no more than at 1), else destLen *)
Definition u2_room (dlen : Z) : Z := if dlen =? 0 then 1 else dlen.
Lemma u2_room_pos : forall dlen, 0 < dlen -> u2_room dlen = dlen.
Proof. intros dlen H. unfold u2_room. destruct (Z.eqb_spec dlen 0); lia. Qed.

(** RtU2J's post (u2J_post) word for word, but its cost at the room *)
Definition u2J_postR (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (m : mem) (U dlen PL PS slen : Z) (uc : list Z) (s : PState)
  : Z * list Z * Z -> PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' =>
    let '(uret, outb, slen') := r in
    (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint uret) m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] m m'
       /\ bytes_at asegs m' U (to_bytes (zstore uc 0 outb)) /\ Prelim.zlength outb <= dlen
       /\ (uret = 0 -> Forall (fun x => 0 <= x < 256) outb)
       /\ (exists v, rw_cells asegs m' PL [C8 v] /\ (uret = 0 -> v = wz (Prelim.zlength outb)))                                       
       /\ rw_cells asegs m' PS [C8 (wz slen')])
    /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_credit RT Σ - ZHC_U2_COSTn (u2_room dlen) slen <= rt_credit RT Σ' /\ ps_so s' = ps_so s.

(** the J statement of uncompress2 at every destLen: RtU2J's uncompress2_JMstmt without its `0 < dlen` premise,
    and with dest's chunk premise as a containing live chunk (in_chunk).  [        ASan 1.4,           s1 (B)] at
    destLen 0 the room is an empty range in the harness's live dest allocation *)
Definition uncompress2_JMstmtF : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (U dlen PL C slen PS : Z) (src uc : list Z) (lo : Z) (s : PState),
  a0 = wz U -> a1 = wz PL -> a2 = wz C -> a3 = wz PS -> tp = wz TP_A -> ra = wz ZHC_UNC_RA ->
  bytes_at asegs m U (to_bytes uc) -> Prelim.zlength uc = dlen -> 0 < U -> in_chunk (rt_live RT Σ) U dlen ->
  zlen_cell RT Σ m PL dlen ->
  bytes_at asegs m C (to_bytes src) -> Forall (fun c => 0 <= c < 256) src -> Prelim.zlength src = slen -> 0 < C ->
  in_chunk (rt_live RT Σ) C slen ->
  (C + slen <= U \/ U + dlen <= C) ->
  (* [pc-inflate PS-in-a-frame,                 (a)] sourceLen's cell PS takes PL's frame-slot form (the K site's is the
     held fake slot, below the stack window); c14's stack form was `rw_cells PS .. -> PS mod 8 = 0 -> bv_unsigned sp <= PS
     -> PS + 8 <= USTACK_TOP - 16 -> PS + 8 <= rt_ceil RT Σ` *)
  zlen_cell RT Σ m PS slen -> (PL + 8 <= PS \/ PS + 8 <= PL) ->
  (* [pc-inflate size fit] c14's bounds were zc_bound za (ZC_MAX - 3) *)
  dlen <= 268435456 -> 0 <= slen <= 1073741824 ->
  zhc_env RT Σ m sp lo ZHC_WRAP_STACK ->
  za_chain m sp s0 [ZHC_RET_FUZZ] ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZHC_U2_COSTn (u2_room dlen) slen <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zc_uncompress2
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win) src dlen) s
    (u2J_postR Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m U dlen PL PS slen uc s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_uncompress2 m).

(** [        ASan 1.4] every destLen at once: RtU2J's general walk (uncompress2_JAG, the room in a live chunk; its
    inflate twin from T0's WI by inflate_JdMstmtI_of_WI), its cost at destLen <= the room *)
Theorem uncompress2_JAF : uncompress2_JMstmtF.
Proof.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U dlen PL C slen PS src uc lo s.
  intros H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24.
  assert (DL0 : 0 <= dlen) by (rewrite <- H7; unfold Prelim.zlength; lia).
  assert (RM : dlen <= u2_room dlen) by (unfold u2_room; destruct (Z.eqb_spec dlen 0); lia).
  assert (CR0 : ZHC_U2_COSTn dlen slen <= rt_credit RT Σ)
    by (clear - H24 RM; unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZA_INFL_COSTn in *; lia).
  eapply JM_mono.
  { exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.uncompress2_JAG step nexit
    silent MR RT AF R MR_mat MR_P SM2V MSETV IINITJ
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2Twin0S.inflate_JdMstmtI_of_WI step nexit
    silent MR RT R INFLJW) IENDJ cu u2win HCU HUW
             Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U dlen PL C slen PS src uc lo s
             H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 CR0). }
  intros [[uret outb] slen'] s' Σ' ms' HP. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.u2J_post in HP. unfold u2J_postR. cbv
    beta iota in HP |- *.
  destruct HP as (HM & HL & HF & HS & HC & HO).
  split; [exact HM|]. split; [exact HL|]. split; [exact HF|]. split; [exact HS|].
  split; [clear - HC RM; unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZHC_U2_COSTn,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J.ZA_INFL_COSTn in *; lia| exact HO].
Qed.

End U2Main0.
