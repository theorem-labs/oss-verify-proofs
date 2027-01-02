(*                     (             owner2;     ; RA-1 edition 2 of                ): PROOF of row A_A00 = ARM 0 (op_info_r2)
   of the r2 ASan target_run (pin         ), module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A00_proof.
   THE ROW THEOREM: A_A00_proof_lemma : Seg.A_A00.A_A00_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA
   exit_kitA (edition 2, at LibRepA.librepA / hpA), from the core info_A : arm_stmtA .. 0 by the contract's own lifts
   (arm_stmtAx_of, arm_stmtAxT_of, ArmStmtAS.arm_stmtAxTS_of, ArmBudAS.arm_stmtAxTSB_of0).
   The 11-15 route is A0_topA + A0_kitA (       ,            relabel e12); r2's arm 0 (dsl.c fa6ddf48 l.779-787) has no
   zError, no crc loop, no frame-word stores and one report. The machine walk is Pf/A_A00_walk (        ); the strlen
   interceptor is D6A/AsanCalleeF6a.strlen_run6aF_ok (strlen_call0 below); the rc 0 accounting is A14_accA.accA_rc0 +
   A_tr_closeA e3's arm_cnt0_evtA (arm_self0_close0 below). The r2 strings are checked by computation: the note's format
   at AddrA.d___str__36 (fmt_staticA, vm_compute), "  version" at d___str__37 (strs_hasA), zlibVersion's ROM bytes
   (zver_rom0).
   SECTION HYPOTHESES (Section Info0), as the 11-15 A0_topA's: Z0 (zstepD 0 = ZArmsGen.op_info_r2, the r2 arm); GS_ACI,
   ACI_FILE, ACI_BUF (the image-range laws of the closes, A_minvA's); GS_STR (the version string's shadow and window; ZSTRS0
   has that one row); RTSL (the strlen interceptor's runtime slots); NOTE (A_nsiteS.note_siteA_stmt) and RSITE
   (A_rsiteSo.report_siteAo_stmt), the sites; BK0 / BKK0 (the budget / block keeps of op 0, as P_A00's).
   Local restatements (   ): the image-free kit and the ROM facts below, named as 11-15 A0_kitA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Cells SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a CalleeI6a Segs6a
     AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslRunD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ShadowKitA ArmKitM1A ArmKitM2A ArmReadA A_inlrdPA
     A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKit ASpKitS AFpZoneA ATopKitA A4_ubA A38_kitA A_strlenA A_leavesA
     A_nsiteS A_nsiteSo A_rsiteS A_rsiteSo A14_accA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Pf Require P_A00_line.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A00_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A00.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.

(* ===================================================================== *)
(** ** STAGE 1: the info line; the 32-bit read; the version string        *)
(* ===================================================================== *)
(** the r2 note's line (ZArmsGen.op_info_r2's, = sites/ops/Op0_r2.info_line_r2): no crctab field *)
Definition info_line0 (slen : Z) : list Z :=
  DslBytes.s "info flags=" ++ DslZlib.hex8 zlibCompileFlags_m ++ DslBytes.s " cbound=" ++ udecZ (compressBound_m slen) ++ nl.

Lemma info_line0_len : forall slen, 1 <= zlength (info_line0 slen) <= 239.
Proof.
  intros slen. pose proof (ATopKitA.udecZ_lengthIA (compressBound_m slen)) as L2.
  unfold info_line0, zlength. rewrite !length_app.
  generalize dependent (udecZ (compressBound_m slen)). intros u L2.
  repeat match goal with
         | |- context [@length Z ?x] =>
             tryif is_var x then fail else (let n := eval vm_compute in (@length Z x) in change (@length Z x) with n)
         end.
  lia.
Qed.

Lemma info_line0_bytes : forall slen, Forall (fun ch => 0 <= ch < 256) (info_line0 slen).
Proof.
  intros slen. unfold info_line0.
  repeat first [apply bytes_ok_app| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil].
  all: vm_compute; repeat (apply Forall_cons; [split; [discriminate| reflexivity]|]); apply Forall_nil.
Qed.

Lemma cbm_range0 : forall n, 0 <= compressBound_m n < 2^64.
Proof.
  intros n. unfold compressBound_m, wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_pos_bound. lia.
Qed.

(** the model's 32-bit read is four byte reads (ArmKitM2A.u32f over u16f over u8f; u8f is A_hsiteS.u8DA) *)
Lemma u32f_four0 : forall d : DS,
  ArmKitM2A.u32f d
  = (fst (A_hsiteS.u8DA d) + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))
     + 65536 * (fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))))
                + 256 * fst (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))))))),
     snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA (snd (A_hsiteS.u8DA d)))))))).
Proof. intros d. reflexivity. Qed.

(** the model's 32-bit read evaluates to ArmKitM2A.u32f POINTWISE (no equation between functions; 11-15 A0_kitA r3) *)
Lemma bindD_eval0 : forall {A B}
    (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj A)
    (h : DS -> A * DS)
    (f : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj B) d s,
  m d s = Monad.mret (h d) s -> bindD m f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B m h f d s E. unfold bindD, Monad.mbind. rewrite E. reflexivity. Qed.

Lemma dsl_u16_eval0 : forall d s,
  @DslPrimD.dsl_u16 PStateA aptrA DslZlib.zt DslZlib.zobj d s = Monad.mret (ArmKitM2A.u16f d) s.
Proof.
  intros d s. unfold DslPrimD.dsl_u16.
  rewrite (bindD_eval0 _ ArmKitM2A.u8f) by reflexivity. cbv beta.
  rewrite (bindD_eval0 _ ArmKitM2A.u8f) by reflexivity. reflexivity.
Qed.

Lemma dsl_u32_eval0 : forall d s,
  @DslPrimD.dsl_u32 PStateA aptrA DslZlib.zt DslZlib.zobj d s = Monad.mret (ArmKitM2A.u32f d) s.
Proof.
  intros d s. unfold DslPrimD.dsl_u32.
  rewrite (bindD_eval0 _ ArmKitM2A.u16f) by apply dsl_u16_eval0. cbv beta.
  rewrite (bindD_eval0 _ ArmKitM2A.u16f) by apply dsl_u16_eval0. reflexivity.
Qed.

(** the model's `sl &        ` from the three pieces the walk or-s at +0x2434 (s3-free r2 form: a2 = c1 | c0, a0 = a2 | c2) *)
Lemma len20_0 : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.land (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 1048575 = Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536).
Proof.
  intros b0 b1 b2 b3 R0 R1 R2 R3.
  rewrite (StrFun.lor_add (b1 * 256) b0 8) by (try lia; clear - R1; Z.div_mod_to_equations; lia).
  assert (RM : 0 <= b2 mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  rewrite (StrFun.lor_add' (b1 * 256 + b0) (b2 mod 16 * 65536) 16)
    by (try lia; clear - RM; Z.div_mod_to_equations; lia).
  change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia.
  clear - R0 R1 R2 R3. Z.div_mod_to_equations. lia.
Qed.

(** the [n] ROM bytes at [A] *)
Definition rslack0 (A : Z) (n : nat) : list byte :=
  map (fun i => match seg_rom psegs (Mem.wa (A + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n).
Lemma rslack0_length : forall A n, length (rslack0 A n) = n.
Proof. intros. unfold rslack0. rewrite length_map, length_seq. reflexivity. Qed.

(** the static strings arm 0 reads ON THE r2 ASan IMAGE (address, size with the NUL): zlibVersion's string only (r2's arm 0
    calls no zError) *)
Definition ZSTRS0 : list (Z * Z) := [(A_A00_walk.A0R_VER, zlength zlibVersion_m + 1)].
Lemma zstrs_range0 : forall P n, In (P, n) ZSTRS0 ->
  AddrA.img_lo <= P /\ 1 <= n /\ P + n + 7 <= AddrA.img_hi /\ P mod 8 = 0.
Proof.
  intros P n H. unfold ZSTRS0 in H. cbn [In] in H.
  destruct H as [H|H]; [injection H as <- <-| destruct H].
  unfold A_A00_walk.A0R_VER. vm_compute. repeat split; discriminate.
Qed.

Section ZStr0.
  Context {rc : runConstT}.

  (** [str] at [P] in the ROM, its NUL, then 7 bytes of slack *)
  Definition zstr_ok0 (m : word -> option byte) (P : Z) (str : list Z) : Prop :=
    bytes_at psegs m P (to_bytes str ++ Z_to_bv 8 0 :: rslack0 (P + zlength str + 1) 7)
    /\ ~ In (Z_to_bv 8 0) (to_bytes str) /\ Forall (fun b => 0 <= b < 256) str.

  Lemma zver_rom0 : forall m, mem_inv psegs m ->
    zstr_ok0 m A_A00_walk.A0R_VER zlibVersion_m /\ In (A_A00_walk.A0R_VER, zlength zlibVersion_m + 1) ZSTRS0.
  Proof.
    intros m MI. unfold A_A00_walk.A0R_VER. split; [split; [| split]|].
    - apply Mem.ro_bytes_at; [exact MI| lia| vm_compute; intros H; discriminate H
                             | apply ro_bytes_b_sound; vm_compute; reflexivity].
    - cbv; intros H; decompose [or] H; try discriminate; contradiction.
    - cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]].
    - cbn [ZSTRS0 In]. left. reflexivity.
  Qed.
End ZStr0.

(** r2: the strlen interceptor called through its trampoline (r2's arm 0 jumps to it; 11-15's walk piece took the call
    inside): AsanCalleeF6a.strlen_run6aF_ok from the premise bundle A_strlenA.strlen_okA at sp = S1 *)
Lemma strlen_call0 {rc : runConstT} : forall (RNG : footprint) (m : word -> option byte) (S1 P : Z) (str slack : list byte)
    (ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32),
  A_strlenA.strlen_okA RNG m S1 P str slack -> 0 <= S1 < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.strlenF_post ra (wz S1) gp tp s0 (wz S1) s2 s3 s4 s5
       s6 s7 s8 s9 s10 s11 FR fc m (Z.of_nat (length str)))
    (MS (mkR ra (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (wz AddrA.f___interceptor_trampoline_strlen) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros SOK SR.
  destruct SOK as (RD & NN & MOD & P0 & PB & SHZ & AW & RTC & RTS & MI & HL & SH & SZ & MP & AP & RI & RS & RP & WS).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.strlen_run6aF_ok as SL.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.strlen_run6aF in SL.
  assert (US : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  replace (wz AddrA.f___interceptor_trampoline_strlen)
    with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.A6A_STRLEN_TR) by (apply bv_eq; reflexivity).
  eapply SL; [ exact RD | exact NN | exact MOD | exact P0 | exact PB | exact SHZ | exact AW | exact RTC | exact RTS | exact MI
             | rewrite US; exact HL | rewrite US; exact SH | rewrite US; exact SZ | rewrite US; exact MP | rewrite US; exact AP
             | reflexivity | exact RI | rewrite US; exact RS | exact RP | exact WS ].
Qed.

(* ===================================================================== *)
(** ** STAGE 2: the closes at the concrete representation (11-15 A0_kitA Section Kit0, r2) *)
(* ===================================================================== *)
Section Kit0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (** the image ranges the closes read *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** zlib's version string: its shadow and the interceptor's window *)
  Hypothesis GS_STR : forall m P n, glob_shzA m -> In (P, n) ZSTRS0 ->
    shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P n.
  (** the strlen interceptor's runtime slots *)
  Hypothesis RTSL : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m.

  (** strlen(P) through the interceptor, called at sp = s1 (target_run's frame base): its premises from the
      invariant and the string's ROM facts *)
  Lemma strlen_ok_of0 : forall F RNG (d : DS) s m c LA LBL errv P str,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    zstr_ok0 m P str -> In (P, zlength str + 1) ZSTRS0 ->
    A_strlenA.strlen_okA RNG m (ac_s1 F) P (to_bytes str) (rslack0 (P + zlength str + 1) 7).
  Proof.
    intros F RNG d s m c LA LBL errv P str AOK ESP FP MO (BA & NN & FB) IN.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOKs as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof (zstrs_range0 P _ IN) as (PR1 & PR2 & PR3 & PR4).
    destruct (GS_STR m P (zlength str + 1) GLOB IN) as (SHZ & AW).
    assert (LS : Z.of_nat (length (to_bytes str)) = zlength str)
      by (unfold to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; rewrite length_map; reflexivity).
    pose proof (rslack0_length (P + zlength str + 1) 7) as LK.
    unfold A_strlenA.strlen_okA.
    split.
    { assert (E : (length (to_bytes str) + S (length (rslack0 (P + zlength str + 1) 7)))%nat
                  = length (to_bytes str ++ Z_to_bv 8 0 :: rslack0 (P + zlength str + 1) 7))
        by (rewrite length_app; reflexivity).
      rewrite E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_rdn psegs m P _ 0 _ BA (le_n _)) as R.
      cbn [skipn] in R. rewrite firstn_all, Z.add_0_r in R. exact R. }
    rewrite LS, LK. change (Z.of_nat 7) with 7.
    unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO in *.
    split; [exact NN|].
    split; [pose proof (Z.mod_pos_bound (- (P + zlength str + 1)) 8 ltac:(lia)); lia|].
    split; [lia|]. split; [lia|].
    split; [exact SHZ|]. split; [exact AW|]. split; [exact RTC|]. split; [exact (RTSL _ _ _ _ _ HP)|].
    split; [exact MI|]. split; [lia|]. split; [lia|].
    split. { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072); [| | | | | exact SZ0]; lia. }
    split. { eapply A_zallocA.stk_mapped; [exact STK| | |]; lia. }
    split; [left; lia|].
    split; [exact FIMG|].
    split. { eapply rng_sub; [exact FSTK| lia| lia]. }
    split. { eapply rng_sub; [exact FIMG| lia| lia]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
    eapply rng_sub; [exact FIMGS| |];
      rewrite ?shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB; Z.div_mod_to_equations; lia.
  Qed.

  (** the invariant after the interceptor (called at sp = s1): it changed only [s1 - 4096, s1) and that window's
      shadow; the frame, the locals and the preservation ride through *)
  Lemma strlen_close0 : forall F RNG (m0 : mem) (d : DS) s m m' c LA LBL errv T X hv sn st h2 fsv,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m -> presFA AI F (winVA F) m0 m ->
    A_strlenA.strlen_keptA m m' (ac_s1 F) ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m' c
    /\ aframeA F T X hv sn st h2 fsv m' /\ afkA F m' /\ presFA AI F (winVA F) m0 m'.
  Proof.
    intros F RNG m0 d s m m' c LA LBL errv T X hv sn st h2 fsv AOK ESP MO FSV AF AK PR0 (AG & SZ' & GR & MI').
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOKs as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    unfold ARM_STACK_A in *.
    assert (S8 : ac_s1 F mod 8 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (SHS : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB) by apply shadow_of_div.
    set (W := [(ac_s1 F - 4096, ac_s1 F); (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)]).
    assert (MU : munch W m m').
    { pose proof (A_zallocA.agree_out_munch _ m m' AG) as Xm. unfold StackA.stk_out, A_zallocA.fr_ivs in Xm.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in Xm.
      rewrite nshz_val in Xm by lia. replace (ac_s1 F - 4096 + 4096) with (ac_s1 F) in Xm by lia.
      replace ((ac_s1 F - 1) / 8 - (ac_s1 F - 4096) / 8 + 1) with 512 in Xm by (clear - S8; Z.div_mod_to_equations; lia).
      exact Xm. }
    assert (WM : wmono psegs m m') by (apply (ShadowKitA.wmono_grow psegs); exact GR).
    assert (WA : warmA F W []).
    { subst W. apply warmA_cons_stk; [lia| lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil]; rewrite ?SHS, !shadow_of_div;
        unfold SHB in *; clear - S8 ESPn A32 ALS ALO AL; Z.div_mod_to_equations; lia. }
    (* W against the image, the heap's blocks and V *)
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrA.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - H1 H2 H3 S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia. }
    assert (DBLK : forall A0 n0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk A0 (A0 + n0) -> 0 <= n0 ->
                   disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in H1.
      subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - H1 H2 S8 ESPn ALS ALO AAB AB47 AL AH. repeat split; Z.div_mod_to_equations; lia. }
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VBK.
    assert (V' : VAT psegs m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DBLK; [| unfold VSIZE; lia].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_sub; [exact VBK| |]; unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia. }
    assert (AF' : aframeA F T X hv sn st h2 fsv m').
    { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv W m m' FSV AF MU WM).
      subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia. }
    assert (MC' : MemInvAc LIB hp AI glob_shzA F RNG d s m' c).
    { apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA
               (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full) (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full)
               GS_ACI ACI_FILE ACI_BUF F RNG d d s s m m' W [] c c LA LBL errv MO AOKs MU WM WA).
      - intros iv [].
      - exact MI'.
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.stk_wmonoA m m' _ _ STK ltac:(lia) WM).
      - eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DIMG; lia.
      - reflexivity.
      - unfold stk_shz0, shz0, u8ro in SZ0, SZ' |- *.
        eapply (A_hsiteA.bytes_at_zero_patchA m m' W); [exact SZ0| exact SZ'| exact MU|].
        intros x Hx Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, ARM_STACK_A in Hx, Hn |- *.
        rewrite nshz_val in Hx, Hn by lia. rewrite !shadow_of_div in Hx, Hn.
        subst W. cbn [outside]. rewrite SHS. unfold SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - eapply (A_hsiteA.scratch_okA_munchA W m m' d d LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |].
        1-4: apply DIMG; lia.
        intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
          as (BK & BS & BT).
        apply DBLK; [exact BK| lia].
      - exact V'.
      - exact REL.
      - exact WF.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    assert (PRW : presFA AI F (winVA F) m m')
      by exact (A_minvA.presF_armA AI F RNG s LA LBL m m' W [] HP AOKs MU WM WA (fun iv H => match H with end)).
    split; [exact MC'|]. split; [exact AF'|].
    split; [exact (ASpKitS.afk_keepVA AI F m m' AOK PRW AK)|].
    exact (ASpPres.presFA_trans AI F _ _ _ _ PR0 PRW).
  Qed.

  (** what the report site reads of a static string: its bytes behind their shadow (a nonempty string) *)
  Lemma report_p_ok0 : forall F RNG (d : DS) s m c LA LBL errv P (str : list Z),
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> In (P, zlength str + 1) ZSTRS0 ->
    0 < zlength str -> shz psegs m P (zlength str).
  Proof.
    intros F RNG d s m c LA LBL errv P str MO IN L0.
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB & _).
    pose proof (zstrs_range0 P _ IN) as (PR1 & PR2 & PR3 & PR4).
    destruct (GS_STR m P (zlength str + 1) GLOB IN) as (SHZ & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dkitF.shz_sub; [exact SHZ| lia| lia| lia| lia].
  Qed.

  (** the footprint the report site reads of a static string *)
  Lemma report_p_rng0 : forall F RNG P (str : list Z), fpA F RNG -> In (P, zlength str + 1) ZSTRS0 ->
    rngF RNG P (zlength str) /\ rngF RNG (shadow_of P) (Z.of_nat (nshz P (zlength str))).
  Proof.
    intros F RNG P str FP IN.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (zstrs_range0 P _ IN) as (PR1 & PR2 & PR3 & PR4).
    assert (N0 : 0 <= zlength str) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; lia).
    assert (NV : Z.of_nat (nshz P (zlength str)) = (P + zlength str - 1) / 8 - P / 8 + 1).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z2Nat.id; [reflexivity|].
      assert (P / 8 - 1 <= (P + zlength str - 1) / 8) by (Z.div_mod_to_equations; lia). lia. }
    split; [eapply rng_sub; [exact FIMG| lia| lia]|].
    eapply rng_sub; [exact FIMGS| |];
      rewrite ?NV; rewrite ?nshz_val by lia; rewrite !shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia.
  Qed.

  (** a static string's address against the report site's layout premises *)
  Lemma report_p_lay0 : forall F P (str : list Z) sp, actx_okA F -> In (P, zlength str + 1) ZSTRS0 ->
    0 <= P /\ P + zlength str + 16 <= 2^47 /\ (P + zlength str <= ac_lo F \/ sp <= P).
  Proof.
    intros F P str sp AOK IN.
    pose proof (zstrs_range0 P _ IN) as (PR1 & PR2 & PR3 & PR4).
    pose proof AOK as (_ & LO & _).
    pose proof (@ATOP_lo rc) as AL.
    split; [lia|]. split; [lia|]. left. lia.
  Qed.

  (** THE CLOSE OF AN ARM THAT ENDS AT THE rc 0 ACCOUNTING PIECE (target_run + 0x2adc): the walk's post
      [A_tr_closeA.arm_selfQA .. A_ACC0 0] (s4 = the op index), then the piece (A14_accA.accA_rc0: the digest and
      last_rc = 0 stored; the digest by A_tr_closeA.acct_digest_rc0A) and the rc 0 counter (A_tr_closeA.arm_cnt0_evtA,
      over A_tr_tailA e3's A_tr_cnt0, to the join). 11-15 A0_kitA.arm_self0_close0, on r2's register file *)
  Lemma arm_self0_close0 : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (r : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      A_tr_closeA.arm_selfQA LIB hp AI glob_shzA F RNG0 k d m0 T sn st fsv gp tp s0 A14_accA.A_ACC0 0 (r, d4) s RNG ms ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (accountD (Z.of_N k) r d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA LIB hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK r d4 s RNG ms HQ.
    unfold A_tr_closeA.arm_selfQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & ER & E).
    destruct E as (FPK & RV6 & RS1 & [c MC] & AF & AK & PR & DI & AFR & FC). subst ms. subst r.
    unfold accountD. apply A_tr_closeA.implMDA_modifyA. cbv beta.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d4 s m c) MC) as (LA & LBL & errv & MO).
    pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & _).
    assert (KR : 0 <= Z.of_N k < 2 ^ 64) by lia.
    unfold arm_regsA.
    eapply (A14_accA.accA_rc0 FR fc (ac_s1 F) (V_A F) _ RNG m c (Z.of_N k) _);
      [ exact KR | apply A_tr_closeA.acct_digest_rc0A | exact WFC | exact V | exact MI | exact RV | exact RV6 | ].
    intros m' y10 y11 V' MI' MU' WM'.
    exact (A_tr_closeA.arm_cnt0_evtA LIB hp AI glob_shzA
             (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full) (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full)
             GS_ACI ACI_FILE ACI_BUF
             F RNG0 RNG k d d4 s c T X hv sn st h2 fsv m0 m m'
             ra gp tp t0 t1 t2 s0 y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N k)) s5 (wz (ac_fr F + 160)) t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MC AF AK PR DI AFR HK BOK BLE BSK FC MU' WM' MI' V').
  Qed.
End Kit0.

(* ===================================================================== *)
(** ** THE TOP of arm 0 (11-15 A0_topA Section Info0, r2) *)
(* ===================================================================== *)
Section Info0.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.

  (** the arm family has op_info_r2 at index 0 (ZArmsGen's r2 arm, = sites/ops/Op0_r2.v) *)
  Hypothesis Z0 : zstepD 0%N = ZArmsGen.op_info_r2 (ptr:=aptrA) psa_so set_so_psa.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_STR : forall m P n, glob_shzA m -> In (P, n) ZSTRS0 ->
    shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P n.
  Hypothesis RTSL : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m.
  (** the sites: the note; the opened report site *)
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB hp AI glob_shzA.

  Theorem info_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 0%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the rc 0 accounting piece, then the close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_selfQA LIB hp AI glob_shzA F RNG 0%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                 A14_accA.A_ACC0 0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (arm_self0_close0 AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG 0%N d m T sn st fsv (wz (ac_gp F))
                  (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & _).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO.
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 0%N d) with (zstepD 0%N d).
    rewrite Z0. unfold ZArmsGen.op_info_r2.
    (* ---- the model: sl <- dsl_u32 (four byte steps) ---- *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_u32 ArmKitM2A.u32f); [intros st0; apply dsl_u32_eval0|].
    rewrite (u32f_four0 d). cbn [fst snd].
    set (dA := snd (A_hsiteS.u8DA d)) in *.
    set (dB := snd (A_hsiteS.u8DA dA)) in *.
    set (dC := snd (A_hsiteS.u8DA dB)) in *.
    set (d2 := snd (A_hsiteS.u8DA dC)) in *.
    set (P := to_bytes (d_prog d)) in *.
    assert (MF0 : mf 0 d d) by exact (mf_refl 0 d ltac:(lia) RM1).
    (* ==== a0r_s0: zlibVersion ; zlibCompileFlags ; a2 = V.pc ; a1 = V.frame_end ==== *)
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c LA LBL errv AOKs FP MO0 PLP)
      as (V0 & PB0 & MI0 & PRE0 & PL0 & SZP0 & RV0 & RP0 & FV0 & FPg0 & FPS0 & _).
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 0%N) with A_A00_walk.A0R_ENTRY.
    eapply (A_A00_walk.a0r_s0 FR fc (ac_s1 F) (V_A F) _ RNG m c); [exact V0| exact MI0| exact RV0| exact FV0|].
    (* ==== a0r_r0: read 1 (the u32's byte 0), at d / c / m ==== *)
    eapply (A_A00_walk.a0r_r0 FR fc (ac_s1 F) (V_A F) _ RNG m c P);
      [ exact V0 | exact PB0 | exact MI0 | exact PRE0 | exact PL0 | exact SZP0 | exact RV0 | exact RP0 | exact FV0
      | exact FPg0 | exact FPS0 | ].
    intros m1 y10a y13a V1 _ MI1 _ MU1 WM1.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 d dA s m m1 c LA LBL errv
                T X hv sn st h2 fsv AOK ESP MO0 eq_refl DI MF0 ltac:(lia) FSV AF AK (ASpPres.presFA_refl AI F (winVA F) m)
                V1 MI1 MU1 WM1)
      as (UB0 & MC1 & AF1 & AK1 & PR1 & DI1 & MF1 & KD1).
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (proj1 KD1) as EP1.
    assert (PLP1 : 0 < zlength (d_prog dA)) by (rewrite EP1; exact PLP).
    (* ==== a0r_r1: read 2 (byte 1), at dA / c1 / m1 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG dA s m1 c1) MC1) as (LA1 & LBL1 & errv1 & MO1).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dA s m1 c1 LA1 LBL1 errv1 AOKs FP MO1 PLP1)
      as (V1' & PB1 & MI1' & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    rewrite EP1 in PB1, PRE1.
    change (wz (mv_frame_end c)) with (wz (mv_frame_end c1)).
    eapply (A_A00_walk.a0r_r1 FR fc (ac_s1 F) (V_A F) _ RNG m1 c1 P);
      [ exact V1' | exact PB1 | exact MI1' | exact PRE1 | exact PL1 | exact SZP1 | exact RV1 | exact RP1 | exact FV1
      | exact FPg1 | exact FPS1 | ].
    intros m2 y10b y14b V2 _ MI2 _ MU2 WM2.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 dA dB s m1 m2 c1 LA1 LBL1 errv1
                T X hv sn st h2 fsv AOK ESP MO1 eq_refl DI1 MF1 ltac:(lia) FSV AF1 AK1 PR1 V2 MI2 MU2 WM2)
      as (UB1 & MC2 & AF2 & AK2 & PR2 & DI2 & MF2 & KD2).
    set (c2 := set_pc c1 (u8_pc c1)) in *.
    assert (EP2 : d_prog dB = d_prog d) by (rewrite (proj1 KD2); exact EP1).
    assert (PLP2 : 0 < zlength (d_prog dB)) by (rewrite EP2; exact PLP).
    (* ==== a0r_r2: read 3 (byte 2), at dB / c2 / m2 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG dB s m2 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dB s m2 c2 LA2 LBL2 errv2 AOKs FP MO2 PLP2)
      as (V2' & PB2 & MI2' & PRE2 & PL2 & SZP2 & RV2 & RP2 & FV2 & FPg2 & FPS2 & _).
    rewrite EP2 in PB2, PRE2.
    change (wz (mv_frame_end c1)) with (wz (mv_frame_end c2)).
    eapply (A_A00_walk.a0r_r2 FR fc (ac_s1 F) (V_A F) _ RNG m2 c2 P);
      [ exact V2' | exact PB2 | exact MI2' | exact PRE2 | exact PL2 | exact SZP2 | exact RV2 | exact RP2 | exact FV2
      | exact FPg2 | exact FPS2 | ].
    intros m3 y14c y15c V3 _ MI3 _ MU3 WM3.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 dB dC s m2 m3 c2 LA2 LBL2 errv2
                T X hv sn st h2 fsv AOK ESP MO2 eq_refl DI2 MF2 ltac:(lia) FSV AF2 AK2 PR2 V3 MI3 MU3 WM3)
      as (UB2 & MC3 & AF3 & AK3 & PR3 & DI3 & MF3 & KD3).
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    assert (EP3 : d_prog dC = d_prog d) by (rewrite (proj1 KD3); exact EP2).
    assert (PLP3 : 0 < zlength (d_prog dC)) by (rewrite EP3; exact PLP).
    (* ---- the model's slen from the machine's three pieces ---- *)
    set (b0 := u8_val c P) in *. set (b1 := u8_val c1 P) in *. set (b2 := u8_val c2 P) in *.
    set (b3 := u8_val c3 P).
    pose proof (u8_val_range c P) as B0R. pose proof (u8_val_range c1 P) as B1R.
    pose proof (u8_val_range c2 P) as B2R. pose proof (u8_val_range c3 P) as B3R.
    fold b0 in B0R. fold b1 in B1R. fold b2 in B2R. fold b3 in B3R.
    set (n := Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536)).
    assert (ELEN : Z.land (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 1048575 = n)
      by exact (len20_0 b0 b1 b2 b3 B0R B1R B2R B3R).
    assert (NR : 0 <= n < 2 ^ 20).
    { rewrite <- ELEN. change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
    assert (B2M : 0 <= b2 mod 16 * 65536 < 2 ^ 64)
      by (pose proof (Z.mod_pos_bound b2 16 ltac:(lia)) as Xm; clear - Xm; lia).
    (* ==== a0r_s5: the fourth byte skipped ; compressBound ; the note's call, at dC / c3 / m3 ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG dC s m3 c3) MC3) as (LA3 & LBL3 & errv3 & MO3).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dC s m3 c3 LA3 LBL3 errv3 AOKs FP MO3 PLP3)
      as (V3' & PB3 & MI3' & PRE3 & PL3 & SZP3 & RV3 & RP3 & FV3 & FPg3 & FPS3 & _).
    rewrite EP3 in PB3, PRE3.
    change (wz (mv_frame_end c2)) with (wz (mv_frame_end c3)).
    eapply (A_A00_walk.a0r_s5 FR fc (ac_s1 F) (V_A F) _ RNG m3 c3 P b0 (b1 * 256) (b2 mod 16 * 65536));
      [ exact V3' | exact PB3 | exact MI3' | exact PRE3 | exact PL3 | exact SZP3 | exact RV3 | exact RP3 | exact FV3
      | exact FPg3 | exact FPS3 | lia | lia | exact B2M | exact NR | ].
    intros m4 y14d V4 _ MI4 _ MU4 WM4.
    destruct (A38_kitA.rd8_closeA AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG m d 0 dC d2 s m3 m4 c3 LA3 LBL3 errv3
                T X hv sn st h2 fsv AOK ESP MO3 eq_refl DI3 MF3 ltac:(lia) FSV AF3 AK3 PR3 V4 MI4 MU4 WM4)
      as (UB3 & MC4 & AF4 & AK4 & PR4 & DI4 & MF4 & KD4).
    set (c4 := set_pc c3 (u8_pc c3)) in *.
    apply ExecF.evtF_done.
    (* ---- the model's note, in the machine's terms ---- *)
    assert (ESL : Z.land (fst (A_hsiteS.u8DA d) + 256 * fst (A_hsiteS.u8DA dA)
                          + 65536 * (fst (A_hsiteS.u8DA dB) + 256 * fst (A_hsiteS.u8DA dC))) 1048575 = n).
    { rewrite UB0, UB1, UB2, UB3, EP1, EP2, EP3. fold P. fold b0 b1 b2 b3. rewrite <- ELEN. f_equal. lia. }
    cbv zeta. rewrite ESL.
    pose proof (cbm_range0 n) as CBR.
    assert (FLR : 0 <= zlibCompileFlags_m < 2^32) by (unfold zlibCompileFlags_m; lia).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF4) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG d2 s m4 c4 P_A00_line.ZF_info_r2 (info_line0 n)
                [PA_lu zlibCompileFlags_m; PA_lu (compressBound_m n)] A_A00_walk.A0R_FMT (ac_s1 F) []).
      - (* N1  actx_siteA F *) exact AOKs.
      - (* N2  fpA F RNG *) exact FP.
      - (* N3  MINVC F RNG d s m c *) exact MC4.
      - (* N4  sm_free, class 0 *) exact SMF0.
      - (* N5  sm_free, class 3 *) exact SMF3.
      - (* N6  SP-LOW *) unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia.
      - (* N7  SP-TOP: sp + 8 * zlength [] <= ac_sp F - 32 *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia.
      - (* N8  SP-ALIGN *) clear - A32 ESPn; Z.div_mod_to_equations; lia.
      - (* N9  STW-BYTES *) cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia.
      - (* N10 FMT *) unfold A_A00_walk.A0R_FMT; vm_compute; reflexivity.
      - (* N11 ARGS *)
        cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA];
          split; [split; [clear - FLR; lia| rewrite unsigned_lit by (clear - FLR; lia); reflexivity]|];
          split; [split; [clear - CBR; lia| rewrite unsigned_lit by (apply cbm_range0); reflexivity]| exact I].
      - (* N12 RENDERS *) exact (P_A00_line.zline_info_r2 _ _ FLR CBR).
      - (* N13 FP-CALLS *) vm_compute; reflexivity.
      - (* N14 LINE-LEN *) apply info_line0_len.
      - (* N15 LINE-BYTES *) apply info_line0_bytes.
      - (* N16 OUT-ROOM *) exact OB2.
      - (* N17 frm0 fc *) exact FRM. }
    cbv beta. intros [[] d3'] st3 RNG3 ms3 (FPLE3 & PO3).
    destruct PO3 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR3 & fc3 & m5 & -> & FRM3
                     & Ed3 & MC5 & PR5 & MUN5 & WMN5 & KP5).
    cbn [fst snd] in Ed3, MC5 |- *. subst d3'. cbv beta.
    pose proof (mf_pcfe _ _ _ MF4) as PC4.
    set (l1 := info_line0 n) in *.
    change (A_nsiteS.vnote_dA true l1 d2) with (vnote_d true l1 d2) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply info_line0_len).
    assert (DI5 : dinv (vnote_d true l1 d2)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OB2| exact DI4]).
    assert (MF5 : mf 1 d (vnote_d true l1 d2)).
    { replace 1 with (0 + 1) by reflexivity.
      eapply mf_trans; [exact MF4| apply vnote_d_mf; [clear - LL1; lia| exact PC4]| lia| lia]. }
    set (d3 := vnote_d true l1 d2) in *.
    match type of MC5 with MemInvAc _ _ _ _ _ _ _ _ _ ?cx => set (c5 := cx) in * end.
    assert (FP3 : fpA F RNG3)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG3 RNG _ _ m AOKs HP FPLE3 FP).
    assert (AF5 : aframeA F T X hv sn st h2 fsv m5).
    { pose proof AF4 as AFc. unfold aframeA in AFc |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AFc|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KP5. clear - Ha S1R. lia. }
    assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR5 AK4).
    assert (PR5' : presFA AI F (winVA F) m m5) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR4 PR5).
    assert (OB3 : d_out_bytes d3 + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF5) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
    pose proof (mf_pcfe _ _ _ MF5) as PC5.
    (* ==== a0r_s6: to the strlen trampoline ; strlen(version) ; a0r_s7: the report's call ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 d3 st3 m5 c5) MC5) as (LA5 & LBL5 & errv5 & MO5).
    pose proof MO5 as (V5o & REL5 & WF5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & SPC5
                       & MI5o & STK5 & AUX5 & RTC5 & SZ05 & SW5 & SHZV5 & GLOB5 & VHU5 & PEN5).
    pose proof (zver_rom0 m5 MI5o) as (ZV5 & ZVIN).
    pose proof (strlen_ok_of0 AI glob_shzA GS_STR RTSL F RNG3 d3 st3 m5 c5 LA5 LBL5 errv5 A_A00_walk.A0R_VER zlibVersion_m
                  AOK ESP FP3 MO5 ZV5 ZVIN) as SOK1.
    rewrite (ret_pc_even A_A00_walk.A0R_RET_NOTE) by (unfold A_A00_walk.A0R_RET_NOTE; first [lia | reflexivity]).
    apply A_zallocA.implMDA_prefix.
    eapply (A_A00_walk.a0r_s6 FR3 fc3 (ac_s1 F) _ RNG3 m5).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (strlen_call0 RNG3 m5 (ac_s1 F) A_A00_walk.A0R_VER (to_bytes zlibVersion_m)
                (rslack0 (A_A00_walk.A0R_VER + zlength zlibVersion_m + 1) 7)); [exact SOK1| lia]. }
    intros ms' (z0 & z1 & z2 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m6 & -> & AG6 & SZ6 & GR6 & MI6).
    assert (US1 : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit; lia).
    rewrite US1 in AG6, SZ6.
    destruct (strlen_close0 AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG3 m d3 st3 m5 m6 c5 LA5 LBL5 errv5
                T X hv sn st h2 fsv AOK ESP MO5 FSV AF5 AK5 PR5' (conj AG6 (conj SZ6 (conj GR6 MI6))))
      as (MC6 & AF6 & AK6 & PR6).
    rewrite (ret_pc_even A_A00_walk.A0R_RET_SL) by (unfold A_A00_walk.A0R_RET_SL; first [lia | reflexivity]).
    replace (Z.of_nat (length (to_bytes zlibVersion_m))) with (zlength zlibVersion_m)
      by (unfold to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; rewrite length_map; reflexivity).
    eapply (A_A00_walk.a0r_s7 FR3 fc3 (ac_s1 F) (V_A F) _ RNG3 m6 (zlength zlibVersion_m)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== the report "  version" ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 d3 st3 m6 c5) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (V6o & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36
                       & ERR6 & SPC6 & MI6o & STK6 & AUX6 & RTC6 & SZ06 & SW6 & SHZV6 & GLOB6 & VHU6 & PEN6).
    pose proof (zver_rom0 m6 MI6o) as ((ZVB6 & _ & ZVF) & _).
    pose proof (report_p_rng0 F RNG3 A_A00_walk.A0R_VER zlibVersion_m FP3 ZVIN) as (RG6 & RGS6).
    pose proof (report_p_lay0 F A_A00_walk.A0R_VER zlibVersion_m (ac_s1 F) AOK ZVIN) as (LY6a & LY6b & LY6c).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (RSITE F RNG3 d3 st3 m6 c5 LA6 LBL6 errv6 (DslBytes.s "  version") zlibVersion_m A_A00_walk.A0R_STR_VERSION
                A_A00_walk.A0R_VER 0 (ac_s1 F) (wz 0)).
      - (* R1  actx_siteA F *) exact AOKs.
      - (* R2  fpA F RNG *) exact FP3.
      - (* R3  MINVO F RNG d s m c LA LBL errv *) exact MO6.
      - (* R4  sm_free, class 0 *) exact SMF0.
      - (* R5  sm_free, class 3 *) exact SMF3.
      - (* R6  SP-LOW *) unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia.
      - (* R7  SP-TOP: sp <= ac_sp F - 32 *) clear - ESPn; lia.
      - (* R8  SP-ALIGN *) clear - A32 ESPn; Z.div_mod_to_equations; lia.
      - (* R9  WHAT-ROW *) unfold A_A00_walk.A0R_STR_VERSION; vm_compute; reflexivity.
      - (*     WHAT-LEN *) vm_compute; intros Hc; discriminate Hc.
      - (*     RV-RANGE *) lia.
      - (*     RCW *) rewrite unsigned_lit by lia; reflexivity.
      - (*     P-BYTES *) exact ZVF.
      - (*     P-ROM *) exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app psegs _ _ _ _) ZVB6)).
      - (*     P-SHZ *)
        intros ZL; exact (report_p_ok0 AI glob_shzA GS_STR F RNG3 d3 st3 m6 c5 LA6 LBL6 errv6 A_A00_walk.A0R_VER
                            zlibVersion_m MO6 ZVIN ZL).
      - (*     P-LOW *) exact LY6a.
      - (*     P-HIGH *) exact LY6b.
      - (*     P-APART *) exact LY6c.
      - (*     P-RNG *) exact RG6.
      - (*     P-SHADOW-RNG *) exact RGS6.
      - (*     OUT-ROOM *) exact OB3.
      - (*     frm0 fc *) exact FRM3. }
    cbv beta. intros [[] d4'] st5 RNG5 ms5 (FPLE5 & PO5).
    destruct PO5 as (p0 & p1 & p2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & FR5 & fc5 & m7 & -> & FRM5
                     & Ed5 & MO7 & PR7 & MUN7 & WMN7 & KP7).
    cbn [fst snd] in Ed5, MO7 |- *. subst d4'. cbv beta.
    set (l2 := report_line (DslBytes.s "  version") 0 zlibVersion_m) in *.
    assert (LL2 : 1 <= @zlength Z l2 <= 239) by (apply ATopKitA.report_line_lenA; vm_compute; lia).
    change (A_nsiteS.vnote_dA true l2 d3) with (vnote_d true l2 d3) in *.
    assert (DI6 : dinv (vnote_d true l2 d3)) by (apply vnote_d_dinv; [clear - LL2; lia| exact OB3| exact DI5]).
    assert (MF6 : mf 2 d (vnote_d true l2 d3)).
    { replace 2 with (1 + 1) by reflexivity.
      eapply mf_trans; [exact MF5| apply vnote_d_mf; [clear - LL2; lia| exact PC5]| lia| lia]. }
    set (d4 := vnote_d true l2 d3) in *.
    match type of MO7 with MemInvAo _ _ _ _ _ _ _ _ _ ?cx _ _ _ => set (c7 := cx) in * end.
    assert (FP5 : fpA F RNG5)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG3 RNG5 RNG _ _ m AOKs HP FPLE5 FP3).
    assert (FPLE05 : fpk (ac_L F) RNG RNG5)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE3| exact FPLE5]).
    assert (AF7 : aframeA F T X hv sn st h2 fsv m7).
    { pose proof AF6 as AFc. unfold aframeA in AFc |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AFc|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KP7. clear - Ha S1R. lia. }
    assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m6 m7 AOK PR7 AK6).
    assert (PR7' : presFA AI F (winVA F) m m7) by exact (ASpPres.presFA_trans AI F _ _ _ _ PR6 PR7).
    assert (MC7 : MemInvAc LIB hp AI glob_shzA F RNG5 d4 st5 m7 c7)
      by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG5 _ st5 m7 _)); exists LA6, LBL6, errv6; exact MO7).
    (* ==== ret DSL_OK ; a0r_s8: to the rc 0 accounting piece ; the walk's post ==== *)
    apply A_hsiteA.implMDA_retD'.
    rewrite (ret_pc_even A_A00_walk.A0R_RET_REP) by (unfold A_A00_walk.A0R_RET_REP; first [lia | reflexivity]).
    eapply (A_A00_walk.a0r_s8 FR5 fc5 _ RNG5 m7).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    change (wz A_A00_walk.A0R_ACC0) with (wz A14_accA.A_ACC0).
    eapply (A_tr_closeA.arm_selfQ_introA LIB hp AI glob_shzA F RNG RNG5 0%N A14_accA.A_ACC0 0 d d4 st5
              T X hv sn st h2 fsv m m7).
    eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG5 d d4 st5 m m7 _ T X hv sn st h2 fsv 2);
      [ exact FPLE05 | exact FP5 | exact ESP | exact AOK | exact MC7 | exact AF7 | exact AK7
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR7'| exact WVA]
      | exact DI6 | exact MF6 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM5 ].
  Qed.

  (** the forms the machine record asks, by the contract's own lifts *)
  Theorem info_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 0%N.
  Proof. apply arm_stmtAx_of. exact info_A. Qed.
  Theorem info_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 0%N.
  Proof. apply arm_stmtAxT_of. exact info_Ax. Qed.
  Theorem info_AxTS :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 0%N.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS_of. exact info_AxT. Qed.

  (** the budget and block keeps of arm 0's model (as P_A00's BK0 / BKK0: the composition discharges them from Z0) *)
  Hypothesis BK0 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.
  Hypothesis BKK0 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 0%N.

  (** ROW A_A00 (                edition 2, at the composition's instance) *)
  Theorem A_A00_proof_lemma : A_A00.A_A00_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold A_A00.A_A00_stmt.
    exact (ArmBudAS.arm_stmtAxTSB_of0 RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 0%N
             info_AxTS BK0 BKK0).
  Qed.
End Info0.
