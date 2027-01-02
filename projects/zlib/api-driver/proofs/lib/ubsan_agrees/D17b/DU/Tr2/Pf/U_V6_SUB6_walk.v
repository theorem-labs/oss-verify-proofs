(*                          (api r2          UBSAN, pin                     , lps         ): the machine walk of the VM
   frame's CHECK arm alloc (sub 7, VM sub-op table word 6, entry U_V_stmts.P_V_ALLOC = target_run+0x1ce8). Port of the 11-15
   plain D17b/DP/Sp/P_tr_Vc.v tr_V7 (l.224) to the r2 UBSan pin:
   - the schedule count is a CALL here (jal tramp_alloc_count,                                   ), not an inline read of the
         cells;
   - the u32 operand read is a CALL here (jal dsl_u32, D17b/DU/Sp/U_u32.dsl_u32_spec), not four inline dsl_u8;
   - the arm ends at one of two r2 UBSan note calls: the short note block (target_run+0x1d08, ra target_run+0x1d10, a `j
     P_T_FAIL` stub =              's U_S06_VOP_wH.tr_F_stub) or the want/got note block (target_run+0x26bc / +0x26c4, ra
     target_run+0x26dc, "bne s1,s0 -> P_T_FAIL; j P_JOIN" =              's shared U_Vchk_lib.tr_Rwg, 11-15 tr_Twg_ret).
   dsl.h fa6ddf48 l.1394-1398: "got = tramp_alloc_count() - V->alloc_base; if (!dsl_expect_need(V, 4)) short-line; else
   { want = dsl_u32(V); ok = want == got; dsl_vnote(V, "expect alloc want=%lu got=%lu %s\n", want, got, ok ? "pass" : "FAIL") }".
   Imports:       (   ) D17b/DU/{     , Sp/U_u8, Sp/U_u32, Tr2/PSpFrame, Tr2/Seg/U_V_stmts};              's published
   D17b/DU/Tr2/Pf/U_S06_VOP_wH (29955ed2; subw_mod32). Tree path D17b/DU/Tr2/Pf/U_V6_SUB6_walk.v (module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_V6_SUB6_walk). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* the fixed VM labels: P_V_ALLOC, P_T_FAIL *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U_S06_VOP_wH.   (* subw_mod32 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** the alloc arm's format strings and the pass/FAIL words (r2 UBSan, by AddrU name) *)
Definition P_FMT_ALLOC_SHORT : Z := AddrU.a_target_run_56.   (** "expect alloc short FAIL\n" *)
Definition P_FMT_ALLOC : Z := AddrU.a_target_run_76.         (** "expect alloc want=%lu got=%lu %s\n" *)
Definition P_STR_PASS : Z := AddrU.a_target_run_73.          (** "pass" *)
Definition P_STR_FAIL : Z := AddrU.a_target_run_60.          (** "FAIL" *)
Definition pf_str (ok : bool) : Z := if ok then P_STR_PASS else P_STR_FAIL.

Local Ltac unf := unfold plregs, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_V_ALLOC, P_T_FAIL,
                         P_FMT_ALLOC_SHORT, P_FMT_ALLOC, P_STR_PASS, P_STR_FAIL, P_VH_OFF, P_VH_END in *.

(** ** "(unsigned)(count - alloc_base)" as zstep leaves it: subw, then slli 32 / srli 32 (11-15 P_tr_Vc.v:192-209) *)
Lemma land_ones64 : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma land_ones32 : forall x, Z.land x 4294967295 = x mod 2^32.
Proof. intros x. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma subw_land32 : forall n ab, Z.land (Z.land (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab)))) 18446744073709551615) 4294967295 = (n - ab) mod 2^32.
Proof.
  intros n ab. rewrite land_ones32, land_ones64. rewrite <- (unsigned_lit_wrap (bv_swrap 32 _)). apply subw_mod32.
Qed.

(** ** V_alloc, target_run+0x1ce8 (11-15 P_tr_Vc.v:224 tr_V7) *)
Lemma tr_V7 : forall (Q : machine_state -> Prop) (SPF c cl lo n : Z) (v : vmc) (payload : list byte) (bits : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
  VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload -> u8_pre (SPF + P_V_OFF) v payload ->
  stk psegs m lo SPF ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  let got := (n - mv_alloc_base v) mod 2^32 in
  let want := u32_val v payload in
  (* exit 1: fewer than 4 operand bytes: the short note (ra target_run+0x1d10) *)
  (forall (y12 : word), mv_frame_end v - mv_pc v < 4 ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1d10))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_ALLOC_SHORT) y12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: the want/got note (ra target_run+0x26dc): s0 = got, s1 = want *)
  (forall (m' : word -> option byte), 4 <= mv_frame_end v - mv_pc v ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (u32_pc v payload)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24); (SPF - 32, SPF)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SPF ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x26dc))) x3 x4 x5 x6 x7 (Z_to_bv 64 got) (Z_to_bv 64 want)
                          (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_ALLOC) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_str (want =? got)))
                          x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_ALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros LO PLO V WF MI PB PRE ST ALLOCINJ NB. cbv zeta. intros K1 K2. unf. unfold P_V_OFF in *.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_alloc_base v WF) as R3. unfold zu64, zu32 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  (* jal tramp_alloc_count *)
  zstep.
  eapply evt_cut; [eapply (allocinj_alloc_count_spec); [exact ALLOCINJ| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1cec))) by (cbn; lia).
  vat_open V.
  (* ld pc ; ld fe ; sub avail ; li 3 ; bltu 3,avail -> the operand *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 4) as [LT|GE].
  { br_f Br. clear Br. (* auipc ; addi fmt ; addi a0 ; jal dsl_vnote *) zstep. zstep. zstep. zstep. apply (K1 _ LT). }
  br_t Br. clear Br.
  (* lw alloc_base ; subw ; slli 32 ; srli 32 (s0 = got) ; addi a0 ; jal dsl_u32 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V0 : VAT psegs mx (SPF + 504) v) by (vat_close; exact V) end. clear V.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 504) v payload lo); [exact V0| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
  cbv beta. intros ms2 (z1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1fb0))) by (cbn; lia).
  rewrite subw_land32.
  pose proof (u32_bounds (mv_frame_end v) payload (mv_pc v) LE) as [WR _]. change (fst (u32_fun _ _ _)) with (u32_val v payload) in WR.
  pose proof (Z.mod_pos_bound (n - mv_alloc_base v) (2^32) ltac:(lia)) as GR.
  (* mv s1,a0 ; beq a0,s0 *)
  zstep. zstep.
  destruct (Z.eqb_spec (u32_val v payload) ((n - mv_alloc_base v) mod 2^32)) as [E|NE].
  - br_t Br. clear Br.
    (* (+0x26bc) auipc ; addi a4 "pass" ; (+0x26c4) auipc ; addi a1 fmt ; addi a0 ; mv a2,s1 ; mv a3,s0 ; jal dsl_vnote *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K2; [exact GE| exact V1| exact PB1| exact MU1| exact WM1| exact MI1| exact ST1].
  - br_f Br. clear Br.
    (* auipc ; addi a4 "FAIL" ; j +0x26c4 ; auipc ; addi a1 fmt ; addi a0 ; mv a2,s1 ; mv a3,s0 ; jal dsl_vnote *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K2; [exact GE| exact V1| exact PB1| exact MU1| exact WM1| exact MI1| exact ST1].
Qed.
