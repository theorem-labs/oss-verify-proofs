(*                           (api r2          UBSAN, pin                     , lps         ): the machine walks of the VM
   frame's CHECK arms last (sub 3, entry U_V_stmts.P_V_LAST = target_run+0x1c64) and live (sub 4, P_V_LIVE = target_run+0x1c7c).
   Port of the 11-15 plain D17b/DP/Sp/P_tr_Vc.v (tr_V3 l.127, tr_Twg_ret98 l.112, live_hit / live_cnt l.539-545, live_bit_eq
   l.553, tr_live_loop l.568, tr_V4 l.609, tr_Twg_retA8 l.404) to the r2 UBSan pin: the operand reads are OUT OF LINE
   (D17b/DU/Sp/U_u8.dsl_u8_spec, built); V at SPF + 504; the live count walks V.h from s6 = SPF + 696 to s9 = SPF + 1080 with
   the count in s2, kind in s0, want in s1; the line returns are target_run+0x2704 (last: bne s0,s1) and target_run+0x2744
   (live, shared with count: bne s1,s2). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.   (* LAST: P_V_LAST, P_V_LIVE, P_T_FAIL *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** ** format strings, pass/FAIL words and the return points (r2 UBSan, by AddrU name / symbol + offset) *)
Definition P_FMT_LAST_SHORT : Z := AddrU.a_target_run_51.    (** "expect last short FAIL\n" *)
Definition P_FMT_LAST_UNKNOWN : Z := AddrU.a_target_run_58.  (** "expect last want=%u unknown FAIL\n" *)
Definition P_FMT_LAST : Z := AddrU.a_target_run_77.          (** "expect last want=%u got=%d %s\n" *)
Definition P_FMT_LIVE_SHORT : Z := AddrU.a_target_run_52.    (** "expect live short FAIL\n" *)
Definition P_FMT_LIVE_RANGE : Z := AddrU.a_target_run_59.    (** "expect live kind=%u range FAIL\n" *)
Definition P_FMT_LIVE : Z := AddrU.a_target_run_78.          (** "expect live kind=%u want=%u got=%u %s\n" *)
Definition P_STR_PASS : Z := AddrU.a_target_run_73.          Definition P_STR_FAIL : Z := AddrU.a_target_run_60.
Definition pf_str (ok : bool) : Z := if ok then P_STR_PASS else P_STR_FAIL.
Definition P_R_SHORT : Z := (addr! (AddrU.f_target_run + 0x1d10)).   (** after the short lines: j P_T_FAIL *)
Definition P_R3 : Z := (addr! (AddrU.f_target_run + 0x2704)).        (** after the last line: bne s0,s1 -> fail; j join *)
Definition P_R4 : Z := (addr! (AddrU.f_target_run + 0x2744)).        (** after the live / count line: bne s1,s2 -> fail; j join *)
Definition P_LIVE_LOOP : Z := (addr! (AddrU.f_target_run + 0x25d0)). Definition P_LIVE_DONE : Z := (addr! (AddrU.f_target_run + 0x25f8)).

Local Ltac unf := unfold plregs, P_FNV_BASIS, P_JOIN, P_DSL_VNOTE, P_V_LAST, P_V_LIVE, P_T_FAIL, P_R_SHORT, P_R3, P_R4, P_LIVE_LOOP, P_LIVE_DONE,
                         P_FMT_LAST_SHORT, P_FMT_LAST_UNKNOWN, P_FMT_LAST, P_FMT_LIVE_SHORT, P_FMT_LIVE_RANGE, P_FMT_LIVE,
                         P_VH_OFF, P_VH_END, P_V_OFF, P_TR_FRAME in *.

Lemma set_pc_set_pc : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

(* ==================================================================== *)
(** ** the line returns *)
(* ==================================================================== *)
(** target_run+0x2704, after the last line: "if (s0 != s1) goto fail; goto join" (s0 = want, s1 = got; 11-15 tr_Twg_ret98) *)
Lemma tr_R3 : forall (Q : machine_state -> Prop) (SPF c cl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 got) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_R3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(** target_run+0x2744, after the live (and count) line: "if (s1 != s2) goto fail; goto join" (s1 = want, s2 = got; 11-15 tr_Twg_retA8) *)
Lemma tr_R4 : forall (Q : machine_state -> Prop) (SPF c cl want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x26 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31)
                 F (Z_to_bv 64 (if want =? got then P_JOIN else P_T_FAIL)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 want) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_R4) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

(* ==================================================================== *)
(** ** V_last, target_run+0x1c64: "if (avail < 1) short-line else { want = dsl_u8(V); if (want > DSL_NONE) unknown-line else
       line(want, last_rc, want == last_rc) }" (11-15 tr_V3) *)
(* ==================================================================== *)
Lemma tr_V3 : forall (Q : machine_state -> Prop) (SPF c cl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> u8_pre (SPF + P_V_OFF) v payload ->
  let want := zbyte_at payload (mv_pc v) in
  (* exit 1: no operand byte: the short line (ra target_run+0x1d10, then j fail) *)
  (mv_frame_end v = mv_pc v ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_SHORT) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_LAST_SHORT)
                          x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: want > DSL_NONE: the unknown FAIL line (ra = the fail tail), a2 = want; V.pc advanced *)
  (forall (m' : word -> option byte) (y13 : word), mv_pc v < mv_frame_end v -> 4 <= want ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (mv_pc v + 1)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_T_FAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 want) x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_LAST_UNKNOWN)
                          (Z_to_bv 64 want) y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the want/got line (ra target_run+0x2704): s0 = want, s1 = got = last_rc, a4 = pass/FAIL *)
  (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> want <= 3 ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (mv_pc v + 1)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R3) x3 x4 x5 x6 x7 (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_LAST) (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v)) (Z_to_bv 64 (pf_str (want =? mv_last_rc v)))
                          x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_LAST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PRE. cbv zeta. intros K1 K2 K3. unf.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_last_rc v WF) as R3.
  unfold zu64, zi31 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof V as V0.
  vat_open V.
  (* ld pc ; ld fe ; bne fe,pc -> operand *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  { br_f Br. clear Br. (* auipc ; addi fmt ; j +0x1d08 ; addi a0 ; jal *) zstep. zstep. zstep. zstep. zstep. apply (K1 EQ). }
  br_t Br. clear Br.
  (* +0x1e8c: addi a0 ; jal dsl_u8 *)
  zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) v payload m); [exact V0| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1e94))) by (cbn; lia).
  unfold u8_val in *. unfold u8_pc in V1. replace (mv_pc v <? mv_frame_end v) with true in * by (symmetry; apply Z.ltb_lt; lia).
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  (* mv s0,a0 ; li a0,4 ; bltu s0,a0 -> compare *)
  zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (zbyte_at payload (mv_pc v)) 4) as [LT4|GE4].
  2:{ br_f Br. clear Br. (* auipc ; addi fmt ; j +0x1f30 ; addi a0 ; mv a2,s0 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m1 y13); [lia| lia| exact V1| exact PB1| exact MU1| exact WM1| exact MI1]. }
  br_t Br. clear Br.
  (* +0x25b4: lw s1,last_rc ; beq s0,s1 *)
  pose proof V1 as V1c. vat_open V1.
  zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
  pose proof (fun m' => K3 m') as K3'. clear K3.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v)) (mv_last_rc v)) as [E|NE2].
  - br_t Br. clear Br. (* +0x26e4: auipc ; addi pass ; +0x26ec: auipc ; addi fmt ; addi a0 ; mv a2 ; mv a3 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (zbyte_at payload (mv_pc v) =? mv_last_rc v) with true in K3' by (symmetry; apply Z.eqb_eq; exact E).
    unfold pf_str, P_STR_PASS in K3'.
    eapply K3'; [lia| lia| exact V1c| exact PB1| exact MU1| exact WM1| exact MI1].
  - br_f Br. clear Br. (* auipc ; addi FAIL ; j +0x26ec ; auipc ; addi fmt ; addi a0 ; mv a2 ; mv a3 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (zbyte_at payload (mv_pc v) =? mv_last_rc v) with false in K3' by (symmetry; apply Z.eqb_neq; exact NE2).
    unfold pf_str, P_STR_FAIL in K3'.
    eapply K3'; [lia| lia| exact V1c| exact PB1| exact MU1| exact WM1| exact MI1].
Qed.

(* ==================================================================== *)
(** ** the expect-live count over V's cell record (RULING      11-15 D17b/DP/Sp/P_tr_Vc.v l.539-545 and l.553, same names; the
       11-15 module is image-dependent and has no r2 build) *)
(* ==================================================================== *)
(** 11-15 P_tr_Vc.v:539 *)
Definition live_hit (kind kd : Z) : bool := negb (kd =? 0) && ((kind =? 0) || (Z.land kd 4294967295 =? kind)).
(** 11-15 P_tr_Vc.v:540 *)
Fixpoint live_cnt (kind : Z) (hs : list (Z * Z * Z)) : Z :=
  match hs with [] => 0 | (kd, _, _) :: t => (if live_hit kind kd then 1 else 0) + live_cnt kind t end.
(** 11-15 P_tr_Vc.v:542 *)
Lemma live_cnt_range : forall kind hs, 0 <= live_cnt kind hs <= Z.of_nat (length hs).
Proof. intros kind hs. induction hs as [|[[kd p] n] hs IH]; cbn [live_cnt length]; [lia|]. destruct (live_hit kind kd); lia. Qed.

(** 11-15 P_tr_Vc.v:553: the branch-free predicate the loop body computes: (kd != 0) & ((kind == 0) | (kd == kind)) *)
Lemma live_bit_eq : forall kind kd, 0 <= kd < 2^31 -> 0 <= kind < 256 ->
  Z.land (Z.b2z (0 <? kd)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor kd kind <? 1))) = (if live_hit kind kd then 1 else 0).
Proof.
  intros kind kd KD KI. unfold live_hit. change 4294967295 with (Z.ones 32). rewrite Z.land_ones, (Z.mod_small kd (2^32)) by lia.
  pose proof (proj2 (Z.lxor_nonneg kd kind) ltac:(lia)) as LX.
  destruct (Z.ltb_spec 0 kd) as [A|A]; destruct (Z.ltb_spec kind 1) as [B|B]; destruct (Z.ltb_spec (Z.lxor kd kind) 1) as [C|C];
    destruct (Z.eqb_spec kd 0) as [D|D]; destruct (Z.eqb_spec kind 0) as [E|E]; destruct (Z.eqb_spec kd kind) as [G|G];
    cbn [Z.b2z Z.land Z.lor negb andb orb]; try reflexivity; try lia.
  all: try (exfalso; assert (X : Z.lxor kd kind = 0) by lia; apply Z.lxor_eq in X; lia).
  all: try (exfalso; subst; rewrite Z.lxor_nilpotent in C; lia).
  all: try reflexivity.
Qed.

(* ==================================================================== *)
(** ** the counting loop target_run+0x25d0 .. +0x25f4 over V.h[] (11-15 tr_live_loop): x10 walks the 24-byte cells from
       &V.h[|pre|] to &V.h[16] = s9 (= SPF + 1080), x18 (s2) accumulates, x8 (s0) = kind; x11 x12 x13 scratch; exits to
       target_run+0x25f8 *)
(* ==================================================================== *)
Lemma tr_live_loop : forall (post pre : list (Z * Z * Z)) (Q : machine_state -> Prop) (SPF c cl hA kind acc : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> hA = SPF + 696 + 24 * Z.of_nat (length pre) ->
  rw_cells psegs m hA (hcells post) ->
  (length pre + length post = 16)%nat -> post <> [] ->
  Forall (fun e : Z * Z * Z => let '(kd, _, _) := e in 0 <= kd < 2^31) post ->
  0 <= kind < 256 -> 0 <= acc <= Z.of_nat (length pre) ->
  (forall y11 y12 y13 : word,
     evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 kind) x9 (Z_to_bv 64 (SPF + 1080)) y11 y12 y13 x14 x15 x16 x17
                          (Z_to_bv 64 (acc + live_cnt kind post)) x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_LIVE_DONE) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 kind) x9 (Z_to_bv 64 hA) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 acc) x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_LIVE_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction post as [|e post IH]; intros pre Q SPF c cl hA kind acc m F fc x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x21 x26 x28 x29 x30 x31
    SP0 SPB EhA RW LEN NE FA KI ACC K; [exfalso; apply NE; reflexivity|].
  unf.
  change (e :: post) with ([] ++ e :: post) in RW. apply (proj1 (hcells_split3 psegs _ _ [] e post)) in RW. destruct RW as (_ & VE & RW2).
  cbn [Datatypes.length Z.of_nat] in VE, RW2.
  rewrite Z.mul_0_r, Z.add_0_r in VE, RW2. unfold hcell in VE.
  destruct e as [[kd p] n]. apply Forall_cons_iff in FA. destruct FA as [KD FA]. cbn [fst snd] in KD.
  cbn [Datatypes.length] in LEN.
  (* lw ; seqz ; snez ; xor ; seqz ; or ; and ; addi ; addw *)
  zstep. rewrite (sx32_small kd) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (live_bit_eq kind kd) by lia.
  set (b := if live_hit kind kd then 1 else 0) in *.
  assert (BR : 0 <= b <= 1) by (subst b; destruct (live_hit kind kd); lia).
  rewrite (swrap32_id (acc + b)) by lia.
  (* bne a0,s9 *)
  zstep.
  destruct post as [|e' post'].
  - (* last cell: fall through *)
    cbn [Datatypes.length Nat.add] in LEN. br_f Br. clear Br. cbn [live_cnt] in K. rewrite Z.add_0_r in K. subst b.
    replace (hA + 24) with (SPF + 1080) by lia. apply K.
  - cbn [Datatypes.length Nat.add] in LEN. br_t Br. clear Br.
    eapply (IH (pre ++ [(kd, p, n)]) Q SPF c cl (hA + 24)); try first [exact SP0| exact SPB| discriminate| exact FA| lia].
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + replace (hA + 24) with (hA + Z.of_nat 24) by lia. exact RW2.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. lia.
    + rewrite length_app. cbn [Datatypes.length Nat.add]. pose proof (live_cnt_range kind (e' :: post')) as LR. lia.
    + intros y11 y12 y13. cbn [live_cnt] in K. subst b. rewrite <- Z.add_assoc. apply K.
Qed.

(* ==================================================================== *)
(** ** V_live, target_run+0x1c7c: "if (avail < 2) short-line else { kind = dsl_u8(V); want = dsl_u8(V); if (kind > 64) range-line
       else { got = #{i | h[i].kind != 0 && (kind == 0 || (unsigned)h[i].kind == kind)}; line(kind, want, got, want == got) } }"
       (11-15 tr_V4) *)
(* ==================================================================== *)
Lemma tr_V4 : forall (Q : machine_state -> Prop) (SPF c cl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> u8_pre (SPF + P_V_OFF) v payload ->
  let kind := zbyte_at payload (mv_pc v) in let want := zbyte_at payload (mv_pc v + 1) in let got := live_cnt kind (mv_h v) in
  (* exit 1: fewer than 2 operand bytes: the short line (ra target_run+0x1d10, then j fail) *)
  (mv_frame_end v - mv_pc v < 2 ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R_SHORT) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + P_V_OFF)) (Z_to_bv 64 P_FMT_LIVE_SHORT)
                          x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  (* exit 2: kind out of range: the range FAIL line (ra = the fail tail), a2 = kind; V.pc advanced by 2 *)
  (forall (m' : word -> option byte) (y13 : word), 2 <= mv_frame_end v - mv_pc v -> 64 < kind ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (mv_pc v + 2)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_T_FAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_LIVE_RANGE) (Z_to_bv 64 kind) y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                     F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 3: the line (ra target_run+0x2744): s0 = kind, s1 = want, s2 = got, a2 = kind, a3 = want, a4 = got, a5 = pass/FAIL *)
  (forall (m' : word -> option byte), 2 <= mv_frame_end v - mv_pc v -> kind <= 64 ->
     VAT psegs m' (SPF + P_V_OFF) (set_pc v (mv_pc v + 2)) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SPF + P_V_OFF + 16, SPF + P_V_OFF + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF c cl (Z_to_bv 64 P_R4) x3 x4 x5 x6 x7 (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 (SPF + P_V_OFF))
                          (Z_to_bv 64 P_FMT_LIVE) (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 (pf_str (want =? got)))
                          x16 x17 (Z_to_bv 64 got) x21 x26 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF c cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_LIVE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PRE. cbv zeta. intros K1 K2 K3. unf.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
  unfold zu64 in R1, R2. unfold NHANDLES in HL.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  pose proof V as V0.
  vat_open V.
  (* ld pc ; ld fe ; sub avail ; bltu s11(=1),avail -> operands *)
  zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 2) as [LT|GE].
  { br_f Br. clear Br. (* auipc ; addi fmt ; j +0x1d08 ; addi a0 ; jal *) zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
  (* +0x1eac: addi a0 ; jal dsl_u8 (kind) *)
  zstep. zstep.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) v payload m); [exact V0| exact PB| exact MI| exact PRE]|].
  cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1eb4))) by (cbn; lia).
  unfold u8_val, u8_pc in *. replace (mv_pc v <? mv_frame_end v) with true in * by (symmetry; apply Z.ltb_lt; lia).
  pose proof (zbyte_at_range payload (mv_pc v)) as BR0.
  (* mv s0,a0 ; addi a0 ; jal dsl_u8 (want) *)
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u8_spec (SPF + 504) (set_pc v (mv_pc v + 1)) payload m1); [exact V1| exact PB1| exact MI1| exact PRE1]|].
  cbv beta. intros ms2 (y11' & y12' & y13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x1ec0))) by (cbn; lia).
  unfold u8_val, u8_pc in V2 |- *. cbn [mv_pc mv_frame_end set_pc] in V2 |- *.
  replace (mv_pc v + 1 <? mv_frame_end v) with true in * by (symmetry; apply Z.ltb_lt; lia).
  rewrite set_pc_set_pc in V2. replace (mv_pc v + 1 + 1) with (mv_pc v + 2) in V2 by lia.
  pose proof (zbyte_at_range payload (mv_pc v + 1)) as BR1.
  assert (MU : munch [(SPF + 504 + 16, SPF + 504 + 24)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  clear MU1 MU2 WM1 WM2.
  (* mv s1,a0 ; li a0,64 ; bgeu a0,s0 -> count *)
  zstep. zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 64) as [KLE|KGT].
  2:{ br_f Br. clear Br. (* auipc ; addi fmt ; j +0x1f30 ; addi a0 ; mv a2,s0 ; jal *) zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K2 m2 y13'); [lia| lia| exact V2| exact PB2| exact MU| exact WM| exact MI2]. }
  br_t Br. clear Br.
  (* +0x25c8: li s2,0 ; mv a0,s6 *)
  zstep. zstep.
  pose proof V2 as V3. apply (proj1 (VAT_hsplit psegs _ (SPF + 504) (set_pc v (mv_pc v + 2)) HL)) in V3. destruct V3 as (VLO & VH & VHI).
  cbn [mv_h set_pc] in VH.
  assert (E696 : SPF + 696 = SPF + 696 + 24 * Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  assert (ACC0 : 0 <= 0 <= Z.of_nat (@Datatypes.length (Z * Z * Z) [])) by (cbn [Datatypes.length Z.of_nat]; lia).
  eapply (tr_live_loop (mv_h v) [] Q SPF c cl (SPF + 696)); [exact SP0| exact SPB| exact E696| replace (SPF + 696) with (SPF + 504 + 192) by lia; exact VH
    | rewrite HL; reflexivity| intros E0; rewrite E0 in HL; cbn in HL; lia
    | eapply Forall_impl; [| exact HWF]; intros [[kd' p'] n'] H; cbn in H |- *; unfold zi31, zu64 in H; lia
    | exact BR0| exact ACC0|].
  intros z11 z12 z13. unf. rewrite Z.add_0_l.
  pose proof (live_cnt_range (zbyte_at payload (mv_pc v)) (mv_h v)) as GR. rewrite HL in GR. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in GR.
  pose proof (fun m' => K3 m') as K3'. clear K3.
  set (gt := live_cnt (zbyte_at payload (mv_pc v)) (mv_h v)) in *.
  (* +0x25f8: beq s1,s2 *)
  zstep.
  destruct (Z.eqb_spec (zbyte_at payload (mv_pc v + 1)) gt) as [E|NE].
  - br_t Br. clear Br. (* +0x270c: auipc ; addi pass ; +0x2714: auipc ; addi fmt ; j +0x2730 ; addi a0 ; mv a2 ; mv a3 ; mv a4 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (zbyte_at payload (mv_pc v + 1) =? gt) with true in K3' by (symmetry; apply Z.eqb_eq; exact E).
    unfold pf_str, P_STR_PASS in K3'.
    eapply K3'; [lia| lia| exact V2| exact PB2| exact MU| exact WM| exact MI2].
  - br_f Br. clear Br. (* auipc ; addi FAIL ; j +0x2714 ; auipc ; addi fmt ; j +0x2730 ; addi a0 ; mv a2 ; mv a3 ; mv a4 ; jal *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (zbyte_at payload (mv_pc v + 1) =? gt) with false in K3' by (symmetry; apply Z.eqb_neq; exact NE).
    unfold pf_str, P_STR_FAIL in K3'.
    eapply K3'; [lia| lia| exact V2| exact PB2| exact MU| exact WM| exact MI2].
Qed.
