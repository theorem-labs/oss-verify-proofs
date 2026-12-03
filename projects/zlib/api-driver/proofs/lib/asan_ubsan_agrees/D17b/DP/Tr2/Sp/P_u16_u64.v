(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/P_u16_u64.v = the 11-15 D17b/DP/Sp/P_u16_u64.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]







 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import H_frame_hdr2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Definition obyte (fe : Z) (payload : list byte) (pc : Z) : Z * Z :=
  if pc <? fe then (zbyte_at payload pc, pc + 1) else (0, pc).

Definition u16_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := obyte fe payload pc0 in
  let '(b, pc2) := obyte fe payload pc1 in
  (a + 256 * b, pc2).

Definition u64_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := u16_fun fe payload pc0 in
  let '(b, pc2) := u16_fun fe payload pc1 in
  let '(c, pc3) := u16_fun fe payload pc2 in
  let '(d, pc4) := u16_fun fe payload pc3 in
  (a + 65536 * b + 4294967296 * c + 281474976710656 * d, pc4).

Lemma obyte_range : forall fe payload pc, pc <= fe ->
  0 <= fst (obyte fe payload pc) < 256 /\ pc <= snd (obyte fe payload pc) <= fe.
Proof.
  intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma u16_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u16_fun fe payload pc0) < 65536 /\ pc0 <= snd (u16_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u16_fun.
  pose proof (obyte_range fe payload pc0 H0) as [R1 P1]. destruct (obyte fe payload pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (obyte_range fe payload pc1 ltac:(lia)) as [R2 P2]. destruct (obyte fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  cbn [fst snd]. lia.
Qed.

Lemma u64_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u64_fun fe payload pc0) < 2^64 /\ pc0 <= snd (u64_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u64_fun.
  pose proof (u16_bounds fe payload pc0 H0) as [R1 P1]. destruct (u16_fun fe payload pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (u16_bounds fe payload pc1 ltac:(lia)) as [R2 P2]. destruct (u16_fun fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  pose proof (u16_bounds fe payload pc2 ltac:(lia)) as [R3 P3]. destruct (u16_fun fe payload pc2) as [c pc3]; cbn [fst snd] in R3, P3.
  pose proof (u16_bounds fe payload pc3 ltac:(lia)) as [R4 P4]. destruct (u16_fun fe payload pc3) as [d pc4]; cbn [fst snd] in R4, P4.
  cbn [fst snd]. lia.
Qed.

(* [comment removed for export] *)
Definition opnd_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ 0 <= vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ 0 <= mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Lemma opnd_pre_pc : forall vA v payload pc', opnd_pre vA v payload -> mv_pc v <= pc' <= mv_frame_end v -> opnd_pre vA (set_pc v pc') payload.
Proof.
  intros vA v payload pc' (WF & VP & VB & PL & LE & FE & PP & SEP) R. pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
  unfold zu64 in R1, R2.
  split; [| cbn; repeat split; try assumption; lia]. destruct WF; split; cbn; try assumption. unfold zu64. lia.
Qed.

(* ================================================================= *)
(** ** dsl_u16 (AddrP.f_dsl_u16), leaf *)
(* ================================================================= *)
Definition P_dsl_u16_post (x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 : word) (m' : word -> option byte),
    ms' = MS (mkR ra x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (u16_fun (mv_frame_end v) payload (mv_pc v)))) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_pc v (snd (u16_fun (mv_frame_end v) payload (mv_pc v)))) /\ u8ro psegs m' (mv_prog v) payload.

Lemma P_dsl_u16_spec : forall (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> opnd_pre vA v payload ->
  evt psegs (P_dsl_u16_post x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 vA v payload m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_U16) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI (WF & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (FIN : forall (m' : word -> option byte) (y11 y12 y13 y14 : word) (val pcf : Z),
    u16_fun (mv_frame_end v) payload (mv_pc v) = (val, pcf) ->
    VAT psegs m' vA (set_pc v pcf) -> munch [(vA + 16, vA + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> u8ro psegs m' (mv_prog v) payload ->
    evt psegs (P_dsl_u16_post x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 vA v payload m)
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 val) y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc x1) fc None m' (seg_rom psegs))).
  { intros m' y11 y12 y13 y14 val pcf E V' MU' WM' MI' PB'. apply evt_done. unfold P_dsl_u16_post.
    exists y11, y12, y13, y14, m'. rewrite E. cbn [fst snd].
    split; [reflexivity|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact V'| exact PB']. }
  Ltac ofun := unfold u16_fun, obyte;
    repeat match goal with
    | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
                                     | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
    end; rewrite ?Z.add_0_r, ?Z.mul_0_r, ?Z.add_0_r;
    repeat match goal with |- context [?a + ?b + ?c] => is_Zlit b; is_Zlit c; let e := eval vm_compute in (b + c) in
                             replace (a + b + c) with (a + e) by lia end.
  vat_open V. unfold P_DSL_U16.
  (* ld x11 = pc ; ld x13 = fe ; bgeu pc, fe *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT1|GE1].
  2: { br_t K1. clear K1.
    (* short path: li x12,0 ; bgeu (taken) ; li a0,0 ; j ; or ; ret *)
    zstep. zstep. br_t K2. clear K2. zstep. zstep. zstep. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    - ofun. reflexivity.
    - vat_close. eassumption. }
  br_f K1. clear K1.
  (* ld x12 = prog ; add ; addi x11 = pc+1 ; sd pc ; lbu a *)
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b0 (wa (mv_prog v + mv_pc v)) PB NB0 ltac:(lia) eq_refl) as RD0.
  zstep. pose proof (bv_unsigned_in_range 8 b0) as RB0. unfold bv_modulus in RB0. cbn in RB0.
  (* bltu pc+1, fe *)
  zstep.
  destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT2|GE2].
  2: { br_f K2. clear K2.
    (* li a0,0 ; j ; or a0 = 0 | a ; ret *)
    zstep. zstep. zstep. rewrite Z.lor_0_l. zstep.
    eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
    - ofun. rewrite ?ZB0. reflexivity.
    - vat_close. eassumption. }
  br_t K2. clear K2.
  (* long path: ld x13 = prog ; addi x14 = pc+2 ; sd pc ; add x11 = prog + (pc+1) ; lbu b ; slli 8 ; or ; ret *)
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) b1 (wa (mv_prog v + (mv_pc v + 1))) PB NB1 ltac:(lia) eq_refl) as RD1.
  zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
  zstep. zstep. rewrite (u16_of_bytes64 (bv_unsigned b0) (bv_unsigned b1)) by lia. zstep.
  eapply FIN; [| | exact MU| exact WM| eassumption| exact PB].
  - ofun. rewrite ?ZB0, ?ZB1. reflexivity.
  - vat_close. eassumption.
Qed.

(* ================================================================= *)
(** ** dsl_vop_u64 (AddrP.f_dsl_vop_u64 = P_DSL_U64): frame 32, four dsl_u16 calls *)
(* ================================================================= *)
Lemma zext32_shl_shr : forall v, 0 <= v < 2^32 -> Z.shiftr (Z.shiftl v 32 mod 18446744073709551616) 32 = v.
Proof.
  intros v H. rewrite (shl_mod64_small v 32) by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(** re-fold the open V chunk [V] (an explicit rw_cells after [vat_open] and some steps) as [VAT segs m vA v0] at the current memory *)
Ltac vfold vA v0 V := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
  let V1 := fresh "V" in assert (V1 : VAT psegs mx vA v0) by (vat_close; exact V); clear V; rename V1 into V end.

Definition P_dsl_u64_post (x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (u64_fun (mv_frame_end v) payload (mv_pc v)))) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (sp - 32, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_pc v (snd (u64_fun (mv_frame_end v) payload (mv_pc v)))) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp.

Lemma P_dsl_u64_spec : forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> opnd_pre vA v payload ->
  stk psegs m lo sp -> lo + 32 <= sp -> sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (P_dsl_u64_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_U64) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE ST LO SEPV SEPP.
  pose proof PRE as (WF & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe.
  unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold P_DSL_U64. vat_open V.
  (* prologue: addi sp,-32 ; sd ra s0 s1 s2 ; mv s0,a0 *)
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep.
  (* jal u16 #1 *)
  zstep. vfold vA v V.
  call (P_dsl_u16_spec vA v payload); [exact V| exact PB| exact MI| exact PRE|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m2.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1].
  destruct (u16_fun (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in R1, P1, V |- *.
  (* mv s1,a0 ; mv a0,s0 ; jal u16 #2 *)
  zstep. zstep. zstep.
  call (P_dsl_u16_spec vA (set_pc v pc1) payload); [exact V| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m3. vmcbn. vmcbn_in V.
  pose proof (u16_bounds (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2].
  destruct (u16_fun (mv_frame_end v) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in R2, P2, V |- *.
  (* slli a0,16 ; or a0,s1 ; slli 32 ; srli 32 -> s2 = a + 65536 b *)
  zstep. zstep. zstep. zstep.
  rewrite (shl_mod64_small b 16) by lia. rewrite (lor_pow2 16 a b) by lia.
  rewrite (Z.mod_small (a + b * 2 ^ 16) 4294967296) by lia.
  (* mv a0,s0 ; jal u16 #3 *)
  zstep. zstep.
  call (P_dsl_u16_spec vA (set_pc v pc2) payload); [exact V| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m4. vmcbn. vmcbn_in V.
  pose proof (u16_bounds (mv_frame_end v) payload pc2 ltac:(lia)) as [R3 P3].
  destruct (u16_fun (mv_frame_end v) payload pc2) as [c pc3] eqn:H3. cbn [fst snd] in R3, P3, V |- *.
  (* mv s1,a0 ; mv a0,s0 ; jal u16 #4 *)
  zstep. zstep. zstep.
  call (P_dsl_u16_spec vA (set_pc v pc3) payload); [exact V| exact PB| exact MI| apply opnd_pre_pc; [exact PRE| cbn; lia]|].
  clear V POST. rename PC into V. rename MI0 into MI. name_mem m5. vmcbn. vmcbn_in V.
  pose proof (u16_bounds (mv_frame_end v) payload pc3 ltac:(lia)) as [R4 P4].
  destruct (u16_fun (mv_frame_end v) payload pc3) as [d pc4] eqn:H4. cbn [fst snd] in R4, P4, V |- *.
  (* slli s1,32 ; slli a0,48 ; or a0,s1 ; or a0,s2 *)
  zstep. zstep. zstep. zstep.
  rewrite (shl_mod64_small d 48), (shl_mod64_small c 32) by lia.
  rewrite (lor_pow2 48 (c * 2 ^ 32) d) by lia.
  replace (c * 2 ^ 32 + d * 2 ^ 48) with ((c + d * 65536) * 2 ^ 32) by lia.
  rewrite (lor_pow2 32 (a + b * 65536) (c + d * 65536)) by lia.
  (* epilogue: ld ra s0 s1 s2 ; addi sp,32 ; ret *)
  zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evt_done. unfold P_dsl_u64_post. do 6 eexists.
  split. { unfold u64_fun. rewrite H1, H2, H3, H4. cbn [fst snd].
           match goal with |- context [Z_to_bv 64 (a + b * 65536 + ?e)] =>
             replace (a + b * 65536 + e) with (a + 65536 * b + 4294967296 * c + 281474976710656 * d) by lia end. reflexivity. }
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
  unfold u64_fun. rewrite H1, H2, H3, H4. cbn [fst snd]. exact V.
Qed.
