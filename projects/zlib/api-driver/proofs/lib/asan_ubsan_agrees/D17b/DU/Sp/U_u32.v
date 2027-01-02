(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]




 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_U32 : Z := AddrU.f_dsl_u32.

(** one operand byte at pc within the frame [.., fe): (byte, pc') — [u8_val]/[u8_pc] in index form *)
Definition obyte (fe : Z) (payload : list byte) (pc : Z) : Z * Z :=
  if pc <? fe then (zbyte_at payload pc, pc + 1) else (0, pc).

Definition u32_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := obyte fe payload pc0 in
  let '(b, pc2) := obyte fe payload pc1 in
  let '(c, pc3) := obyte fe payload pc2 in
  let '(d, pc4) := obyte fe payload pc3 in
  (a + 256 * b + 65536 * c + 16777216 * d, pc4).
Definition u32_val (v : vmc) (payload : list byte) : Z := fst (u32_fun (mv_frame_end v) payload (mv_pc v)).
Definition u32_pc (v : vmc) (payload : list byte) : Z := snd (u32_fun (mv_frame_end v) payload (mv_pc v)).

Lemma obyte_range : forall fe payload pc, pc <= fe ->
  0 <= fst (obyte fe payload pc) < 256 /\ pc <= snd (obyte fe payload pc) <= fe.
Proof.
  intros fe payload pc H. unfold obyte. destruct (Z.ltb_spec pc fe); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

Lemma u32_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u32_fun fe payload pc0) < 2^32 /\ pc0 <= snd (u32_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u32_fun.
  pose proof (obyte_range fe payload pc0 H0) as [R1 P1]. destruct (obyte fe payload pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (obyte_range fe payload pc1 ltac:(lia)) as [R2 P2]. destruct (obyte fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  pose proof (obyte_range fe payload pc2 ltac:(lia)) as [R3 P3]. destruct (obyte fe payload pc2) as [c pc3]; cbn [fst snd] in R3, P3.
  pose proof (obyte_range fe payload pc3 ltac:(lia)) as [R4 P4]. destruct (obyte fe payload pc3) as [d pc4]; cbn [fst snd] in R4, P4.
  cbn [fst snd]. lia.
Qed.

Lemma u8_val_obyte : forall v payload, u8_val v payload = fst (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold u8_val, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma u8_pc_obyte : forall v payload, u8_pc v = snd (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold u8_pc, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

Lemma u32_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u32_pc v payload)).
Proof.
  intros v payload WF LE. pose proof (wf_frame_end v WF) as R. unfold zu64 in R.
  pose proof (u32_bounds (mv_frame_end v) payload (mv_pc v) LE) as [_ B]. unfold u32_pc.
  set (q := snd (u32_fun (mv_frame_end v) payload (mv_pc v))) in *.
  destruct WF; split; vmcbn; try assumption; unfold zu64 in *; lia.
Qed.

Definition dsl_u32_post (x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u32_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (sp - 32, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_pc v (u32_pc v payload)) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp.

Lemma dsl_u32_spec : forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  stk psegs m lo sp -> lo + 32 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (dsl_u32_post x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_U32) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold U_DSL_U32.
  (* prologue *)
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  (* mv s0,a0 ; jal u8 #1 *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
  call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
  clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
  rename PC into V. clear POST. rename MI0 into MI.
  (* mv s1,a0 ; mv a0,s0 ; jal u8 #2 *)
  zstep. zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v1 := vv) in V end.
  call (dsl_u8_spec vA v1 payload); [exact V| exact PB| exact MI| |].
  { subst v1. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
  rename PC into V. clear POST. rename MI0 into MI.
  (* slli a0,8 ; or s2,a0,s1 ; mv a0,s0 ; jal u8 #3 *)
  zstep. zstep. rewrite (shl_mod64_small b 8) by lia. rewrite (lor_pow2 8 a b) by lia.
  zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v2 := vv) in V end.
  call (dsl_u8_spec vA v2 payload); [exact V| exact PB| exact MI| |].
  { subst v2. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v2. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload pc2) as [c pc3] eqn:H3. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload pc2 ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.
  rename PC into V. clear POST. rename MI0 into MI.
  (* mv s1,a0 ; mv a0,s0 ; jal u8 #4 *)
  zstep. zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v3 := vv) in V end.
  call (dsl_u8_spec vA v3 payload); [exact V| exact PB| exact MI| |].
  { subst v3. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [destruct A1; split; cbn; try assumption; unfold zu64; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v3. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC.
  destruct (obyte (mv_frame_end v) payload pc3) as [d pc4] eqn:H4. cbn [fst snd] in PC |- *.
  pose proof (obyte_range (mv_frame_end v) payload pc3 ltac:(lia)) as [R4 P4]. rewrite H4 in R4, P4. cbn [fst snd] in R4, P4.
  rename PC into V. clear POST. rename MI0 into MI.
  (* slli a0,24 ; slli s1,16 ; or a0,s1 ; or a0,s2 ; slli 32 ; srli 32 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (shl_mod64_small d 24), (shl_mod64_small c 16) by lia.
  rewrite (lor_pow2 24 (c * 2^16) d) by lia.
  replace (c * 2^16 + d * 2^24) with ((c + d * 2^8) * 2^16) by lia.
  rewrite (lor_pow2 16 (a + b * 256) (c + d * 2^8)) by lia.
  rewrite (Z.mod_small (a + b * 256 + (c + d * 2^8) * 2^16) 4294967296) by lia.
  (* epilogue ; ret *)
  vat_open V. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
  apply evt_done. unfold dsl_u32_post. do 5 eexists.
  split. { unfold u32_val, u32_fun. rewrite H1, H2, H3, H4. cbn [fst].
           replace (a + 256 * b + 65536 * c + 16777216 * d) with (a + b * 256 + (c + d * 2^8) * 2^16) by lia. reflexivity. }
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
  unfold u32_pc, u32_fun. rewrite H1, H2, H3, H4. cbn [snd]. vat_close. exact V.
Qed.
