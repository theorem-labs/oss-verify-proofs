(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/plain_halts_any_exit/WalkTac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 720 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From Ltac2 Require Ltac2.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.S1 Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_WalkTac () := KReplay.lz_vm "##EuI47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!se$!t,;prod!sF/7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u?<6option!ua>3na!v$05Lists7ListDef6Forall00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3GzW2S17WalkTac9layer_outC!tT::!tT%_ind!u>25Logic2eq00C8!tpm8PropExec3rdn!uq~=wbytes_!ux$sC!yg@7Z_to_bvK!ux;1!v:83and00C56Stdlib6ZArith6BinInt1Z2le!zc>Z01!s`>t!sB<3pow!s}@2!sa=add!sC<6of_na!y>-!{33fs!sC=6length!sc=s!yu;or!yuq7CatExec6!xm%C!tC78eq_ind_r!tGw>rdn_!z:&!}-$!z7?;bv_unsigne!w`44Znat5Nat2Z9is_nonneg!x,<>pow_po!sN'!w384True!zo>:pow!sf&K!x8;!#8l$1I4!sj&9micromega:ZM!s1';!t#%!vp$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eK!#6<4!vP-uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI22!t?D3Op203!#<[F1K!vcA!sF=!#<{&2!wl<8B!un&C!zy@CZ!sT$Checker_sou!xI?bool!#?q-!sF81!t@A=!t@0C!{9<4find!#4`oStepTac6u_Z2bv!xYE1!xYI5!spE7!#3fA2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Lemma reg_neq_of_eqb : forall a b : reg, bv_eqb a b = false -> a <> b.
Proof. intros a b H E. subst b. rewrite bv_eqb_refl in H. discriminate H. Qed.

Ltac getr_proof X r :=
  lazymatch X with
  | regupd ?Y ?rd ?v =>
      match tt with
      | _ => let chk := match tt with _ => constr_eq rd r end in
             uconstr:(getr_same Y r v (reg_neq_of_eqb r (0%bv) (@eq_refl bool false)))
      | _ => let p := getr_proof Y r in
             uconstr:(eq_trans (getr_other Y rd v r (reg_neq_of_eqb r rd (@eq_refl bool false))) p)
      end
  | _ => uconstr:(@eq_refl word (getr X r))
  end.


Fixpoint regupds (R : bvmap 5 word) (l : list (reg * word)) : bvmap 5 word :=
  match l with
  | nil => R
  | cons p l' => regupd (regupds R l') (fst p) (snd p)
  end.
Fixpoint reg_lookup (r : reg) (l : list (reg * word)) : option word :=
  match l with
  | nil => None
  | cons p l' => if bv_eqb r (fst p) then Some (snd p) else reg_lookup r l'
  end.
Lemma reg_eq_of_eqb : forall a b : reg, bv_eqb a b = true -> a = b.
Proof. intros a b H. unfold bv_eqb in H. apply Z.eqb_eq in H. apply bv_eq. exact H. Qed.
Lemma getr_regupds_hit : forall R l r v, bv_eqb r 0 = false -> reg_lookup r l = Some v -> getr (regupds R l) r = v.
Proof.
  intros R l r v H0. induction l as [|p l' IH]; cbn [reg_lookup regupds]; intro H; [discriminate H|].
  destruct (bv_eqb r (fst p)) eqn:E.
  - injection H as <-. apply reg_eq_of_eqb in E. rewrite <- E. apply getr_same. apply reg_neq_of_eqb. exact H0.
  - rewrite getr_other by (apply reg_neq_of_eqb; exact E). apply IH. exact H.
Qed.
Lemma getr_regupds_miss : forall R l r, reg_lookup r l = None -> getr (regupds R l) r = getr R r.
Proof.
  intros R l r. induction l as [|p l' IH]; cbn [reg_lookup regupds]; intro H; [reflexivity|].
  destruct (bv_eqb r (fst p)) eqn:E; [discriminate H|].
  rewrite getr_other by (apply reg_neq_of_eqb; exact E). apply IH. exact H.
Qed.

Lemma getr_chain_hit : forall X R l r v, X = regupds R l -> bv_eqb r 0 = false -> reg_lookup r l = Some v -> getr X r = v.
Proof. intros X R l r v -> H0 H. exact (getr_regupds_hit R l r v H0 H). Qed.
Lemma getr_chain_miss : forall X R l r, X = regupds R l -> reg_lookup r l = None -> getr X r = getr R r.
Proof. intros X R l r -> H. exact (getr_regupds_miss R l r H). Qed.

Module WalkTacG.
Import Ltac2.Ltac2.

Ltac2 rec chain (x : constr) : constr * constr :=
  lazy_match! x with
  | regupd ?y ?rd ?v => let (b, l) := chain y in (b, '(@cons (reg * word) (@pair reg word $rd $v) $l))
  | _ => (x, '(@nil (reg * word)))
  end.
Ltac2 rec find (x : constr) (r : constr) : constr option :=
  lazy_match! x with
  | regupd ?y ?rd ?v => if Constr.equal rd r then Some v else find y r
  | _ => None
  end.
Ltac2 proof (x : constr) (r : constr) : constr :=
  let (b, l) := chain x in
  match find x r with
  | Some v => '(getr_chain_hit $x $b $l $r $v (@eq_refl (bvmap 5 word) $x) (@eq_refl bool false) (@eq_refl (option word) (@Some word $v)))
  | None => '(getr_chain_miss $x $b $l $r (@eq_refl (bvmap 5 word) $x) (@eq_refl (option word) (@None word)))
  end.
Ltac2 rw (x : Ltac1.t) (r : Ltac1.t) : unit :=
  match Ltac1.to_constr x with
  | Some x => match Ltac1.to_constr r with
              | Some r => let p := proof x r in ltac1:(p |- rewrite p) (Ltac1.of_constr p)
              | None => Control.zero (Tactic_failure None)
              end
  | None => Control.zero (Tactic_failure None)
  end.
End WalkTacG.

Module WalkTacG2.
Import Ltac2.Ltac2.
Ltac2 proof (x : constr) (r : constr) : constr :=
  let (b, l) := WalkTacG.chain x in
  match WalkTacG.find x r with
  | Some v => '(getr_regupds_hit $b $l $r $v (@eq_refl bool false) (@eq_refl (option word) (@Some word $v)) : getr $x $r = $v)
  | None => '(getr_regupds_miss $b $l $r (@eq_refl (option word) (@None word)) : getr $x $r = getr $b $r)
  end.
Ltac2 rw (x : Ltac1.t) (r : Ltac1.t) : unit :=
  match Ltac1.to_constr x with
  | Some x => match Ltac1.to_constr r with
              | Some r => let p := proof x r in ltac1:(p |- rewrite p) (Ltac1.of_constr p)
              | None => Control.zero (Tactic_failure None)
              end
  | None => Control.zero (Tactic_failure None)
  end.
End WalkTacG2.
Ltac gres_rw X r :=
  first [ let f := ltac2:(x r |- WalkTacG2.rw x r) in f X r
        | let f := ltac2:(x r |- WalkTacG.rw x r) in f X r ].

Ltac gres :=
  repeat match goal with
         | |- context [getr ?X ?r] =>
             lazymatch X with regupd _ _ _ => idtac end;
             first [ gres_rw X r
                   | let p := getr_proof X r in
                     let p' := constr:(p) in rewrite p' ]
         end;
  match goal with |- context [getr _ 0] => rewrite ?getr_zero | _ => idtac end.


Lemma v_add_0_r : forall x : word, v_add x (Z_to_bv 64 0) = x.
Proof.
  intro x. unfold v_add. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
  rewrite Z.add_0_r. apply bv_eq. rewrite Z_to_bv_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Lemma v_add_0_l : forall x : word, v_add (Z_to_bv 64 0) x = x.
Proof.
  intro x. unfold v_add. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z.
  rewrite Z.add_0_l. apply bv_eq. rewrite Z_to_bv_unsigned.
  apply bv_wrap_small, bv_unsigned_in_range.
Qed.


Ltac is_pos_lit p :=
  lazymatch p with
  | xH => idtac
  | xO ?q => is_pos_lit q
  | xI ?q => is_pos_lit q
  end.
Ltac is_Z_lit z :=
  lazymatch z with
  | Z0 => idtac
  | Zpos ?p => is_pos_lit p
  | Zneg ?p => is_pos_lit p
  end.


Ltac val_lit v :=
  lazymatch v with
  | Z_to_bv 64 ?z => tryif is_Z_lit z then fail else wlit_closed v
  | @BV _ _ _ => fail
  | _ => wlit_closed v
  end.


Ltac vals_lit :=
  repeat match goal with
         | |- context [regupd _ _ ?v] => val_lit v
         end.


Ltac vnorm :=
  gres; imm_norm;
  match goal with |- context [v_addi _ Z0] => rewrite ?v_addi_0 | _ => idtac end;
  match goal with |- context [v_add _ (Z_to_bv 64 0)] => rewrite ?v_add_0_r | _ => idtac end;
  match goal with |- context [v_add (Z_to_bv 64 0) _] => rewrite ?v_add_0_l | _ => idtac end;
  vals_lit.



Section WalkTacPc.
Context {fx : FPState}.
Lemma step_addi_at_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_ADD rd rs imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_addi (getr regs rs) (bv_signed imm) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_addi_at; eassumption. Qed.

Lemma step_andi_at_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_AND rd rs imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_andi (getr regs rs) (bv_signed imm) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_andi_at; eassumption. Qed.

Lemma step_ori_at_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_OR rd rs imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_ori (getr regs rs) (bv_signed imm) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_ori_at; eassumption. Qed.

Lemma step_xori_at_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_XOR rd rs imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_xori (getr regs rs) (bv_signed imm) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_xori_at; eassumption. Qed.

Lemma step_sltiu_at_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm ALU_SLTU rd rs imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_sltiu (getr regs rs) (bv_signed imm) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_sltiu_at; eassumption. Qed.

Lemma step_slli_at_pc : forall segs regs pc mem rom w rd rs (sh : bv 6) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm ALU_SLL rd rs sh, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_slli (getr regs rs) (bv_unsigned sh) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_slli_at; eassumption. Qed.

Lemma step_srli_at_pc : forall segs regs pc mem rom w rd rs (sh : bv 6) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm ALU_SRL rd rs sh, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_srli (getr regs rs) (bv_unsigned sh) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_srli_at; eassumption. Qed.

Lemma step_srai_at_pc : forall segs regs pc mem rom w rd rs (sh : bv 6) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm ALU_SRA rd rs sh, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_srai (getr regs rs) (bv_unsigned sh) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_srai_at; eassumption. Qed.

Lemma step_add_at_pc : forall segs regs pc mem rom w rd rs1 rs2 v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_ADD rd rs1 rs2, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_add (getr regs rs1) (getr regs rs2) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_add_at; eassumption. Qed.

Lemma step_sub_at_pc : forall segs regs pc mem rom w rd rs1 rs2 v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_SUB rd rs1 rs2, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_sub (getr regs rs1) (getr regs rs2) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_sub_at; eassumption. Qed.

Lemma step_addiw_at_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm32 rd rs imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_addiw (getr regs rs) (bv_signed imm) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_addiw_at; eassumption. Qed.

Lemma step_mul_at_pc : forall segs regs pc mem rom w rd rs1 rs2 v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul M_MUL rd rs1 rs2, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_mul (getr regs rs1) (getr regs rs2) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_mul_at; eassumption. Qed.

Lemma step_lui_at_pc : forall segs regs pc mem rom w rd (imm : bv 20) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Lui rd imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_lui (Z.shiftl (bv_signed imm) 12) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_lui_at; eassumption. Qed.

Lemma step_auipc_at_pc : forall segs regs pc mem rom w rd (imm : bv 20) v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Auipc rd imm, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_auipc pc (Z.shiftl (bv_signed imm) 12) = v ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof. intros; subst pc'; eapply step_auipc_at; eassumption. Qed.

Lemma step_sd_at_pc : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12) (a v : word) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ8 rs1 rs2 imm, 4%Z) ->
  v_addi (getr regs rs1) (bv_signed imm) = a ->
  getr regs rs2 = v ->
  RiscvSemantics.store_ok segs mem a 8%nat = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' (wbytes mem a (word_to_le_bytes 8 v)) rom).
Proof. intros; subst pc'; eapply step_sd_at; eassumption. Qed.

Lemma step_sw_at_pc : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12) (a v : word) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) ->
  v_addi (getr regs rs1) (bv_signed imm) = a ->
  getr regs rs2 = v ->
  RiscvSemantics.store_ok segs mem a 4%nat = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' (wbytes mem a (word_to_le_bytes 4 v)) rom).
Proof. intros; subst pc'; eapply step_sw_at; eassumption. Qed.

Lemma step_sh_at_pc : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12) (a v : word) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ2 rs1 rs2 imm, 4%Z) ->
  v_addi (getr regs rs1) (bv_signed imm) = a ->
  getr regs rs2 = v ->
  RiscvSemantics.store_ok segs mem a 2%nat = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' (wbytes mem a (word_to_le_bytes 2 v)) rom).
Proof. intros; subst pc'; eapply step_sh_at; eassumption. Qed.

Lemma step_sb_at_pc : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12) (a v : word) (b : byte) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
  v_addi (getr regs rs1) (bv_signed imm) = a ->
  getr regs rs2 = v ->
  Z_to_bv 8 (bv_unsigned v) = b ->
  RiscvSemantics.store_ok segs mem a 1%nat = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' (wbytes mem a [b]) rom).
Proof. intros; subst pc'; eapply MmapSim.step_sb_at; eassumption. Qed.

Lemma step_ld_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 8%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_ld by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_lw_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 4%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd (v_lw v)) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_lw by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_lwu_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 4%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_lwu by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_lh_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 2%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd (v_lh v)) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_lh by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_lhu_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) bs v pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 2%nat = Some bs ->
  bytes_le_to_Z bs = bv_unsigned v ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_lhu by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_lbu_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) b pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 1%nat = Some [b] ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd (Z_to_bv 64 (bv_unsigned b))) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_lbu by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_lb_pc : forall segs regs pc mem rom w rd rs (imm : bv 12) b pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 true rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) 1%nat = Some [b] ->
  bv_eqb rd 0 = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd (v_lb b)) pc' mem rom).
Proof.
  intros; subst pc'; erewrite PropExec.step_lb by eassumption;
  match goal with H : bv_eqb _ _ = false |- _ => rewrite H end; reflexivity.
Qed.

Lemma step_beq_tk_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_EQ rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = true ->
  btgt pc (bv_signed imm) = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_beq_tk; eassumption. Qed.

Lemma step_beq_ft_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_EQ rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_beq_ft; eassumption. Qed.

Lemma step_bne_tk_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_NE rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = false ->
  btgt pc (bv_signed imm) = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bne_tk; eassumption. Qed.

Lemma step_bne_ft_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_NE rs1 rs2 imm, 4%Z) ->
  c_eq (getr regs rs1) (getr regs rs2) = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bne_ft; eassumption. Qed.

Lemma step_blt_tk_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LT rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = true ->
  btgt pc (bv_signed imm) = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_blt_tk; eassumption. Qed.

Lemma step_blt_ft_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LT rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_blt_ft; eassumption. Qed.

Lemma step_bge_tk_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GE rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = false ->
  btgt pc (bv_signed imm) = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bge_tk; eassumption. Qed.

Lemma step_bge_ft_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GE rs1 rs2 imm, 4%Z) ->
  c_lts (getr regs rs1) (getr regs rs2) = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bge_ft; eassumption. Qed.

Lemma step_bltu_tk_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LTU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = true ->
  btgt pc (bv_signed imm) = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bltu_tk; eassumption. Qed.

Lemma step_bltu_ft_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_LTU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = false ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bltu_ft; eassumption. Qed.

Lemma step_bgeu_tk_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GEU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = false ->
  btgt pc (bv_signed imm) = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bgeu_tk; eassumption. Qed.

Lemma step_bgeu_ft_pc : forall segs regs pc mem rom w rs1 rs2 (imm : bv 13) pc',
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch BC_GEU rs1 rs2 imm, 4%Z) ->
  c_ltu (getr regs rs1) (getr regs rs2) = true ->
  v_addi pc 4 = pc' ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs pc' mem rom).
Proof. intros; subst pc'; eapply PropExec.step_bgeu_ft; eassumption. Qed.

End WalkTacPc.


Ltac pc_lit_side :=
  lazymatch goal with
  | |- ?p = ?e => let l := word_lit p in unify e l; apply bv_eq; vm_compute; reflexivity
  end.


Ltac stepn_val :=
  gres; imm_norm;
  match goal with |- context [v_addi _ Z0] => rewrite ?v_addi_0 | _ => idtac end;
  match goal with |- context [v_add _ (Z_to_bv 64 0)] => rewrite ?v_add_0_r | _ => idtac end;
  match goal with |- context [v_add (Z_to_bv 64 0) _] => rewrite ?v_add_0_l | _ => idtac end;
  lazymatch goal with |- ?l = _ => try val_lit l end;
  reflexivity.
Ltac stepn_at_old F D :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (OpImm ALU_ADD _ _ _, _) => eapply step_addi_at
    | decode_any _ = Some (OpImm ALU_AND _ _ _, _) => eapply step_andi_at
    | decode_any _ = Some (OpImm ALU_OR _ _ _, _) => eapply step_ori_at
    | decode_any _ = Some (OpImm ALU_XOR _ _ _, _) => eapply step_xori_at
    | decode_any _ = Some (OpImm ALU_SLTU _ _ _, _) => eapply step_sltiu_at
    | decode_any _ = Some (ShiftImm ALU_SLL _ _ _, _) => eapply step_slli_at
    | decode_any _ = Some (ShiftImm ALU_SRL _ _ _, _) => eapply step_srli_at
    | decode_any _ = Some (ShiftImm ALU_SRA _ _ _, _) => eapply step_srai_at
    | decode_any _ = Some (Op ALU_ADD _ _ _, _) => eapply step_add_at
    | decode_any _ = Some (Op ALU_SUB _ _ _, _) => eapply step_sub_at
    | decode_any _ = Some (OpImm32 _ _ _, _) => eapply step_addiw_at
    | decode_any _ = Some (Mul M_MUL _ _ _, _) => eapply step_mul_at
    | decode_any _ = Some (Lui _ _, _) => eapply step_lui_at
    | decode_any _ = Some (Auipc _ _, _) => eapply step_auipc_at
    end;
    [ exact F | reflexivity | exact D | reflexivity | stepn_val ]
  | step_simpl ].
Ltac stepn_at_pc F D :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (OpImm ALU_ADD _ _ _, _) => eapply step_addi_at_pc
    | decode_any _ = Some (OpImm ALU_AND _ _ _, _) => eapply step_andi_at_pc
    | decode_any _ = Some (OpImm ALU_OR _ _ _, _) => eapply step_ori_at_pc
    | decode_any _ = Some (OpImm ALU_XOR _ _ _, _) => eapply step_xori_at_pc
    | decode_any _ = Some (OpImm ALU_SLTU _ _ _, _) => eapply step_sltiu_at_pc
    | decode_any _ = Some (ShiftImm ALU_SLL _ _ _, _) => eapply step_slli_at_pc
    | decode_any _ = Some (ShiftImm ALU_SRL _ _ _, _) => eapply step_srli_at_pc
    | decode_any _ = Some (ShiftImm ALU_SRA _ _ _, _) => eapply step_srai_at_pc
    | decode_any _ = Some (Op ALU_ADD _ _ _, _) => eapply step_add_at_pc
    | decode_any _ = Some (Op ALU_SUB _ _ _, _) => eapply step_sub_at_pc
    | decode_any _ = Some (OpImm32 _ _ _, _) => eapply step_addiw_at_pc
    | decode_any _ = Some (Mul M_MUL _ _ _, _) => eapply step_mul_at_pc
    | decode_any _ = Some (Lui _ _, _) => eapply step_lui_at_pc
    | decode_any _ = Some (Auipc _ _, _) => eapply step_auipc_at_pc
    end;
    [ exact F | reflexivity | exact D | reflexivity | stepn_val | pc_lit_side ]
  | step_simpl ].
Ltac stepn_at F D := first [ stepn_at_pc F D | stepn_at_old F D ].
Ltac stepn F D :=
  lazymatch type of D with
  | decode_any _ = Some (Jal _ _, _) => stepj F D; vnorm
  | _ => first [ stepn_at F D | stepi F D ]; vnorm
  end.


Ltac vres := gres; imm_norm; rewrite ?v_addi_0; first [ reflexivity | bveq | idtac ].
Ltac stepv F D v := stepiv F D v vres.



Ltac stepb_tk_old F D tac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Branch BC_EQ _ _ _, _)  => eapply step_beq_tk
    | decode_any _ = Some (Branch BC_NE _ _ _, _)  => eapply step_bne_tk
    | decode_any _ = Some (Branch BC_LT _ _ _, _)  => eapply step_blt_tk
    | decode_any _ = Some (Branch BC_GE _ _ _, _)  => eapply step_bge_tk
    | decode_any _ = Some (Branch BC_LTU _ _ _, _) => eapply step_bltu_tk
    | decode_any _ = Some (Branch BC_GEU _ _ _, _) => eapply step_bgeu_tk
    end;
    [ exact F | reflexivity | exact D | gres; imm_norm; tac ]
  | step_simpl; vnorm ].
Ltac stepb_tk_pc F D tac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Branch BC_EQ _ _ _, _)  => eapply step_beq_tk_pc
    | decode_any _ = Some (Branch BC_NE _ _ _, _)  => eapply step_bne_tk_pc
    | decode_any _ = Some (Branch BC_LT _ _ _, _)  => eapply step_blt_tk_pc
    | decode_any _ = Some (Branch BC_GE _ _ _, _)  => eapply step_bge_tk_pc
    | decode_any _ = Some (Branch BC_LTU _ _ _, _) => eapply step_bltu_tk_pc
    | decode_any _ = Some (Branch BC_GEU _ _ _, _) => eapply step_bgeu_tk_pc
    end;
    [ exact F | reflexivity | exact D | gres; imm_norm; tac | pc_lit_side ]
  | step_simpl; vnorm ].
Ltac stepb_tk F D tac := first [ stepb_tk_pc F D tac | stepb_tk_old F D tac ].


Ltac stepb_ft_old F D tac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Branch BC_EQ _ _ _, _)  => eapply step_beq_ft
    | decode_any _ = Some (Branch BC_NE _ _ _, _)  => eapply step_bne_ft
    | decode_any _ = Some (Branch BC_LT _ _ _, _)  => eapply step_blt_ft
    | decode_any _ = Some (Branch BC_GE _ _ _, _)  => eapply step_bge_ft
    | decode_any _ = Some (Branch BC_LTU _ _ _, _) => eapply step_bltu_ft
    | decode_any _ = Some (Branch BC_GEU _ _ _, _) => eapply step_bgeu_ft
    end;
    [ exact F | reflexivity | exact D | gres; imm_norm; tac ]
  | step_simpl; vnorm ].
Ltac stepb_ft_pc F D tac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Branch BC_EQ _ _ _, _)  => eapply step_beq_ft_pc
    | decode_any _ = Some (Branch BC_NE _ _ _, _)  => eapply step_bne_ft_pc
    | decode_any _ = Some (Branch BC_LT _ _ _, _)  => eapply step_blt_ft_pc
    | decode_any _ = Some (Branch BC_GE _ _ _, _)  => eapply step_bge_ft_pc
    | decode_any _ = Some (Branch BC_LTU _ _ _, _) => eapply step_bltu_ft_pc
    | decode_any _ = Some (Branch BC_GEU _ _ _, _) => eapply step_bgeu_ft_pc
    end;
    [ exact F | reflexivity | exact D | gres; imm_norm; tac | pc_lit_side ]
  | step_simpl; vnorm ].
Ltac stepb_ft F D tac := first [ stepb_ft_pc F D tac | stepb_ft_old F D tac ].


Ltac cond_compute :=
  idtac;
  lazymatch goal with
  | |- ?g => check_closed_term g; vm_compute; reflexivity
  end.


Ltac stepb F D :=
  first [ stepb_tk F D ltac:(cond_compute) | stepb_ft F D ltac:(cond_compute) ].


Ltac stepret F D k tac :=
  stepjr F D k ltac:(gres; tac);
  imm_norm;
  try lazymatch goal with
      | Hk : ret_ok k |- _ => rewrite (Hk : v_jalr k 0 = k)
      | Hk : v_jalr k 0 = k |- _ => rewrite Hk
      end;
  try (wlit (v_jalr k 0)).



Ltac stepsd_old F D aa vv oktac :=
  chain_step;
  [ reflexivity
  | eapply step_sd_at with (a := aa) (v := vv);
    [ exact F | reflexivity | exact D
    | gres; imm_norm; rewrite ?v_addi_0; sp_norm; first [ reflexivity | assumption | f_equal; lia | bveq ]
    | gres; first [ reflexivity | assumption | symmetry; assumption ]
    | oktac ]
  | step_simpl ].
Ltac stepsd_pc F D aa vv oktac :=
  chain_step;
  [ reflexivity
  | eapply step_sd_at_pc with (a := aa) (v := vv);
    [ exact F | reflexivity | exact D
    | gres; imm_norm; rewrite ?v_addi_0; sp_norm; first [ reflexivity | assumption | f_equal; lia | bveq ]
    | gres; first [ reflexivity | assumption | symmetry; assumption ]
    | oktac | pc_lit_side ]
  | step_simpl ].
Ltac stepsd F D aa vv oktac := first [ stepsd_pc F D aa vv oktac | stepsd_old F D aa vv oktac ].



Ltac stepld_old F D vv rtac :=
  chain_step;
  [ reflexivity
  | eapply step_ld with (v := vv);
    [ exact F | reflexivity | exact D
    | gres; imm_norm; rewrite ?v_addi_0; sp_norm; rtac
    | first [ apply bytes_le_to_Z_8 | reflexivity ] ]
  | step_simpl; vnorm ].
Ltac stepld_pc F D vv rtac :=
  chain_step;
  [ reflexivity
  | eapply step_ld_pc with (v := vv);
    [ exact F | reflexivity | exact D
    | gres; imm_norm; rewrite ?v_addi_0; sp_norm; rtac
    | first [ apply bytes_le_to_Z_8 | reflexivity ] | reflexivity | pc_lit_side ]
  | step_simpl; vnorm ].
Ltac stepld F D vv rtac := first [ stepld_pc F D vv rtac | stepld_old F D vv rtac ].




Fixpoint wbytes_layers (m : word -> option byte) (ls : list (Z * list byte)) : word -> option byte :=
  match ls with
  | nil => m
  | cons p ls' => wbytes (wbytes_layers m ls') (Z_to_bv 64 (fst p)) (snd p)
  end.

Definition layer_out (za : Z) (n : nat) (p : Z * list byte) : Prop :=
  (0 <= za < 2^64 /\ za + Z.of_nat n <= 2^64 /\ 0 <= fst p < 2^64 /\
   fst p + Z.of_nat (length (snd p)) <= 2^64 /\
   (za + Z.of_nat n <= fst p \/ fst p + Z.of_nat (length (snd p)) <= za))%Z.
Lemma rdn_wbytes_skip : forall segs ls m (za : Z) n,
  Forall (layer_out za n) ls ->
  rdn segs (wbytes_layers m ls) (Z_to_bv 64 za) n = rdn segs m (Z_to_bv 64 za) n.
Proof.
  ltac2:(KReplay.run1z (kr_t_WalkTac ()) [] "##ncp%1p%2p'2g0000S10g000PO1Q!s0$1Og001oS1!s6&2MS12g0030S13g003NS14Q!s%$g0043S15O1O1S16O1S17!s2%8O1S19O2S1:O1S1;Q12Q13Q!s_'Q!sN%O1S1<O1S1=O1g004XS1>Q18O1pB1000Q11g005:g005YS1?Q1:g006:S1@f1f0O2f3O3g007_Q1:Q1@f2f1O2Q1;g008BS1AQ1>Q19O1S1Bg008\S1Cf6g00:5S1Df4f0O2g00;^S1EQ1=f3O2S1Ff2O4Q1Cf6f4Q!s4%O3i202lspB0120g00<DS1GQ1BQ1Cf5f3Q!se%2O2f1O4O2!t\$;Q1@f4f3f1O3Q!u2$Q1@f5f4!sL$3Q1A!sg&9Q1Df7f2O2!sn&6O2S1Hf5!tU%9f7Q!s4%!ub$<^S1IQ1Ig00=9S1Jg00=US1Kf7!uB$>3S1Lf7g00>Og00>lS1M!w6$!wj&NQ1MQ!w:%OO2S1PO!tF$IQ!sp$?JS1Q!sd$?gS1Rf6O1O2S1SQ1P!sL&IQ1JQ1Kg00@GS1TQ11Q19f4O3S1UO2Q1LQ1UQ!s|/Q1Q!s9$Rg00@dS1VQ18g00ADS1W!sd,O2!t8%X!sb$g00AaS1Y!se$SQ!t$%JQ1Xf7O2!s$'!v_,;g00B;S1ZQ1Df9f4!vg'Q!tn+5O3O2Q!t?+5O3O!w{'8O2S1[f7!w3%;f9Q!s4%O3f!u8+Kf9!uR$f9!uQ3f:Q1Rf9!u3%\!vE4!tP,7O3S1]!v@&]!v@5]Q1RQ!v;$!tu,7!v6,^!t%&!v1%\Q!sq%JQ1^f:!v1/!te';Q1Rf:!sb%_!te>8O3S1`!te&`!te5`!te68!te,a!te0_Q!sq%JQ1af;!wn5?Q!wi%!w;$!wi39!wi19!wi-<O2S1bf;!wi%?f=Q!s4%O3f0!uf&=Q1Rf<O!~\$!uc<;O3S1c!uc&c!uc5c!uc6;!uc,d!uc0Qf>Q1Rf=!tB%c!un&df>!wS0!tR4<O3S1e!tR&e!tR5e!tR6<!tR,f!tR2?Q1Rf>!tR%e!tR&ff?!w@3C!w@&Af<!w@5=!w@1=!w@-@O2S1gf?!w@%CfAQ!s4%!w@%!uS4>O3S1h!uS&h!uS5!sN'?O3S1i!u`6?!u`,j!u`2BQ1RfA!u`%i!u`&jfB!{_2!t2,@O3S1k!t26@!t2,l!t22CQ1RfB!t2%k!t2&lfC!vj1G!vj&Ef@!vj5A!vj1A!vj-DO2S1mfC!vj%GfEQ!s4%!{+,!sm,BO3!u06B!u0'!u,2FQ1RfE!s?%!sh'CO3S1n!u:&QQ1n!sv6C!sv'fFO2O2g00CVS1o!u^&JQ1DfHfCO2S1p!u:&GO2S1qfFO4!sK$AQ1Bf0Q1CfKfI!sI&HO2fG!#;y$11opB0121f@!sw&ZQ!sq'!tx,DO3S1rO2S1s!ti,!s;$tO3Q!t<%g00D4fJQ1t!sg$s!s=$Q1oQ11fG!sY$!v&'0Q1RfG!xM%ug00EWS1v!t>$!tD1E!ur$2S1w!vB,w!vB6!sN$S1xO1S1yO2f0O2O2i221z!uQ$2!tS%Q1r!tT0H!tT+f0!t-'f0Q1yO2S1zfHO2O2!sf%g00FAS1{fFO1!|]'RfF!u7%|Q1{Q!tJ%}!sC'!si$~g00FfQ1NQ1OO2S20!}$$KQ1N!t<&K!s?$!s<'PO2!#B/$!s+%S2!t9+NO2S!tS$GNS23g00Gj!s|%f1O3pB0000i232Ha!t|$3S24Q22Q23!sf'!t$/!sF$5!~u6HO3S26O2S27Q1LQ26!s^$S28!vO,LQ1RfK!ul$29!s`,IO3S2:!wh+2:!wh6I!~-+2;fLO2O2f9!tP3J!x4$2<!v/$!s;'KO3!tW&=!u'+f!vm$>Q1LfO!sC&?!tt,PQ1RfO!t:%@!so,MO3S2A!tt,A!tt6M!tt,BfP!tt$E!tA&QO2S2CQ1LfR!tA&D!s[$!s%&g00HNS2Eg00HnS2!y>$0Q2FO1g00IZS2!{g$!s+$g00J8S2HQ11f4O2f2g00JVS2IQ11O1O4f1Q!sC%3O2!|c$K4S2J!sC$g00KRS2Kg00L6S2L!s;'LaS2Mg00M@S2NQ2Ng00M`S2Og00N@Q!sN&Q2MQ!sD$Q!s?%dS2P!sB:OHS2Q!ty%P3S2R!s1&VS2S!ue$5O2S2TQ!s4&!#F6%2O3S2Ug00Q9S2V!sC%g00Q`!sE&S2W!uE$RES2XO7Q!tL9Q!tG$Q!tB$Q2W!t2'6O2O3Q2VQ2TO4Q2XO7O7S2Yg00ReS2ZQ2NO1Q2YO8g00SG!t#,!y@$[g00Sif0f2Q1Gg00T[S2\g00U;S2]!#9+$!s6%[f0f2O2Q2]O3dg00V!#4e$Kf1O3O4S2^i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}N$7i284__x!#3Z$8i294__x3!s4$9i2:4__x4!s4$:!yp/!#64,f!vd$_!#KK$!s9$2f3!#5E&!sN,1f2O2S2`f3!sN+3!#L?%2!~h07!s+$8!s+$9!s+$:f0!{}6Q!{}%S2a!|],QO3S2bQ1RfSO1fTf=O5i2;7__arith!uu$;i2<2H!ue%<i2=2H!v#%=!#O}$n200100001012!s/$00i2>2H0!sL$>i2?1H!s1$?!sW?@6__sat1!tA$@i2A!s6%2!s6$Ai2B5cstr0!s5$Bi2C4cstr!s4$CQ!#9k%sO2S2cg00VfS2dQ1rQ!#89&|Q1}Q1~Q20Q21Q24Q!#69$27Q28!#4m%2:O2f9Q2<Q!#4P$2>Q2?!sB'AO2fEQ2CQ!#34$2EQ!~y/!~F&!xD$eQ!~B&Q2K!{~9!|=>g00XAS2f!zl%O2!|70S2gQ!|0+gO8Q2[Q2^!{$%!zt%!zk%!zc%S2h!sl$JQ1K!#;]'Kf1!yO1S2if0Q2bf6O!w/%;!xT%!xN80!wu,!xH%!xC8!sL0212@!x/%!w~%!wv'!w]HLQ2:Q1P!w]8LQ2A!sB%!w]?!wS`Q2Tg00Xdg00YK!s6$!w^%NO2Q1=O3S2j!w`+k!w`,k!w`El!sn$Lf0!#E1%Lf1!#=s27S2m!w`%5!w`~!w`4O3S2nO6!|_'qO2S2oQ2dfG!|YNfL!|X<f!wx/2hQ2if0fTf2!z<~!z<\fL!z;<fP!z:12lQ2m!u@$1!wt~!wt8pO6!#Hi/JQ1u!yc&!#GX$!w}J29!ud;JQ2@!|y4!||7!#AQ$HQ11!#`'$Q!#AA'!}=aUQ2VQ!|{-q!|{,q!|{C!s+$8S2!#JP$!v>$2!#ZA&JQ2`!}-4!#<9$S2s!#LK$!#;[$FO3!z^~!z^32oQ!xE,!#L[&JQ1z!xFX;!xF>B!{,2rQ!un$2aQ2bf>!ukF1!ukH1!ukGcQ2nO6O9O6i2D2Hd!sp$Di2E3Hbn!s3$E!s}'11!tK8?i2F2Hb!s2$F!tQ+!sR<G3Ha!t#%G!sSC!s+$3!sL=!#WV+:Q1Df8g00YnQ1:f4f3!#WJ$EQ1=f7O2S2tf6!#W;$:f8Q!s4%O3ei2H2I!#A\$Hi2I2_!s2%Ii2J2Hp!s2$Ji2K3ls'!s3$Ki2L1!s>%Lf4f0O7!uM'M1!uK%Mi2N2z!#PY$Ni2O1m!s1$O!s+$0i2P4seg!#k'$Po").
Qed.

Ltac peel_collect sidetac hitstop M a za n k :=
  lazymatch M with
  | wbytes ?M' (Z_to_bv 64 ?zb) ?bs =>
      tryif (lazymatch hitstop with true => constr_eq (Z_to_bv 64 zb) a | _ => fail end)
      then (let L := fresh "PLL" in pose (L := @nil (Z * list byte)); let Lc := constr:(L) in
            k Lc M constr:(@Forall_nil (Z * list byte) (layer_out za n)) constr:(O))
      else (let H := fresh "PL" in
            tryif assert (H : layer_out za n (zb, bs))
                    by (change_no_check ((0 <= za < 2^64 /\ za + Z.of_nat n <= 2^64 /\ 0 <= zb < 2^64 /\
                                          zb + Z.of_nat (length bs) <= 2^64 /\
                                          (za + Z.of_nat n <= zb \/ zb + Z.of_nat (length bs) <= za))%Z); sidetac)
            then peel_collect sidetac hitstop M' a za n ltac:(fun ls m pf cnt =>
                   let L := fresh "PLL" in
                   pose (L := @cons (Z * list byte) (zb, bs) ls);
                   let Lc := constr:(L) in
                   k Lc m constr:(@Forall_cons (Z * list byte) (layer_out za n) (zb, bs) ls H pf) constr:(S cnt))
            else (let L := fresh "PLL" in pose (L := @nil (Z * list byte)); let Lc := constr:(L) in
                  k Lc M constr:(@Forall_nil (Z * list byte) (layer_out za n)) constr:(O)))
  | _ => let L := fresh "PLL" in pose (L := @nil (Z * list byte)); let Lc := constr:(L) in
         k Lc M constr:(@Forall_nil (Z * list byte) (layer_out za n)) constr:(O)
  end.

Ltac peel_multi sidetac hitstop :=
  lazymatch goal with
  | |- rdn ?segs ?M (Z_to_bv 64 ?za) ?n = ?R =>
      peel_collect sidetac hitstop M (Z_to_bv 64 za) za n ltac:(fun L m pf cnt =>
        lazymatch cnt with
        | O => fail
        | S O => fail
        | _ => change_no_check (rdn segs (wbytes_layers m L) (Z_to_bv 64 za) n = R);
               rewrite (rdn_wbytes_skip segs L m za n pf)
        end);
      repeat match goal with H : layer_out _ _ _ |- _ => clear H end;
      repeat match goal with L := _ : list (Z * list byte) |- _ => clear L end
  end.
