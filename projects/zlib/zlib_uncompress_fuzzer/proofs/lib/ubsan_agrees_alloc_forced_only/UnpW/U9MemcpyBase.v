(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From LinuxProcessSemantics.LinuxProcessSem Require State Run.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk WalkTac MmapSim RefMemcpyLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9MemcpyBase () := KReplay.lz_vm "##EMI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3K!uO72ex01!ui29Datatypes3nat!v0:2eq!v/>6of_natC!s`2Peano!ui0!t?72!sEA!vk=6to_natK!x0<1C4!sa&9micromega;ZifyClasses;rew_iff_rev!t4<3max!snB5mkrelC!tV78!t,%fl!wU:q!tsD5mkapp!sK68ZifyInst@!wD%_!v,%_eq!uB<8max_spec!xR9or00!wS<4list02I!tW5:ZM!u/,!t?$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!}i@3!u\N1!v|B!}Q=!sF%!vp76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L1!zJ>5PExpr!{>F3Op2!z%?!vc$1!smI3!t_E!t8=6option02!x^<8B!up&!sH6!|S-CZ!sT$Checker_sou!y;?bool!#4w>!sF$1!t@A=!t@0!sR6!|'&4find!#6n24Znat5Nat2Z6inj_lt!w3I5!#<i9x!#<i=4la!tO5!#:[+add!#:68eq_ind_r!sD87and_indK!#8u:1!s@<!#@'G!#;:B9and_morph!sOB6eq_iff!wG>8inj_succ!spB7!#>J%!sq>9is_nonneg!{{E3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Abbreviation RSEGS := TgtO_zlib_uncompress_fuzzer_ubsan.M.loaded_segments.

(* [comment removed for export] *)
Record mcH {RCa1 : RunCtx}  (mem0 : word -> option byte) (dst src : word) (n : Z) (bs : list byte) : Prop := MCH {
  Hn : (0 <= n < 2 ^ 64)%Z;
  Hlen : length bs = Z.to_nat n;
  Hsrc : rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem0 src (length bs) = Some bs;
  Hdst : store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem0 dst (length bs) = true;
  Hdisj : (bv_unsigned dst + n <= bv_unsigned src \/ bv_unsigned src + n <= bv_unsigned dst)%Z;
  Hnws : (bv_unsigned src + n < 2 ^ 64)%Z;
  Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z }.
Arguments MCH {RCa1}.  (* a worker (A1) tool *)

Section MC.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Hypothesis HOK : mcH mem0 dst src n bs.

  Let Hn := Hn _ _ _ _ _ HOK.
  Let Hlen := Hlen _ _ _ _ _ HOK.
  Let Hsrc := Hsrc _ _ _ _ _ HOK.
  Let Hdst := Hdst _ _ _ _ _ HOK.
  Let Hdisj := Hdisj _ _ _ _ _ HOK.
  Let Hnws := Hnws _ _ _ _ _ HOK.
  Let Hnwd := Hnwd _ _ _ _ _ HOK.

  (* [comment removed for export] *)
  Definition memk (k : Z) : word -> option byte := wbytes mem0 dst (firstn (Z.to_nat k) bs).
  (* [comment removed for export] *)
  Definition sb_ (j : Z) (m : nat) : list byte := sub bs (Z.to_nat j) m.
  (* [comment removed for export] *)
  Definition b_ (j : Z) : byte := nth (Z.to_nat j) bs (Z_to_bv 8 0).

  Lemma lenZ : Z.of_nat (length bs) = n.
  Proof. rewrite Hlen. lia. Qed.

  (* [comment removed for export] *)

  Lemma memk_n : memk n = wbytes mem0 dst bs.
  Proof. unfold memk. rewrite <- Hlen, firstn_all. reflexivity. Qed.

  Lemma sb_len : forall j m, (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z -> length (sb_ j m) = m.
  Proof. intros j m Hj Hm. unfold sb_. apply sub_length. rewrite Hlen. lia. Qed.

  (* [comment removed for export] *)
  Lemma rd_src : forall k j m,
      (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z ->
      rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (memk k) (at_ src j) m = Some (sb_ j m).
  Proof.
    intros k j m Hk Hj Hm. unfold memk, sb_.
    pose proof (u64_range src). pose proof (u64_range dst).
    destruct m as [|m'].
    { cbn. unfold sub. cbn. reflexivity. }
    rewrite rdn_wbytes_out.
    - replace (at_ src j) with (at_ src (Z.of_nat (Z.to_nat j))) by (f_equal; lia).
      apply (rdn_sub (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem0 (length bs)); [exact Hsrc | rewrite Hlen; lia].
    - rewrite length_firstn, Hlen, at_u; lia.
    - rewrite at_u; lia.
    - rewrite length_firstn, Hlen. lia.
  Qed.

  Lemma rd_src1 : forall k j,
      (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 1 <= n)%Z ->
      rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (memk k) (at_ src j) 1 = Some [b_ j].
  Proof.
    intros k j Hk Hj H1. rewrite (rd_src k j 1) by lia. unfold sb_, b_.
    rewrite sub_nth; [reflexivity | rewrite Hlen; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma wr_dst : forall k j m,
      (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z ->
      store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (memk k) (at_ dst j) m = true.
  Proof.
    intros k j m Hj Hm. unfold memk.
    apply (store_ok_at (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) mem0 dst (length bs)); try assumption; rewrite ?lenZ; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma memk_extend : forall k l m,
      (0 <= k)%Z -> (k + Z.of_nat m <= n)%Z -> l = sb_ k m ->
      wbytes (memk k) (at_ dst k) l = memk (k + Z.of_nat m).
  Proof.
    intros k l m Hk Hm ->. unfold memk, sb_.
    replace (at_ dst k) with (at_ dst (Z.of_nat (Z.to_nat k))) by (f_equal; lia).
    rewrite wbytes_extend' by (rewrite Hlen; lia). f_equal. f_equal. lia.
  Qed.

  Lemma memk_extend1 : forall k (b : byte),
      (0 <= k)%Z -> (k + 1 <= n)%Z -> b = b_ k ->
      wbytes (memk k) (at_ dst k) [b] = memk (k + 1).
  Proof.
    intros k b Hk H1 ->.
    replace (k + 1)%Z with (k + Z.of_nat 1)%Z by lia.
    rewrite <- (memk_extend k (sb_ k 1) 1); try lia; [|reflexivity].
    unfold sb_, b_. rewrite sub_nth by (rewrite Hlen; lia). reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma sb4_split : forall j (q : nat), (0 <= j)%Z -> (q <= 4)%nat ->
      sb_ j 4 = sb_ j q ++ sb_ (j + Z.of_nat q) (4 - q).
  Proof.
    intros j q Hj Hq. unfold sb_.
    replace 4%nat with (q + (4 - q))%nat at 1 by lia. rewrite sub_split. f_equal. f_equal. lia.
  Qed.

  Lemma skipn_sb : forall j (q m : nat), (0 <= j)%Z ->
      skipn q (sb_ j m) = sb_ (j + Z.of_nat q) (m - q).
  Proof.
    intros j q m Hj. unfold sb_, sub. rewrite skipn_firstn_comm, <- skipn_add. f_equal. f_equal. lia.
  Qed.

  Lemma firstn_sb : forall j (q m : nat), (q <= m)%nat -> firstn q (sb_ j m) = sb_ j q.
  Proof. intros j q m Hq. unfold sb_, sub. rewrite firstn_firstn. f_equal. lia. Qed.

  (* [comment removed for export] *)
  Lemma merge_sb : forall j (q : nat) (v : word),
      (0 <= j)%Z -> (j + 8 <= n)%Z -> (1 <= q <= 3)%nat ->
      v = v_or (v_slli (LWv (sb_ (j + 4) 4)) (32 - 8 * Z.of_nat q)) (v_srliw (LWv (sb_ j 4)) (8 * Z.of_nat q)) ->
      word_to_le_bytes 4 v = sb_ (j + Z.of_nat q) 4.
  Proof.
    intros j q v Hj H8 Hq Hv.
    rewrite (sw_bytes_merge (sb_ j 4) (sb_ (j + 4) 4) q v); try (apply sb_len; lia); try assumption.
    rewrite skipn_sb, firstn_sb by lia.
    rewrite (sb4_split (j + Z.of_nat q) (4 - q)) by lia.
    f_equal. f_equal; lia.
  Qed.

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma mc_lbu : forall regs pc rom w rd rs (imm : bv 12) k j0 j,
    fetch_word (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
    getr regs rs = at_ src j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 1 <= n)%Z ->
    RiscvSemantics.step (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs pc (memk k) rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (LBv (b_ j))) (v_addi pc 4) (memk k) rom).
  Proof.
    intros regs pc rom w rd rs imm k j0 j Hf He Hd Hrs Hj Hk Hj0 Hj1.
    eapply step_lbu; [exact Hf | exact He | exact Hd |].
    rewrite Hrs, at_addi, Hj. apply rd_src1; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_lw : forall regs pc rom w rd rs (imm : bv 12) k j0 j,
    fetch_word (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
    getr regs rs = at_ src j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 4 <= n)%Z ->
    RiscvSemantics.step (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs pc (memk k) rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (LWv (sb_ j 4))) (v_addi pc 4) (memk k) rom).
  Proof.
    intros regs pc rom w rd rs imm k j0 j Hf He Hd Hrs Hj Hk Hj0 Hj4.
    eapply step_lw; [exact Hf | exact He | exact Hd | |].
    - rewrite Hrs, at_addi, Hj. apply (rd_src k j 4); lia.
    - symmetry. apply u_lez4. apply sb_len; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_sb : forall regs pc rom w rs1 rs2 (imm : bv 12) k k0 (v : word),
    fetch_word (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
    getr regs rs1 = at_ dst k0 -> (k0 + bv_signed imm = k)%Z ->
    getr regs rs2 = v -> Z_to_bv 8 (bv_unsigned v) = b_ k ->
    (0 <= k)%Z -> (k + 1 <= n)%Z ->
    RiscvSemantics.step (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs pc (memk k) rom) =
    MachineOk (mkst regs (v_addi pc 4) (memk (k + 1)) rom).
  Proof.
    intros regs pc rom w rs1 rs2 imm k k0 v Hf He Hd Hrs1 Hk Hrs2 Hb Hk0 Hk1.
    rewrite <- (memk_extend1 k (b_ k)) by (lia || reflexivity).
    eapply MmapSim.step_sb_at; [exact Hf | exact He | exact Hd | | exact Hrs2 | exact Hb |].
    - rewrite Hrs1, at_addi, Hk. reflexivity.
    - apply wr_dst; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma mc_sw : forall regs pc rom w rs1 rs2 (imm : bv 12) k k0 (v : word),
    fetch_word (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) ->
    getr regs rs1 = at_ dst k0 -> (k0 + bv_signed imm = k)%Z ->
    getr regs rs2 = v -> word_to_le_bytes 4 v = sb_ k 4 ->
    (0 <= k)%Z -> (k + 4 <= n)%Z ->
    RiscvSemantics.step (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs pc (memk k) rom) =
    MachineOk (mkst regs (v_addi pc 4) (memk (k + 4)) rom).
  Proof.
    intros regs pc rom w rs1 rs2 imm k k0 v Hf He Hd Hrs1 Hk Hrs2 Hb Hk0 Hk4.
    replace (k + 4)%Z with (k + Z.of_nat 4)%Z by lia.
    rewrite <- (memk_extend k (sb_ k 4) 4) by (lia || reflexivity).
    rewrite <- Hb.
    eapply step_sw_at; [exact Hf | exact He | exact Hd | | exact Hrs2 |].
    - rewrite Hrs1, at_addi, Hk. reflexivity.
    - apply wr_dst; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma sw_val_plain : forall k, (0 <= k)%Z -> (k + 4 <= n)%Z ->
    word_to_le_bytes 4 (LWv (sb_ k 4)) = sb_ k 4.
  Proof. intros k Hk H4. apply sw_bytes_LWv. apply sb_len; lia. Qed.

  (* [comment removed for export] *)
  Lemma sb_val_plain : forall k, Z_to_bv 8 (bv_unsigned (LBv (b_ k))) = b_ k.
  Proof. intros k. apply sb_byte_LBv. Qed.

  Lemma sb_val_srli : forall j (q : nat), (0 <= j)%Z -> (j + 4 <= n)%Z -> (q <= 3)%nat ->
    Z_to_bv 8 (bv_unsigned (v_srli (LWv (sb_ j 4)) (8 * Z.of_nat q))) = b_ (j + Z.of_nat q).
  Proof.
    intros j q Hj H4 Hq. rewrite sb_byte_srli_LWv; [| apply sb_len; lia | exact Hq].
    unfold sb_, b_, sub.
    rewrite nth_firstn. replace (q <? 4)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
    rewrite nth_skipn. f_equal. lia.
  Qed.

  Lemma sb_val_word0 : forall j, (0 <= j)%Z -> (j + 4 <= n)%Z ->
    Z_to_bv 8 (bv_unsigned (LWv (sb_ j 4))) = b_ j.
  Proof.
    intros j Hj H4.
    pose proof (sb_val_srli j 0 Hj H4 ltac:(lia)) as E.
    rewrite Z.add_0_r in E. rewrite <- E. f_equal. f_equal.
    unfold v_srli. rewrite Z.mul_0_r, Z.shiftr_0_r. symmetry. apply Z_to_bv_bv_unsigned.
  Qed.

  (* [comment removed for export] *)
  Lemma merge_s16 : forall (v : word) j1 j2 k,
      v = v_or (v_slli (LWv (sb_ j2 4)) 16) (v_srliw (LWv (sb_ j1 4)) 16) ->
      (j2 = j1 + 4)%Z -> (k = j1 + 2)%Z -> (0 <= j1)%Z -> (j1 + 8 <= n)%Z ->
      word_to_le_bytes 4 v = sb_ k 4.
  Proof.
    intros v j1 j2 k -> -> -> Hj H8.
    replace (j1 + 2)%Z with (j1 + Z.of_nat 2)%Z by lia. apply merge_sb; try lia. reflexivity.
  Qed.

  Lemma merge_s8 : forall (v : word) j1 j2 k,
      v = v_or (v_slli (LWv (sb_ j2 4)) 24) (v_srliw (LWv (sb_ j1 4)) 8) ->
      (j2 = j1 + 4)%Z -> (k = j1 + 1)%Z -> (0 <= j1)%Z -> (j1 + 8 <= n)%Z ->
      word_to_le_bytes 4 v = sb_ k 4.
  Proof.
    intros v j1 j2 k -> -> -> Hj H8.
    replace (j1 + 1)%Z with (j1 + Z.of_nat 1)%Z by lia. apply merge_sb; try lia. reflexivity.
  Qed.

  Lemma merge_s24 : forall (v : word) j1 j2 k,
      v = v_or (v_slli (LWv (sb_ j2 4)) 8) (v_srliw (LWv (sb_ j1 4)) 24) ->
      (j2 = j1 + 4)%Z -> (k = j1 + 3)%Z -> (0 <= j1)%Z -> (j1 + 8 <= n)%Z ->
      word_to_le_bytes 4 v = sb_ k 4.
  Proof.
    intros v j1 j2 k -> -> -> Hj H8.
    replace (j1 + 3)%Z with (j1 + Z.of_nat 3)%Z by lia. apply merge_sb; try lia. reflexivity.
  Qed.

  Lemma sb_val_srli8 : forall j k, (0 <= j)%Z -> (j + 4 <= n)%Z -> (k = j + 1)%Z ->
    Z_to_bv 8 (bv_unsigned (v_srli (LWv (sb_ j 4)) 8)) = b_ k.
  Proof.
    intros j k Hj H4 ->. replace (j + 1)%Z with (j + Z.of_nat 1)%Z by lia.
    rewrite <- (sb_val_srli j 1) by lia. reflexivity.
  Qed.

  Lemma sb_val_srli16 : forall j k, (0 <= j)%Z -> (j + 4 <= n)%Z -> (k = j + 2)%Z ->
    Z_to_bv 8 (bv_unsigned (v_srli (LWv (sb_ j 4)) 16)) = b_ k.
  Proof.
    intros j k Hj H4 ->. replace (j + 2)%Z with (j + Z.of_nat 2)%Z by lia.
    rewrite <- (sb_val_srli j 2) by lia. reflexivity.
  Qed.

  Lemma sb_val_word0' : forall j k, (0 <= j)%Z -> (j + 4 <= n)%Z -> (k = j)%Z ->
    Z_to_bv 8 (bv_unsigned (LWv (sb_ j 4))) = b_ k.
  Proof. intros j k Hj H4 ->. apply sb_val_word0; lia. Qed.

End MC.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Ltac rwH :=
  repeat match goal with
         | H : getr ?rg ?i = _ |- context [getr ?rg ?i] => rewrite !H
         end.

(* [comment removed for export] *)
Ltac unorm :=
  repeat match goal with
         | |- context [bv_unsigned (Z_to_bv 64 ?z)] =>
             lazymatch z with context [Z_to_bv 64 _] => fail | _ => rewrite (u_Z2bv z) by lia end
         end.

(* [comment removed for export] *)
Ltac mnorm := gres; imm_norm; rewrite ?v_addi_0; rwH; rewrite ?at_addi; vals_lit.

(* [comment removed for export] *)
Ltac cond_lia :=
  rwH; unfold c_ltu, c_eq, bv_ltu, bv_eqb; imm_norm; unorm;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq ]; lia.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma u_andi : forall (x : word) imm, (0 <= imm < 2 ^ 64)%Z ->
  bv_unsigned (v_andi x imm) = Z.land (bv_unsigned x) imm.
Proof.
  intros x imm Hi. unfold v_andi. rewrite Z_to_bv_unsigned.
  replace (bv_wrap 64 imm) with imm by (symmetry; apply bv_wrap_small; change (bv_modulus 64) with (2^64)%Z; lia).
  apply bv_wrap_small. change (bv_modulus 64) with (2^64)%Z. apply Z_land_range; [apply u64_range|lia].
Qed.

Lemma land_3 : forall a, (0 <= a)%Z -> Z.land a 3 = (a mod 4)%Z.
Proof. intros a Ha. change 3%Z with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_1 : forall a, (0 <= a)%Z -> Z.land a 1 = (a mod 2)%Z.
Proof. intros a Ha. change 1%Z with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(* [comment removed for export] *)
Lemma bits_lt32 : forall m, (0 <= m < 32)%Z ->
  (Z.land m 16 = 0 \/ Z.land m 16 = 16)%Z /\ (Z.land m 8 = 0 \/ Z.land m 8 = 8)%Z /\
  (Z.land m 4 = 0 \/ Z.land m 4 = 4)%Z /\ (Z.land m 2 = 0 \/ Z.land m 2 = 2)%Z /\
  (Z.land m 1 = 0 \/ Z.land m 1 = 1)%Z /\
  (m = Z.land m 16 + Z.land m 8 + Z.land m 4 + Z.land m 2 + Z.land m 1)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_U9MemcpyBase ()) [] "#,;<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q!s%-g003BS18O1O1S19O1S1:O1S1;!s7%<O2O2S1=g003gg004AS1>Q1>Q!tE$4`S1?Q10f2g005:S1@f0O1O3g005ZS1A!tI$62S1BQ!s%~Bg006QS1C!u%%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO2S1cO2i201kpB0120S1dg0070S1ef1O1g007PS1fQ!vq%1Q1@Q!s@%O1S1gO3S1hQ1A!s:&Q!sx%ig007kS1jQ1h!s_'g008VS1kQ13f1O2S1l!wX$93S1mQ10!s%$?Q10O1Q10f0i211x!t`$1!s>-Q!yv$9XS1n!s~'f0O3S1oO1i221y!sX$2!s^%S1pf1!tG$:6S1q!sT$O2S1rQ1gQ1lg00:PS1s!yN$0!s%'@!s%$0f0!tJ'!s1->Q!sl$Q!yg&!t5+t!ut+lQ1s!sH$!sy+e!sh0@!s:$!uz$0!sf'g00;5f1f1Q1rO<S1uO<O<g00;b!vI+vg00<DS1wQ11Q15!s>&!ux%Q1lf1O3O2!sB$2f1Q13!sB-Q13O3!|=%x!tH&!s3$y!sE$1Q12Q13f3O2S1zQ15f3Q1<O2S1{!v~&4f1O3f2!sN&5O2S1|Q15f6!sN&}p-0!w_+<^S1~g00=>S20g00=jS!uV$>VS22!sI%??S23!sW$EO2Q!s<+h!s-%@Q!s-%A2Q!~[$2Q!sS&DO2S24O3!s6'CO2S25O3S26!y]$APS27O2Q1~Q20Q21!t$%Q24!s/'!s]%BQ!}F$2Q25O3O3Q27O2S28!s]-6!s:$g00B<S29Q20O1O3O3!t3$B\S2:!s9$g00C<S2;!t|%CZS2<Q10f2O2!z-$D8S2=!zr$O4S2>g00DVS2!{+%g00E4S2@g00EXS2A!s;'FCS2Bg00FbS2CQ2Cg00GBS2Dg00GbS2EQ!sQ&Q2BQ!sG$Q!sB$HFS2F!sB;jS2G!sB7f4O6S2Hg00INS2I!se:J2S2J!uX%J]S2K!v`$7!w_&S2Lg00K@S2MQ!sA&8O2S2NO4g00KgS2OO7O7Q!tk9Q!tC9Q!t>$Q2Ng00LGS2Pg00LnS2Q!t-$3O2S2RO4Q2OO7!shBLQ2MQ!sS+O7O7g00MQS2SQ2CO1Q2@!teVRQ2PQ2N!tP+!sr'!uBA!tX$L!s[&S2TO8O8g00N3!s\,!{D$Ug00NUf0f2Q1qg00OGS2Vg00OgS2W!~0%!s6$PGf!z$$Q2WO3dg00Q!{B%3!~e$4S2Xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#4K$7i284__p!sB%8!~J+Q1wQ11f2Q1o!#4#'0!#4#,!#44$3O2O!#3@&!#4^'f2f3O3pB1000!s++126!s+$7!s+$8f0!#5<%!yi$Yf5f8f6f2O5i297__arith!u2$9i2:2H!tl%:i2;1H!s1$;f1f0O2n20010!s#$12!s/&i2<2z0!sc$<i2=2H!s2%=O4Q1jQ1i!tG$lQ1<O2Q1m!#7o&AQ1@Q15g00QRS2Z!#8>-uQ1bQ1<!#8i&<O2S2[O<Q1vQ1xQ!#6f+zQ1{Q15f1!sJ$f2Q1|Q1}p-0!vs-!#44$8Q!#4#'Q!#3v%Q2>Q!#3F%!zy<!#3$7!}6<HQ2T!}U>!#3=85O6!{TH!}-/Q!}%`Lg00R4S2\Q!~c&!v~$]!}9T\Q!s[+O8O8Q2UQ2X!|-%!{z%!{q%!{i%!{a%!{Y%i2>4__p!{u%>!wu1!{j'!{=$0!#<t'f3!s9'!{k-5f2!u3&^Q2^!{eA!s+$>f0Q12f8!|d%2Yf8f5f6f1O6!{`%!{Z%!{UC!{O%!{I'O4O4g00R[S2_!{A$dO2Q!s1&>!zd$!u-$3!#@p&3Q1c!#@5%!{'%w!sH%g00S5S2`f3Q16Q1;O1S2aO2S2b!uh$!#?c%2bQ2a!#@$'!sa&Q!s\+:O1S2cO2S2d!s\0dQ2c!s\=9O1S2eO2S2f!s\0fQ2e!s\=!#:T%1S2gO2S2h!sa0hQ2g!sa=!#;4%i!sY0i!sA+!#5I+3g00SSS2jQ!s%,bQ2!w%$fO2Q2hO2Q2iO2!y%%!s$%f0!w@05!w@1!s?,6Q1@f1!s?%Af!#H6%2k!u%37Q!wN%l!t|0l!wN:7Q!wF%m!sT0m!wF:7Q!w>%n!sT0n!w>:7Q!w1%o!sT0o!w1:7!w1/p!sY0p!w167Q!w+0lQ2mO2Q2nO2Q2oO2Q2p!w+5!s_$8Q1@f3!#Os%T!#Ih%f4!#Jz%=Q1Af6!vz$!to32!vw&q!tj0q!vw:2!vw&r!sT0r!vw:2!vw&s!sT0s!vw:2!vw&t!sT0t!vw:2!vw/u!sY0u!vw62!vw1qQ2rO2Q2sO2Q2tO2Q2u!vw1!#4p$i2?2HmpB112?i2@1mpB012@!tZ$2Q13!w&&O2S2vQ15!w9+<!#5q$Af5!w:&>!sY00O1O2!sV&0!sV,!{\4Q1@f2O1!wh&w!u[0w!wh9!sY+!wm$x!sY0x!wm9!sY+!wr$y!sY0y!wr9!sY+!ww$z!sY0z!ww9!sY'!w|-{!s^0{!w|5!t5+!x%/wQ2xO2Q2yO2Q2zO2Q2{!x%1i2A2Hk!w{$A!x%%f6!wE/!#M@%S2|!wI%!s6$!#:a%}!w}$Q1C!w~$g00TNS2~Q2|Q2}!uG013!u3$S30!s7,2aO3S31O2S3!ut'!sE0cO3S33O2S34!sE7eO3S35O2S36!sE7gO3S37O2S38!sE6!vZ+S39O2S3:Q30O2S3;O2S3<O2S3=O2S3>O2!uC'fQ32Q3>g00TkS3?Q30Q31!#Cs&!tt$@O3S3A!sP$4Q3=Q!sK&3Q!s@%B!s@$6Q3<!s@'5!s@&C!s@$8Q3;!s@'7!s@&D!s@$:!s:$!s@%9!s@&EQ3@!#=^$O4O4!|v$=!#>B&O5!yc5!w|%!|$$3F!y_/3F!|$<!sZ&cO2S3G!sZ0G!|%<!sZ&eO2S3H!sZ0H!|&<!sZ&gO2S3I!sZ0I!|'<!zD&!|++3J!s_0J!|+8!t7&!|,-3FQ3GO2Q3HO2Q3IO2Q3J!|,1d!vt$A!s+$?!#4H1Q1Bf0O1O1S3K!#4P$3K!#4L%S3L!|$$B!#^L+3MQ1>Q3LQ3M!uF7Bf2!sq%N!wm&O!uH0O!wm:3N!wh&P!sU0P!wh:3N!wc&Q!sU0Q!wc:3N!w^&R!sU0R!w^:3N!wY/S!sZ0S!wY63N!wT1OQ3PO2Q3QO2Q3RO2Q3S!#9^3!#4U+2!wR2!#4X$1S3TO2S3U!wV$T!#4X$3V!#4X%!sK%!#9]$2~Q3UQ3VQ11Q!#41$!#3p$!#3W$!#3>'!yT&!u3%!#4u%W!s<3!#3V+XO2S3YQ!s-%ZO2S3[O2S3\O2S3]O2!tA'!#3V$]Q!#38+\Q!#3&+[Q!~t,ZQ!~f&YQ3Xg00UES3^Q3WQ3X!#4-&!w:,_O3S3`Q3_!~{M3T!z/&a!wv0a!z/;T!z/&!#IZ/3b!z/;T!z/&c!sU0c!z/;T!z/&!#J&/3d!z/;T!us/e!sZ0e!z/7T!z/1aQ3bO2Q3cO2Q3dO2Q3e!~]P!~`-fO1S3g!~e&g!~e+h!z5'B!#jJ%3i!~m&j!~m$hQ3jQ!~m7!~p-kO1S3l!wl&!#Hs/3m!wl;l!wl&!#Ht/3n!wl;l!wl&!#Hu/3o!wl;l!wl&!#Hq/3p!wl;l!wl/!#Ga/3q!wl7l!wl1mQ3nO2Q3oO2Q3pO2Q3q!~uMDO1S3rO2S3s!wa$r!~p&t!~p&D!~k,sQ3tQ!~k8!uD,g!~`&u!s7,!#?R$vO2S3w!sY$:Q!s4%xO2S3yO2S3zO2S3{O2!t2'!~\%{!~\-z!~\-y!~\'wQ3xQ3^Q3uQ3v!~K&!w?%|O3S3}!#>]&vQ3EQ3|!~RNr!yd&~!wS0~!yd;r!yd%40!sU/40!yd;r!yd%41!sU01!yd;r!uK%42!sU02!yd;r!yd-43!sZ03!yd7r!yd1~Q40O2Q41O2Q42O2Q43!~RQ!~I$44O1S45!~N%45!~N'46!~N&3iO1S47!~J%48Q1>Q46Q48Q!~J8!~A$49O1S4:!w`%4;!uO0;!w`:4:!w`&<!sU0<!w`:4:!w`&=!sU0=!w`:4:!w`&>!sU0>!w`:4:!w`/?!sZ0?!w`64:!w`04;Q4<O2Q4=O2Q4>O2Q4?!~FMEO1S4@O2S4A!wY$@!~F%4B!~F&E!~F+4AQ4BQ!#>38!}w%Y!to&16g00U_S4C!u1%1S4DQ4DO3S4EO2S4FO2S4GO2S4HO2S4IO2!t''!~?$4I!~?,4H!~?,4G!~?,4FQ!}~&YQ4EQ3`!~E&4DO2!~-M4@!yL&!#G,/4J!yL;@!yL&K!sU0K!yL;@!yL&L!sU0L!yL;@!yL&M!sU0M!yL;@!yL/N!sZ0N!yL7@!yL1JQ4KO2Q4LO2Q4MO2Q4N!~-Q!~%%OO1S4P!~-&P!~-+Q!~-&47O1S4R!~-&S!~-$QQ4SQ!~-8!~%%TO1S4U!w`&V!uO0V!w`;U!w`&W!sU0W!w`;U!w`&X!sU0X!w`;U!w`&Y!sU0Y!w`;U!w`/Z!sZ0Z!w`7U!w`1VQ4WO2Q4XO2Q4YO2Q4Z!~-MFO1S4[O2S4\!wY$[!~-&]!~-&F!~-,\Q4]Q!~-2!u>,!#DD$S4^!s7,2eO3S4_O2S4`Q!#Ib'3:Q!s:%!wv$!xV$!wQ$dO2!t2'!~5%d!~5-c!~5&4`Q4bQ3^Q4^Q4_!#=B&!wb$!t;$f!#IE%4a!#IE&:Q4_Q3EQ4e!~FN[!yd&g!wS0g!yd;[!yd&!#i_/4h!yd;[!u$&!#i[/4i!yd;[!yd&j!sU0j!yd;[!yd/k!sZ0k!yd7[!yd1gQ4hO2Q4iO2Q4jO2Q4k!~FR!~A$lO1S4m!~F&m!~F+n!~F'RO1S4o!~F&p!~F$nQ4pQ!~F9!~A$qO1S4!#B0%4!#f</4s!w`;!#B0&!#f=/4t!w`;!#B0&!#f9/4u!w`;!#B0&v!sU0v!w`;!#B0/!#dg/4w!w`7!#B004sQ4tO2Q4uO2Q4vO2Q4w!~FMGO1S4xO2S4y!wY$x!~F&z!~F&G!~F,yQ4zQ!~F2!}w0!#=N+Q4C!#rL,4{O1S4|Q4|O3S4}O2S4~O2S50O2S51O2S52O2!t-'!~B$52!~B,51!~B,50Q!~%,~!#TH+4}!#=Q,|!#=QOx!yO%5!#FH/53!yO;x!yO%54!sU04!yO;x!yO%55!sU05!yO;x!yO%56!sU06!yO;x!yO-57!sZ07!yO7x!yO053Q54O2Q55O2Q56O2Q57!~1RlO1S58O1S59!~1%59!~1'5:!~1'oO1S5;!~1%5<Q1>Q5:Q5<Q!~19qO1S5=O1S5>!w`&!#FH/5?!w`:5>!w`&@!sU0@!w`:5>!w`&A!sU0A!w`:5>!w`&B!sU0B!w`:5>!w`/C!sZ0C!w`65>!w`1?Q5@O2Q5AO2Q5BO2Q5C!~1MHO1S5DO2S5E!wY$D!~1%5F!~1&H!~1+5EQ5FQ!~19!#SR&!to%16Q17Q!#HW+5GO1S5HQ5HO3S5IO2S5JO2S5KO2S5LO2S5MO2!t-'!~1%M!~1-L!~1-K!~1'wQ5J!#H\&:Q5IQ3E!~1&5H!~1O5D!yO&!#FK/5N!yO;D!yO&!#fp/5O!yO;D!yO&!#fp/5P!yO;D!yO&!#fp/5Q!yO;D!yO/!#fu/5R!yO7D!yO1NQ5OO2Q5PO2Q5QO2Q5R!~1Q!~+%SO1S5T!~1&T!~1+U!~1&5;O1S5V!~1&W!~1$UQ5WQ!~18!~+%XO1S5Y!w`&!#FK/5Z!w`;Y!w`&[!sU0[!w`;Y!w`&\!sU0\!w`;Y!w`&]!sU0]!w`;Y!w`/^!sZ0^!w`7Y!w`1ZQ5[O2Q5\O2Q5]O2Q5^!~1MIO1S5_O2S5`!wY$_!~1&a!~1&I!~1,`Q5aQ!~1?!#=<0!~1-bO1S5cQ5cO3S5dO2S5!vl$fO2S5!vG$hO2!t-'!~1%h!~1-g!~1-f!~1-e!#Sg+5d!#=<+5c!~1P_!yO&!#GA/5i!yO;_!yO&!#GA/5j!yO;_!yO&!#G</5k!yO;_!yO&!$1U/5l!yO;_!yO/!#gf/5m!yO7_!yO1iQ5jO2Q5kO2Q5lO2Q5m!~1R!~+$nO1S5o!~1&o!~1+p!~1'VO1S5q!~1&r!~1$pQ5rQ!~19!~+$sO1S5t!w`&!#GA/5u!w`;t!w`&!#GA/5v!w`;t!w`&!#G</5w!w`;t!w`&!$+y/5x!w`;t!w`/!$+z/5y!w`7t!w`1uQ5vO2Q5wO2Q5xO2Q5y!~1MJO1S5zO2S5{!wY$z!~1&|!~1&J!~1,{Q5|Q!~1+!u8,!#r2$S5}!s7,2!}s$~O2S60!sY$!#vK,3:Q!s@%1O2S62O2S63O2S64O2!t2'!~5$64!~5&60Q63Q3^Q5}Q5~!#S[&cO2S65O3S66!sW$6Q62!#v-+61!#Sg+5~Q3EQ65!~FNz!yd%6!#FK/67!yd;z!t]&8!sU08!yd;z!yd%69!sU09!yd;z!yd%6:!sU0:!yd;z!yd-6!#gf/6;!yd7z!yd067Q68O2Q69O2Q6:O2Q6;!~FRnO1S6<O1S6=!~F%6=!~F'6>!~F'qO1S6?!~F%6@Q1>Q6>Q6@Q!~F9sO1S6AO1S6B!w`&!#FK/6C!w`:6B!w`&D!sU0D!w`:6B!w`&E!sU0E!w`:6B!w`&!$/r/6F!w`:6B!w`/!$/r/6G!w`66B!w`1CQ6DO2Q6EO2Q6FO2Q6G!~FMKO1S6HO2S6I!wY$H!~F%6J!~F&K!~F+6IQ6JQ!~F+!}w6!#Sg19O1S6!t-$LQ6LO3S6MO2S6NO2S6OO2S6PO2S6QO2!t%'!~=%Q!~=-PQ!}|,O!}|-N!#Sb+6M!#=L+6L!#=LN6H!yJ&!#FF/6R!yJ;H!yJ&!$-8/6S!yJ;H!yJ&T!sU0T!yJ;H!yJ&U!sU0U!yJ;H!yJ/!#gd/6V!yJ7H!yJ1RQ6SO2Q6TO2Q6UO2Q6V!~+Q!~#%WO1S6X!~+&X!~++Y!~+&6?O1S6Z!~+&[!~+$YQ6[Q!~+8!~#%\O1S6]!w`&!#FF/6^!w`;]!w`&_!sU0_!w`;]!w`&`!sU0`!w`;]!w`&!$/$/6a!w`;]!w`/!$/,/6b!w`7]!w`1^Q6_O2Q6`O2Q6aO2Q6b!~+MLO1S6!v%$d!wY$c!~+&e!~+&L!~+,dQ6eQ!~+9!#Sb7{O1S6fO1S6gQ6gO3S6hO2S6iO2S6jO2S6kO2S6lO2!t%'!~+%l!~+-k!~+-j!#u;+6i!#S]+6h!#S]+6g!~+Pc!yJ&!#FA/6!$/%:6c!yJ&!$/%/6!$/%:6c!yJ&!$/%/6!$/%:6c!yJ&!$/%/6!$/%:6c!yJ/!$/%/6!$/%66c!yJ1mQ6nO2Q6oO2Q6pO2Q6q!~+R!~#$rO1S6s!~+&s!~++t!~+'ZO1S6u!~+&v!~+$tQ6vQ!~+9!~#$wO1S6!#cJ%6!#FA/6y!w`;!#cJ%6!$L9/6z!w`;!#cJ%6!$L0/6{!w`;!#cJ%6|!sU0|!w`;!#cJ-6}!sZ0}!w`7!#cJ06yQ6zO2Q6{O2Q6|O2Q6}!~+MMO1S6~O2S70!wY$~!~+%71!~+&M!~++70Q71Q!~+?!#S]1{O1S72O1S73Q73O3S74O2S75O2S76O2S77O2S78O2!t%'!~+$78!~+,77!~+,76!~+,75!#SX+74!#=2+73!~+P~!yJ%7!#G2/79!yJ;~!yJ%7!#G2/7:!yJ;~!yJ%7!#G,/7;!yJ;~!yJ%7!$/m/7<!yJ;~!yJ-7!$/r/7=!yJ7~!yJ079Q7:O2Q7;O2Q7<O2Q7=!~+RrO1S7>O1S7?!~+%7?!~+'7@!~+'uO1S7A!~+%7BQ1>Q7@Q7BQ!~+9wO1S7CO1S7!#cE%7!#G2/7E!w`:7!#cE%7!#G2/7F!w`:7!#cE%7!#G,/7G!w`:7!#cE%7!$Ot/7H!w`:7!#cE-7!$Ot/7I!w`67!#cE07EQ7FO2Q7GO2Q7HO2Q7I!~+MNO1S7JO2S7K!wY$J!~+&L!~+&N!~+,KQ7LQ!~+2!$#r1!to%!#=2$5GO1S7MO1S7NQ7NO3S7OO2S7PO2S7QO2S7RO2S7SO2!t%'!~+%S!~+-R!~+&4`Q7Q!#tt+7P!#S6+7O!#=2+7N!~+O7J!yJ&!#G2/7T!yJ;J!yJ&!#G2/7U!yJ;J!yJ&!#G,/7V!yJ;J!yJ&!$/k/7W!yJ;J!yJ/!$/p/7X!yJ7J!yJ1TQ7UO2Q7VO2Q7WO2Q7X!~+Q!~#%YO1S7Z!~+&Z!~++[!~+&7AO1S7\!~+&]!~+$[Q7]Q!~+8!~#%^O1S7!#c@%7!#G2/7`!w`;!#c@%7!#G2/7a!w`;!#c@%7!#G,/7b!w`;!#c@%7!$O4/7c!w`;!#c@-7!$O9/7d!w`7!#c@07`Q7aO2Q7bO2Q7cO2Q7d!~+MOO1S7!uR$f!wY$e!~+&g!~+&O!~+,fQ7gQ!~+?!#=20!~+%hO1S7iQ7iO3S7jO2S7kO2S7lO2S7mO2S7nO2!t%'!~+%n!~+-m!~+-l!~+-k!#S>+7j!#=2,i!~+Pe!yJ&!#G2/7o!yJ;e!yJ&!#G2/7p!yJ;e!yJ&!#G,/7q!yJ;e!yJ&!$ol/7r!yJ;e!yJ/!$0\/7s!yJ7e!yJ1oQ7pO2Q7qO2Q7rO2Q7s!~+R!~#$tO1S7u!~+&u!~++v!~+'\O1S7w!~+&x!~+$vQ7xQ!~+9!~#$yO1S7!#b~%7!#G2/7{!w`;!#b~%7!#G2/7|!w`;!#b~%7!#G,/7}!w`;!#b~%7!$Ol/7~!w`;!#b~-8!$Oq/80!w`7!#b~07{Q7|O2Q7}O2Q7~O2Q80!~+MPO1S8!tG$!wY$8!$nA%83!~+&P!~++82Q83Q!~+9!#S>65bO1S84O1S85Q85O3S86O2S87O2S88O2S89O2S8:O2!t%'!~+$8:!~+,89!~+,88!#tj+87!#S>+86!#=2+85!~+O8!$l#%8!#G2/8!$Oy:8!$kz%8!#G2/8!$Oy:8!$ku%8!#G,/8!$Oy:8!$kp%8!$Oy/8!$Oy:8!$kk-8!$0W/8!$Oy68!$kf08;Q8<O2Q8=O2Q8>O2Q8?!~+RtO1S8@O1S8A!~+%8A!~+'8B!~+'wO1S8!$tt$S8DQ1>Q8BQ8DQ!~+9yO1S8EO1S8F!w`&!#G2/8G!w`;F!w`&!#G2/8H!w`;F!w`&!#G,/8I!w`;F!w`&!$Oj/8J!w`;F!w`/!$Oo/8K!w`7F!w`1GQ8HO2Q8IO2Q8JO2Q8K!~+MQO1S8LO2S8M!wY$L!~+&N!~+&Q!~+,MQ8NQ!~+?!#=21!~+$OO1S8PQ8PO3S8QO2S8RO2S8SO2S8TO2S8UO2!t%'!~+%U!~+-T!~+-S!~+-R!#S>+8Q!#=2+8P!~+PL!yJ&!#G2/8!$Ow:8L!yJ&!#G2/8!$Ow:8L!yJ&!#G,/8!$Ow:8L!yJ&!$Ow/8!$Ow:8L!yJ/!$0R/8!$Ow68L!yJ1VQ8WO2Q8XO2Q8YO2Q8Z!~+Q!~#%[O1S8\!~+&\!~++]!~+&8CO1S8^!~+&_!~+$]Q8_Q!~+8!~#%`O1S8a!w`&!#G2/8!%9t9Q8a!w`&!#G2/8c!w`;a!w`&!#G,/8d!w`;a!w`&!$o;/8e!w`;a!w`/!%:q/8f!w`7a!w`1bQ8cO2Q8dO2Q8eO2Q8f!~+MRO1S8!t{$h!wY$!$od$S8i!~+&R!~+,hQ8i!u21!#Kn$S8j!s7,2aO3S8kO2S8l!~A$!$w=33:Q!sF%mO2S8nO2S8oO2S8pO2!t2'fQ8lQ8pQ3^Q8jQ8k!$#d&!xP$qO3S8r!~&$4Q8o!$`%+8n!#tr+8m!#S`+8kQ3EQ8q!~FNg!t:&!#FA/8!$Ow:8g!yd&!$Ow/8!$Ow:8g!yd&!$/\/8!$Ow:8g!yd&!$/\/8!$Ow:8g!yd/!$/a/8!$Ow68g!yd1sQ8tO2Q8uO2Q8vO2Q8w!~FR!~A$xO1S8y!~F&y!~F+z!~F'^O1S8{!~F&|!~F$zQ8|Q!~F9!~A$}O1S8!#c@%9!#FA/90!w`;!#c@%9!$o4/91!w`;!#c@%92!sU02!w`;!#c@%9!$Oe/93!w`;!#c@-9!$Oj/94!w`7!#c@090Q91O2Q92O2Q93O2Q94!~FMSO1S95O2S96Q15Q9!$o\$S97!~F&S!~F+96Q97Q11Q!}w<!$#p1:O1O1S98Q98O3S99O2S9:O2S9;O2S9!t4$=O2!s~'!~:$9=Q!}y+9<!}y,9;!}y,9:!#SU+99!#=I+98!#=IN95!yG&!#Fr/9>!yG:95!yG&!#Fm/9?!yG:95!yG&!$PF/9@!yG:95!yG&!$PF/9A!yG:95!yG/!$PK/9B!yG695!yG1>Q9?O2Q9@O2Q9AO2Q9B!~%RxO1S9CO1S9D!~%%9D!~%'9E!~%'{O1S9!$fQ$S9GQ1>Q9EQ9GQ!~%9}O1S9HO1S9I!w`&!#Fr/9!$o^:9I!w`&!#Fm/9!$o^:9I!w`&!$o^/9!$o^:9I!w`&!$o^/9!$o^:9I!w`/!$P9/9!$o^69I!w`1JQ9KO2Q9LO2Q9MO2Q9N!~%MTO1S9OO2S9P!wY$O!~%&Q!~%&T!~%,PQ9QQ!~%9!#SU66K!~%%RQ9RO3S9SO2S9TO2S9UO2S9VO2S9WO2!s~'!~%%W!~%-V!~%-U!#td+9T!#SR+9S!#SR+9R!~%PO!yG&!#GF/9X!yG;O!yG&!#GF/9Y!yG;O!yG&!#GA/9Z!yG;O!yG&!$Pm/9[!yG;O!yG/!$Pr/9\!yG7O!yG1XQ9YO2Q9ZO2Q9[O2Q9\!~%Q!}|%]O1S9^!~%&^!~%+_!~%&9FO1S9`!~%&a!~%$_Q9aQ!~%8!}|%bO1S9!$+L%9!#GF/9d!w`;!$+L%9!#GF/9e!w`;!$+L%9!#GA/9!%[49!sU$!w`$!$pv/9g!w`;!$+L-9!$p{/9h!w`7!$+L09dQ9eO2Q9fO2Q9gO2Q9h!~%MUO1S9iO2S9j!wY$i!~%&k!~%&U!~%,jQ9kQ!~%?!#=+0!~%'lQ9lO3S9mO2S9nO2S9oO2S9pO2S9qO2!s~'!~%%q!~%-p!~%-o!~%-n!#SO+9m!#=+,l!~%Pi!yG&!#g~/9r!yG;i!yG&!#H^/9s!yG;i!yG&!#H^/9t!yG;i!yG&!#H^/9u!yG;i!yG/!#Hc/9v!yG7i!yG1rQ9sO2Q9tO2Q9uO2Q9v!~%R!}|$wO1S9x!~%&x!~%+y!~%'`O1S9z!~%&{!~%$yQ9{Q!~%9!}|$|O1S9}!w`&!#g~/9!%8l:9}!w`%:!#H^/:!%8l:9}!w`%:!#H^/:!%8l:9}!w`%:!#H^/:!%8l:9!$2R+2S:!#Hc/:!%8l69}!w`1~Q:0O2Q:1O2Q:2O2Q:3!~%MVO1S:4O2S:5Q15Q:4!~%%:6!~%&V!~%+:5Q:!}o$!~%/!$#g=6f!~%$:7Q:7O3S:8O2S:9O2S::O2S:;O2S:<O2!s~'!~%$:<!~%,:;!$_D+::!#t^+:9!#S&+:8!#=++:7!~%O:4!yG%:!#hR/:=!yG::4!yG&!#H^/:>!yG::4!yG&!#H^/:?!yG::4!yG&!#H^/:@!yG::4!yG/!#Hc/:A!yG6:4!yG0:=Q:>O2Q:?O2Q:@O2Q:A!~%RwO1S:BO1S:C!~%%:C!~%':D!~%'zO1S:!%:b$S:FQ1>Q:DQ:FQ!~%9|O1S:GO1S:!$MX%:!#hR/:I!w`;!$MX%:!#H^/:J!w`;!$MX%:!#H^/:K!w`;!$MX%:!#H^/:L!w`;!$MX-:!#Hc/:M!w`7!$MX0:IQ:JO2Q:KO2Q:LO2Q:M!~%MWO1S:NO2S:O!wY$N!~%&P!~%&W!~%,OQ:PQ!~%?!#=+1!~%&QQ:QO3S:RO2S:SO2S:TO2S:UO2S:VO2!s~'!~%%V!~%-U!~%-T!~%-S!#S2+:R!#=++:Q!~%P!%\m%:!#h~/:W!yG;!%\m%:!#H^/:X!yG;!%\m%:!#H^/:Y!yG;!%\m%:!#H^/:Z!yG;!%\m-:!#Hc/:[!yG7!%\m0:WQ:XO2Q:YO2Q:ZO2Q:[!~%Q!}|%\O1S:]!~%&]!~%+^!~%&:EO1S:_!~%&`!~%$^Q:`Q!~%8!}|%aO1S:b!w`&!#h~/:c!w`;b!w`&!#H^/:!%|D9!sU$!w`$!#H^/:e!w`;b!w`&!#H^/:f!w`;b!w`/!#Hc/:g!w`7b!w`1cQ:dO2Q:eO2Q:fO2Q:g!~%MXO1S:hO2S:i!wY$h!~%&j!~%&X!~%,iQ:jQ!~%9!#S267!%Z?$:kQ:kO3S:lO2S:mO2S:nO2S:oO2S:pO2!s~'!~%%p!~%-o!~%-n!#tX+:m!#S2+:l!#=+,k!~%Ph!yG&!$1^/:!%zK9!sU$!yG$!#H^/:!%zL9!sU$!yG$!#H^/:!%zM9!sU$!yG$!#H^/:!%zN9!wk$!yG,!#Hc/:!%zO5!t,$!yG/qQ:rO2Q:sO2Q:tO2Q:u!~%R!}|$vO1S:w!~%&w!~%+x!~%'_O1S:y!~%&z!~%$xQ:zQ!~%9!}|${O1S:|!w`&!$1^/:}!w`;|!w`&!#H^/:~!w`;|!w`%;!#H^/;0!w`;|!w`%;!#H^/;1!w`;|!w`-;!#Hc/;2!w`7|!w`1}Q:~O2Q;0O2Q;1O2Q;2!~%MYO1S;3O2S;4Q15Q;!&K+%;5!~%&Y!~%+;4Q;!{x$!~%<!#=+0!~%&;6Q;6O3S;7O2S;8O2S;9O2S;:O2S;;O2!s~'!~%$;;!~%,;:!~%,;9!~%,;8!#S2+;7!#=++;6!~%O;3!yG%;!$22/;<!yG:;3!yG%;!#H^/;=!yG:;3!yG&!#H^/;>!yG:;3!yG&!#H^/;?!yG:;!&5V-;!#Hc/;@!yG6;3!yG0;<Q;=O2Q;>O2Q;?O2Q;@!~%RvO1S;AO1S;B!~%%;B!~%';C!~%'yO1S;!%g3$S;EQ1>Q;CQ;EQ!~%9{O1S;FO1S;G!w`&!$22/;H!w`;G!w`&!#H^/;I!w`;G!w`&!#H^/;J!w`;G!w`&!#H^/;K!w`;G!w`/!#Hc/;L!w`7G!w`1HQ;IO2Q;JO2Q;KO2Q;L!~%MZO1S;MO2S;N!wY$M!~%&O!~%&Z!~%,NQ;OQ!~%+!%#~7!to%!#=+%M!~%%PQ;PO3S;QO2S;RO2S;SO2S;TO2S;UO2!s~'!~%%U!~%&60Q;T!$^v+;S!#t;+;R!#S2+;Q!#=++;!$2^O;M!yG&!$2^/;!$2^:;M!yG&!#H^/;!$2^:;M!yG&!#H^/;!$2^:;M!yG&!#H^/;!$2^:;M!yG/!#Hc/;!$2^6;M!yG1VQ;WO2Q;XO2Q;YO2Q;!$2^Q!}|%[O1S;!$2^%;!$2^';!$2^&;DO1S;!$2^%;_!~%$]Q;!$2^9!}|%`O1S;!$2^%;!$2^/;!$2^:;!$2^%;!#H^/;!$2^:;!$2^%;!#H^/;!$2^:;!$2^%;!#H^/;!$2^:;!$2^-;!#Hc/;!$2^6;!$2^0;bQ;cO2Q;dO2Q;eO2Q;!$2^M!wV$!t{$h!wY$!$2^%;!$2^&[!~%,hQ;iQ!~%?!#=+1!~%&jQ;jO3S;kO2S;lO2S;mO2S;nO2S;oO2!s~'!~%%o!~%-n!~%-m!~%-l!#S2+;k!#=+,j!~%P!$2A%;!$S>/;p!yG;!$2A%;!#H^/;q!yG;!$2A%;!#H^/;r!yG;!$2A%;!#H^/;s!yG;!$2A-;!#Hc/;t!yG7!$2A0;pQ;qO2Q;rO2Q;sO2Q;t!~%R!yL$uO1S;v!~%&v!~%+w!~%'^O1S;x!~%&y!~%$wQ;yQ!~%9!}|$zO1S;{!w`&!$S>/;|!w`;{!w`&!#H^/;}!w`;{!w`&!#H^/;~!w`;{!w`%<!#H^/<0!w`;!&By+2S<!#Hc/<1!w`7{!w`1|Q;}O2Q;~O2Q<0O2Q<1!~%M\O1S<2O2S<3Q15Q<!&Vk%<4!~%&\!~%+<3Q<4Q!~%9!#S27h!~%$<5Q<5O3S<6O2S<7O2S<8O2S<9O2S<:O2!s~'!~%$<:!~%,<9!~%,<8!#t;+<!$Sj,<!$Sj,<!$SjO<!&NW%<!$Sj/<!$Sj:<!&NX%<!#H^/<!$Sj:<!&NY%<!#H^/<!$Sj:<!&NZ%<!#H^/<!$Sj:<!&N[-<!#Hc/<!$Sj6<!&N\0<;Q<<O2Q<=O2Q<>O2Q<!$SjQ!}|$<@O1S<!$Sj%<!$Sj'<!$Sj&;xO1S<!$Sj%<DQ1>Q<BQ<!$Sj9!}|$<EO1S<!$Sj%<!$Sj/<!$Sj:<!$Sj%<!#H^/<!$Sj:<!$Sj%<!#H^/<!$Sj:<!$Sj%<!#H^/<!$Sj:<!$Sj-<!#Hc/<!$Sj6<!$Sj0<GQ<HO2Q<IO2Q<JO2Q<!$SjM]O1S<LO2S<M!wY$!$Sj%<!$Sj&]!~%,MQ<NQ!~%?!#=+1!~%&OQ<OO3S<PO2S<QO2S<RO2S<SO2S<TO2!s~'!~%%T!~%-S!~%-R!~%-Q!#S2+<P!#=++<O!~%P!$Sg%<!$tJ/<U!yG;!$Sg%<!#H^/<V!yG;!$Sg%<!#H^/<W!yG;!$Sg%<!#H^/<X!yG;!$Sg-<!#Hc/<Y!yG7!$Sg0<UQ<VO2Q<WO2Q<XO2Q<Y!~%Q!}|%ZO1S<[!~%&[!~%+\!~%&<CO1S<!yV%S<^!~%$\Q<^Q!~%8!}|%_O1S<`!w`&!$tJ/<!&DX:<`!w`&!#H^/<!&DX:<`!w`&!#H^/<!&DX:<`!w`&!#H^/<!&DX:<`!w`/!#Hc/<!&DX6<`!w`1aQ<bO2Q<cO2Q<dO2Q<e!~%M^O1S<fO2S<g!wY$f!~%&h!~%&^!~%,gQ<hQ!~%2!$#>=84!~%%iQ<iO3S<jO2S<kO2S<lO2S<mO2S<nO2!s~'!~%%n!~%-!$tv,<!$tv,<!$tv':Q<j!#=+,!$tvO<f!yG&!$tv/<!$tv:<f!yG&!#H^/<!$tv:<f!yG&!#H^/<!$tv:<f!yG&!#H^/<!$tv:<f!yG/!#Hc/<!$tv6<f!yG1oQ<pO2Q<qO2Q<rO2Q<!$tvQ!}|%tO1S<!$tv%<!$tv'<!$tv&<]O1S<!$tv%<x!~%$vQ<!$tv9!}|%yO1S<!$tv%<!$tv/<!$tv:<!$tv%<!#H^/<!$tv:<!$tv%<!#H^/<!$tv:<!$tv%<!#H^/<!$tv:<!$tv-=!#Hc/=!$tv6<!$tv0<{Q<|O2Q<}O2Q<~O2Q=!$tvM_O1S=!tG$!wY$=!$tv%=3!~%&_!~%+=2Q=3Q!~%?!#=+0!~%&=4Q=4O3S=5O2S=6O2S=7O2S=8O2S=9O2!s~'!~%$=9!~%,=8!~%,=7!~%,=6!#S2+=5!#=++=4!~%O=!$ts%=!%=V/=:!yG:=!$ts%=!#H^/=;!yG:=!$ts%=!#H^/=<!yG:=!$ts%=!#H^/==!yG:=!$ts-=!#Hc/=>!yG6=!$ts0=:Q=;O2Q=<O2Q==O2Q=>!~%RtO1S=?O1S=@!~%%=@!~%'=A!~%'wO1S=B!~%%=CQ1>Q=AQ=CQ!~%9yO1S=DO1S=E!w`&!%=V/=!&fV:=E!w`&!#H^/=!&fQ:=E!w`&!#H^/=!&fL:=E!w`&!#H^/=!&fG:=E!w`/!#Hc/=!&fB6=E!w`1FQ=GO2Q=HO2Q=IO2Q=J!~%M`O1S=KO2S=L!wY$!&f:$S=M!~%&`!~%,LQ=MQ!~%9!#S268O!~%%NQ=NO3S=OO2S=PO2S=QO2S=RO2S=SO2!s~'!~%%S!~%-!%>&,=!%>&'wQ=P!#S2+=!%>&,=!%>&O=K!yG&!%>&/=!%>&:=K!yG&!#H^/=!%>&:=K!yG&!#H^/=!%>&:=K!yG&!#H^/=!%>&:=K!yG/!#Hc/=!%>&6=K!yG1TQ=UO2Q=VO2Q=WO2Q=!%>&Q!}|%YO1S=!%>&%=!%>&'=!%>&&=BO1S=!%>&%=]!~%$[Q=!%>&9!}|%^O1S=!%>&%=!%>&/=!%>&:=!%>&%=!#H^/=!%>&:=!%>&%=!#H^/=!%>&:=!%>&%=!#H^/=!%>&:=!%>&-=!#Hc/=!%>&6=!%>&0=`Q=aO2Q=bO2Q=cO2Q=!%>&MaO1S=!uR$f!wY$!%>&%=!%>&&a!~%,fQ=gQ!~%?!#=+1!~%&hQ=hO3S=iO2S=jO2S=kO2S=lO2S=mO2!s~'!~%%m!~%-l!~%-k!~%-j!#S2+=i!#=+,h!~%P!%>#%=!%^b/=n!yG;!%>#%=!#H^/=o!yG;!%>#%=!#H^/=p!yG;!%>#%=!#H^/=q!yG;!%>#-=!#Hc/=r!yG7!%>#0=nQ=oO2Q=pO2Q=qO2Q=r!~%RY!xI%!%_6%=!%_6&!}{'\!&s/&1!&kh9!}j%tO1S=u!wN&!$Ua/=v!wN&S=w!ut4u!wQ&!&#P/=!',K&S=y!sX7!wT$!%_\/=z!wT&S={!sX7!wW$!#I+/=!%_0&S=}!sX6!wZ-!#H]/=~!wZ/S>!'&+&=u!w]1vQ=xO2Q=zO2Q=|O2Q=~O2S>1O3S>2O2S>!sd$4O2S>5O2S>6!y0%!v@%!ul%!u@%!tl%!t6+!t3/!s%w!'0?3>!'9C->8!s3/9!s3/!&c{->;!s3/<!s3/=!s3/!&B|->?!s3/!&^K->A!s3/!%yz->C!s3/!%Y&->!#B0->!#cF->!$+\->!$Mr->!$o0->!%ST->!#<]->!#]s->!$#1->!$HG->!$i]->P!s3/Q!s3/R!s3/S!s3/!&w{->!&\r->VQ!y_%WO2S>XO2S>YO2S>ZO2S>[O2g00VDS>\Q=wQ>6!s+$[g00VmS>]Q=w!y{$qp-0Q=wO2O3Q>\Q=yQ>5!s+$ZQ>]Q=y!zB$!sK%y!sK+{Q>4!s+$Y!sK${!za$!sK%{!sK+}Q>3!s+$X!sK$}!{$$!sK%}!sK'>0Q>2!s+$WQ>]!s/$0!sK&>0!sK$!'cL7pB!'cG0pQ=uQ>VQ!'bTNtQ=t!sZ-!s]+B!s]+Q2jf!#SG+!'bu&>^g00WSS>_Q=^Q>U!sg<>^Q>_Q=DQ>T!sJB<yQ>S!sJC_Q>R!sJCEQ>Q!sJB;zQ>P!sJC`Q>O!sJCFQ>N!sJB:{Q>M!sJCaQ>L!sJCGQ>K!sJB9|Q>J!sJCbQ>I!sJCHQ>H!sJB8}Q>G!sJC`Q>F!sJCEQ>E!sJB7yQ>D!sJC^Q>C!sJCCQ>B!sJB6wQ>A!sJC\Q>@!sJCAQ>?!sJB5sQ>>!sJCXQ>=!sJC=Q><!sJB4qQ>;!sJCTQ>:!sJC9Q>9!sJB3kQ>8!sJB!'-I$Q>7!sNAf2!#<t'q!sD$!s3$O2O<S>`O<!s$aQ>1Q>!t$'>!s|$O6!s$'g00X7S>aQ1AQ=t!#C|%5Q>V!#Jf$>b!'`R4Q2ZQ=t!u/$!s%~!uz'1S>cO1S>dO1S>eO1S>fO1S>gO1S>hO1S>iO1S>jO1S>kO1S>lO1S>mO1S>nO1S>oO1S>pO1S>qO1S>rO1S>sO1S>tO1S>uO1S>vO1S>wO1S>xO1S>yO1S>zO1S>{O1S>|O1S>}O1S>~O1S?0O1S?1O1S?!wt$!xk@=^Q?2!sJCDQ?!snC<yQ?0!sJC_Q>~!sJCEQ>}!sJB;zQ>|!sJC`Q>{!sJCFQ>z!sJB:{Q>y!sJCaQ>x!sJCGQ>w!sJB9|Q>v!sJCbQ>u!sJCHQ>t!sJB8}Q>s!sJC`Q>r!sJCEQ>q!sJB7yQ>p!sJC^Q>o!sJCCQ>n!sJB6wQ>m!sJC\Q>l!sJCAQ>k!sJB5sQ>j!sJCXQ>i!sJC=Q>h!sJB4qQ>g!sJCTQ>f!sJC9Q>e!sJB3kQ>d!sJB!#9'&cQ!#8Kb!'ph%2[O<f0O4Q>bQ>a!#Ud2!s%~Bf3O1O1S?3O1S?4O1S?5O1S?6O1S?7O1S?8O1S?9O1S?:O1S?;O1S?<O1S?=O1S?>O1S??O1S?@O1S?AO1S?BO1S?CO1S?DO1S?EO1S?FO1S?GO1S?HO1S?IO1S?JO1S?KO1S?LO1S?MO1S?NO1S?OO1S?PO1S?QO1S?RO2S?SQ15Q?R!#;;$?TO!#_L,!#SXU!s%P!'d~$!#KC+!s0~!s0~!s0~!s0HS?UO2!x3$U!#hc&?VQ>\Q?SQ?T!{V'!#O{+>^!s%~!#@L$!{a&WO1S?XO1S?YO1S?ZO1S?[O1S?\O1S?]O1S?^O1S?_O1S?`O1S?aO1S?bO1S?cO1S?dO1S?eO1S?fO1S?gO1S?hO1S?iO1S?jO1S?kO1S?lO1S?mO1S?nO1S?oO1S?pO1S?qO1S?rO1S?sO1S?tO1S?uO1S?vO1S?!$lS%?!$lS$!#T4,2!#SK/2!s='nQ12!'v,$O!'~u$!#S5%!w#$3Q3@Q?R!st$s!#57,!#TPC?QQ?!#=6B?PQ?!#=6B?OQ?!#=6B?NQ?!#=6B?MQ?!#=6B?LQ?!#=6B?KQ?!#=6B?JQ?!#=6B?IQ?!#=6B?HQ?!#=6B?GQ?!#=6B?FQ?!#=6B?EQ?!#=6B?DQ?!#=6B?CQ?!#=6B?BQ?!#=6B?AQ?!#=6B?@Q?!#=6B??Q?!#=6B?>Q?c!sJC=Q?b!sJC<Q?a!sJC;Q?`!sJC:Q?_!sJC9Q?^!sJC8Q?]!sJC7Q?\!sJC6Q?[!sJC5Q?Z!sJC4Q?Y!sJC3Q?X!sJB!#?m$Q?W!sNA!+'<$3!#T3-3O!#S5$!s$bS?xO<!#6X,5!#5S/5!s='nQ15!#6X7!#6O$?xQ1<!#CU&O6f2O4Q?Vg00X^f4O1Q2v!#@C~!#@C35!#@C~!#@C~!#@C~!#@CR!%lR%?!%lR$!#vk8!s%~Bf6O1!s$cS?!$AI%?!$AI/?!$AI:?!$AI%?!#wC/?!$AI:?!$AI%?!$AI/?!$AI:?!$AI%?!#wj/?!$AI:?!$AI-@!$AI/@!$AI6!|:V!s%P1@f6!|g~!|g~!|g~!|gT!vq0?{Q?|O2Q?}O2Q?~O2Q@!$F51f!#65~!#6517!xL~!xL~!xL~!xLTO2Q15Q!wEV!s%P1@f8!}@~!}@~!}@~!}@U1<O2!+I$%!+Mk%!+Mi+;!s<$!s+%!+ZL$f1Q!+Zg$1O2O4f1!s>'O4!+N<C!+V7EKQ10Q5GO2S@1!+L/3!s}Ug00YCS@2Q10Q!s+~!s+~!s+$1!+O@&!wz'S@3O3Q!s'~!s'c!+P[-!x/,!+S883O6!+P~I!+YS'4!#3e~!#3e%f!#3`~!#3`~!#3`~!#3`Tf!+]^:8f0!#Gt~!#Gt9:!#GTD!s$CS@!%g9%@!'\g/@5!#Gt9@!%g9%@!'\g/@6!#Gt9@!%g9%@!'==/@7!#Gt9@!%g9%@!'==/@8!#Gt9@!%g9-@!&u6/@!$>9+!#Gt~!#Gt3:!#Gt~!#Gt~!#Gt~!#Gt]@5Q@6O2Q@7O2Q@8O2Q@9!#Gt0!w<&f5f7O4!+^i,!$NL'!+^i$11100001!+g@-B4cstr!sZ$Bi2C3Hm!+^~$Ci2D3Hk!s3%D!$OD%!$Kf%!s+$0f0O1i2E1nn0112E0102011112E!t>%!sX9!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS7f9f0f8O!+r1$!+p<+!#8Q3!sF%!t%&!sL6!sO%i2F1EpB212F!tZ-@o").
Qed.

(* [comment removed for export] *)
