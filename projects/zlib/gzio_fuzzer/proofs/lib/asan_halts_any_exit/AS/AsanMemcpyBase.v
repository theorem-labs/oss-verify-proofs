(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanMemcpyBase.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 14 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare StoreOk WalkTac MmapSim RefMemcpyLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanMemcpyBase () := KReplay.lz_vm "##EMI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3K!uO72ex01!ui29Datatypes3nat!v0:2eq!v/>6of_natC!s`2Peano!ui0!t?72!sEA!vk=6to_natK!x0<1C4!sa&9micromega;ZifyClasses;rew_iff_rev!t4<3max!snB5mkrelC!tV78!t,%fl!wU:q!tsD5mkapp!sK68ZifyInst@!wD%_!v,%_eq!uB<8max_spec!xR9or00!wS<4list02I!tW5:ZM!u/,!t?$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!}i@3!u\N1!v|B!}Q=!sF%!vp76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L1!zJ>5PExpr!{>F3Op2!z%?!vc$1!smI3!t_E!t8=6option02!x^<8B!up&!sH6!|S-CZ!sT$Checker_sou!y;?bool!#4w>!sF$1!t@A=!t@0!sR6!|'&4find!#6n24Znat5Nat2Z6inj_lt!w3I5!#<i9x!#<i=4la!tO5!#:[+add!#:68eq_ind_r!sD87and_indK!#8u:1!s@<!#@'G!#;:B9and_morph!sOB6eq_iff!wG>8inj_succ!spB7!#>J%!sq>9is_nonneg!{{E3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Abbreviation ASEGS := Tgt_gzio_fuzzer_asan.M.loaded_segments.

Record mcH (mem0 : word -> option byte) (dst src : word) (n : Z) (bs : list byte) : Prop := MCH {
  Hn : (0 <= n < 2 ^ 64)%Z;
  Hlen : length bs = Z.to_nat n;
  Hsrc : rdn ASEGS mem0 src (length bs) = Some bs;
  Hdst : store_ok ASEGS mem0 dst (length bs) = true;
  Hdisj : (bv_unsigned dst + n <= bv_unsigned src \/ bv_unsigned src + n <= bv_unsigned dst)%Z;
  Hnws : (bv_unsigned src + n < 2 ^ 64)%Z;
  Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z }.

Section MC.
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

  Definition memk (k : Z) : word -> option byte := wbytes mem0 dst (firstn (Z.to_nat k) bs).

  Definition sb_ (j : Z) (m : nat) : list byte := sub bs (Z.to_nat j) m.

  Definition b_ (j : Z) : byte := nth (Z.to_nat j) bs (Z_to_bv 8 0).

  Lemma lenZ : Z.of_nat (length bs) = n.
  Proof. rewrite Hlen. lia. Qed.

  Lemma memk_n : memk n = wbytes mem0 dst bs.
  Proof. unfold memk. rewrite <- Hlen, firstn_all. reflexivity. Qed.

  Lemma sb_len : forall j m, (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z -> length (sb_ j m) = m.
  Proof. intros j m Hj Hm. unfold sb_. apply sub_length. rewrite Hlen. lia. Qed.

  Lemma rd_src : forall k j m,
      (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z ->
      rdn ASEGS (memk k) (at_ src j) m = Some (sb_ j m).
  Proof.
    intros k j m Hk Hj Hm. unfold memk, sb_.
    pose proof (u64_range src). pose proof (u64_range dst).
    destruct m as [|m'].
    { cbn. unfold sub. cbn. reflexivity. }
    rewrite rdn_wbytes_out.
    - replace (at_ src j) with (at_ src (Z.of_nat (Z.to_nat j))) by (f_equal; lia).
      apply (rdn_sub ASEGS mem0 (length bs)); [exact Hsrc | rewrite Hlen; lia].
    - rewrite length_firstn, Hlen, at_u; lia.
    - rewrite at_u; lia.
    - rewrite length_firstn, Hlen. lia.
  Qed.

  Lemma rd_src1 : forall k j,
      (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 1 <= n)%Z ->
      rdn ASEGS (memk k) (at_ src j) 1 = Some [b_ j].
  Proof.
    intros k j Hk Hj H1. rewrite (rd_src k j 1) by lia. unfold sb_, b_.
    rewrite sub_nth; [reflexivity | rewrite Hlen; lia].
  Qed.

  Lemma wr_dst : forall k j m,
      (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z ->
      store_ok ASEGS (memk k) (at_ dst j) m = true.
  Proof.
    intros k j m Hj Hm. unfold memk.
    apply (store_ok_at ASEGS mem0 dst (length bs)); try assumption; rewrite ?lenZ; lia.
  Qed.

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

  Lemma mc_lbu : forall regs pc rom w rd rs (imm : bv 12) k j0 j,
    fetch_word ASEGS pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
    getr regs rs = at_ src j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 1 <= n)%Z ->
    RiscvSemantics.step ASEGS (mkst regs pc (memk k) rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (LBv (b_ j))) (v_addi pc 4) (memk k) rom).
  Proof.
    intros regs pc rom w rd rs imm k j0 j Hf He Hd Hrs Hj Hk Hj0 Hj1.
    eapply step_lbu; [exact Hf | exact He | exact Hd |].
    rewrite Hrs, at_addi, Hj. apply rd_src1; lia.
  Qed.

  Lemma mc_lw : forall regs pc rom w rd rs (imm : bv 12) k j0 j,
    fetch_word ASEGS pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) ->
    getr regs rs = at_ src j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 4 <= n)%Z ->
    RiscvSemantics.step ASEGS (mkst regs pc (memk k) rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (LWv (sb_ j 4))) (v_addi pc 4) (memk k) rom).
  Proof.
    intros regs pc rom w rd rs imm k j0 j Hf He Hd Hrs Hj Hk Hj0 Hj4.
    eapply step_lw; [exact Hf | exact He | exact Hd | |].
    - rewrite Hrs, at_addi, Hj. apply (rd_src k j 4); lia.
    - symmetry. apply u_lez4. apply sb_len; lia.
  Qed.

  Lemma mc_sb : forall regs pc rom w rs1 rs2 (imm : bv 12) k k0 (v : word),
    fetch_word ASEGS pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
    getr regs rs1 = at_ dst k0 -> (k0 + bv_signed imm = k)%Z ->
    getr regs rs2 = v -> Z_to_bv 8 (bv_unsigned v) = b_ k ->
    (0 <= k)%Z -> (k + 1 <= n)%Z ->
    RiscvSemantics.step ASEGS (mkst regs pc (memk k) rom) =
    MachineOk (mkst regs (v_addi pc 4) (memk (k + 1)) rom).
  Proof.
    intros regs pc rom w rs1 rs2 imm k k0 v Hf He Hd Hrs1 Hk Hrs2 Hb Hk0 Hk1.
    rewrite <- (memk_extend1 k (b_ k)) by (lia || reflexivity).
    eapply MmapSim.step_sb_at; [exact Hf | exact He | exact Hd | | exact Hrs2 | exact Hb |].
    - rewrite Hrs1, at_addi, Hk. reflexivity.
    - apply wr_dst; lia.
  Qed.

  Lemma mc_sw : forall regs pc rom w rs1 rs2 (imm : bv 12) k k0 (v : word),
    fetch_word ASEGS pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Store SZ4 rs1 rs2 imm, 4%Z) ->
    getr regs rs1 = at_ dst k0 -> (k0 + bv_signed imm = k)%Z ->
    getr regs rs2 = v -> word_to_le_bytes 4 v = sb_ k 4 ->
    (0 <= k)%Z -> (k + 4 <= n)%Z ->
    RiscvSemantics.step ASEGS (mkst regs pc (memk k) rom) =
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

  Lemma sw_val_plain : forall k, (0 <= k)%Z -> (k + 4 <= n)%Z ->
    word_to_le_bytes 4 (LWv (sb_ k 4)) = sb_ k 4.
  Proof. intros k Hk H4. apply sw_bytes_LWv. apply sb_len; lia. Qed.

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

Ltac rwH :=
  repeat match goal with
         | H : getr ?rg ?i = _ |- context [getr ?rg ?i] => rewrite !H
         end.

Ltac unorm :=
  repeat match goal with
         | |- context [bv_unsigned (Z_to_bv 64 ?z)] =>
             lazymatch z with context [Z_to_bv 64 _] => fail | _ => rewrite (u_Z2bv z) by lia end
         end.

Ltac mnorm := gres; imm_norm; rewrite ?v_addi_0; rwH; rewrite ?at_addi; vals_lit.

Ltac cond_lia :=
  rwH; unfold c_ltu, c_eq, bv_ltu, bv_eqb; imm_norm; unorm;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq ]; lia.

Lemma u_andi : forall (x : word) imm, (0 <= imm < 2 ^ 64)%Z ->
  bv_unsigned (v_andi x imm) = Z.land (bv_unsigned x) imm.
Proof.
  intros x imm Hi. unfold v_andi. rewrite Z_to_bv_unsigned.
  replace (bv_wrap 64 imm) with imm by (symmetry; apply bv_wrap_small; change (bv_modulus 64) with (2^64)%Z; lia).
  apply bv_wrap_small. change (bv_modulus 64) with (2^64)%Z. apply Z_land_range; [apply u64_range|lia].
Qed.

Lemma land_3 : forall a, (0 <= a)%Z -> Z.land a 3 = (a mod 4)%Z.
Proof. intros a Ha. change 3%Z with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma bits_lt32 : forall m, (0 <= m < 32)%Z ->
  (Z.land m 16 = 0 \/ Z.land m 16 = 16)%Z /\ (Z.land m 8 = 0 \/ Z.land m 8 = 8)%Z /\
  (Z.land m 4 = 0 \/ Z.land m 4 = 4)%Z /\ (Z.land m 2 = 0 \/ Z.land m 2 = 2)%Z /\
  (Z.land m 1 = 0 \/ Z.land m 1 = 1)%Z /\
  (m = Z.land m 16 + Z.land m 8 + Z.land m 4 + Z.land m 2 + Z.land m 1)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanMemcpyBase ()) [] "#+yZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q!s%-g003BS18O1O1S19O1S1:O1S1;!s7%<O2O2S1=g003gg004AS1>Q1>Q!tE$4`S1?Q10f2g005:S1@f0O1O3g005ZS1A!tI$62S1BQ!s%~Bg006QS1C!u%%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO2S1cO2i201kpB0120S1dg0070S1ef1O1g007PS1fQ!vq%1Q1@Q!s@%O1S1gO3S1hQ1A!s:&Q!sx%ig007kS1jQ1h!s_'g008VS1kQ13f1O2S1l!wX$93S1mQ10!s%$?Q10O1Q10f0i211x!t`$1!s>-Q!yv$9XS1n!s~'f0O3S1oO1i221y!sX$2!s^%S1pf1!tG$:6S1q!sT$O2S1rQ1gQ1lg00:PS1s!yN$0!s%'@!s%$0f0!tJ'!s1->Q!sl$Q!yg&!t5+t!ut+lQ1s!sH$!sy+e!sh0@!s:$!uz$0!sf'g00;5f1f1Q1rO<S1uO<O<g00;b!vI+vg00<DS1wQ11Q15!s>&!ux%Q1lf1O3O2!sB$2f1Q13!sB-Q13O3!|=%x!tH&!s3$yQ10p-0p-0!vu+<^S1zg00=>S1{g00=jS1|g00>VS1}!sI%??S1~!sW$EO2Q!s<+h!s-%@Q!s-%A2Q!}q$2Q!sS&DO2S20O3!s6'CO2S21O3S22!xs$APS2!u'$zQ1{Q1|!t$%Q20!s/&!s]&BQ!|\$2Q21O3O3Q23O2S24!s],22!s:$g00B<S25Q1{O!sP$!t3$B\S26!s9$g00C<S27!t|%CZS28Q10f2O2!yD$D8S29!z0$O4S2:g00DVS2;!s8$g00E4S2<g00EXS2=!s;'FCS2>g00FbS2?Q2?g00GBS2@g00GbS2AQ!sQ&Q2>Q!sG$Q!sB$HFS2B!sB;jS2C!sB7f4O6S2Dg00INS2E!se:J2S2F!uX%J]S2G!v`$7!w_&S2Hg00K@S2IQ!sA&8O2S2JO4g00KgS2KO7O7Q!tk9Q!tC9Q!t>$Q2Jg00LGS2Lg00LnS2M!t-$!wr$NO4Q2KO7!shBHQ2IQ!sS+O7O7g00MQS2OQ2?O1Q2<!sd9!t|WNQ2LQ2J!tg+!w995O6S2PO7Q!tQ+!uyA!u7$H!s{&S2QO8O8g00N3!s\,@O2S2Rg00NUf0f2Q1qg00OGS2Sg00OgS2T!}}%!s6$PGf!z_$Q2TO3dg00Q3!vt%!~Z$4S2Ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#4@$7i284__p!sB%8i294__p!sB%9!#3:-Q1wQ11f2Q1o!#4,'0!#4,,!#4:$3O2!sD'!#4g%f4!sH+2f3O3pB1000!s++126!s+$7!s+$8!s+$9f0Q15f4Q1<O2!#5Y%4O2S2Vf1f4!sm$6i2:7__arith!uZ$:i2;2z0!s2$;i2<2H!s2%<O4Q1jQ1i!sn$l!sy&m!#7[&AQ1@Q15g00QRS2W!#8&-uQ1bQ1<!#8U&<O2S2XO<Q1vQ1xQ!#6R,!vA-zQ1{Q24Q!#4='Q!#44%Q2:Q!#3\%!{7<A!{NPDQ2Q!}k>P!zsH!}+/Q!}#Z!|R96O6!~VCg00R4S2YQ!#3;%!w$$Z!t`+!}4MYQ!s],8O8Q2RQ2U!|%%!{u%!{l%!{d%!{\%!{T%!{L%i2=4__p3!s4$=!xB4!{]'!{%$0!#<m'f3!s9'!{^/f5Q15f2!uC&[O2Q2[!{XG!s+$=f0!|F&!|B$2f4!|n%2Vf4f1!{^$7!{S%!{M%!{G'O4O4g00R[S2\!{?$dO2Q!s1&>!}C$!tw$3!#@Z&3Q1c!#?w%0!sE$w!sH%g00S5S2]f3Q16Q1;O1S2^O2S2_!uY$!#?M%2_Q2^!#?j'!sa&Q!s\+:O1S2`O2S2a!s\0aQ2`!s\=9O1S2bO2S2c!s\0cQ2b!s\=!#;$%1S2dO2S2e!sa0eQ2d!sa=!#;`%f!sY0f!sA+!#5,+3g00SSS2gQ!s%,_Q2aO2Q2cO2Q2eO2Q2fO2!xr%!s$%f0!w@05!w@1!s?,6Q1@f1!s?%Af!#Gx%2h!u%37Q!wN%i!t|0i!wN:7Q!wF%j!sT0j!wF:7Q!w>%k!sT0k!w>:7Q!w1%l!sT0l!w1:7!w1/m!sY0m!w167Q!w+0iQ2jO2Q2kO2Q2lO2Q2m!w+5!s_$8Q1@f3!#O]%T!#IR%f4!#Jd%=Q1Af6!vz$!to32!vw&n!tj0n!vw:2!vw&o!sT0o!vw:2!vw&p!sT0p!vw:2!vw&q!sT0q!vw:2!vw/r!sY0r!vw62!vw1nQ2oO2Q2pO2Q2qO2Q2r!vw1!#4Z$i2>2HmpB112>i2?1mpB012?!tZ$2Q13!w&&O2S2sQ15!w9+<!#5b$Af5!w:&>!sY00!#JK$!{z'!sV'!{\4Q1@f2O1!wh&t!u[0t!wh9!sY+!wm$u!sY0u!wm9!sY+!wr$v!sY0v!wr9!sY+!ww$w!sY0w!ww9!sY'!w|-x!s^0x!w|5!t5+!x%/tQ2uO2Q2vO2Q2wO2Q2x!x%1i2@2Hk!w{$@!x%%f6!wE/!#Ml%S2y!wI%!s6$!#:M%z!w}$Q1C!w~$g00TNS2{Q2yQ2z!uG013!u3$S2|!s7,2^O3S2}O2S2~!sS&!sE0`O3S30O2S31!sE7bO3S32O2S33!sE7dO3S34O2S35!sE6!vZ+S36O2S37Q2|O2S38O2S39O2S3:O2S3;O2!uC'fQ2~Q3;g00TkS3<Q2|Q2}!#Cq&3O2S3=O3S3>Q1fQ31Q3:Q!sK%30Q!s@%?!s@$3Q39!s@'2!s@&@!s@$5Q38!s@'4!s@&A!s@$7!s:$!s@%6!s@&BQ3=!#=^$O4O4!|v$<i2A1H!s1$Af1O5!yh5!x%%!|,$3C!yd/3C!|,<!sZ&`O2S3D!sZ0D!|-<!sZ&bO2S3E!sZ0E!|/<!sZ&dO2S3F!sZ0F!|0<!zI&!|1+3G!s_0G!|18!t7&!|2-3CQ3DO2Q3EO2Q3FO2Q3G!|21d!vt$@!s+$>!#4M1Q1Bf0O1O1S3H!#4U$3H!#4Q%S3I!|,$B!#^;+3JQ1>Q3IQ3J!uF7Bf2!sq%K!wm&L!uH0L!wm:3K!wh&M!sU0M!wh:3K!wc&N!sU0N!wc:3K!w^&O!sU0O!w^:3K!wY/P!sZ0P!wY63K!wT1LQ3MO2Q3NO2Q3OO2Q3P!#9c3!#4Z+2!wR2!#4]$1S3QO2S3R!wV$Q!#4]$3S!#4]%!sK%!#9b$2{Q3RQ3SQ11Q!#46$!#3u$!#3\$3!|T1!u3&!#4z$3T!s<3!#3[+UO2S3VQ!s-%WO2S3XO2S3YO2S3ZO2!tA'!#3[$ZQ!#3=+YQ!#3/+XQ!~y,WQ!~k&VQ3Ug00UES3[Q3TQ3U!#43&!w:,\O3S3]Q3\!#3$2!~{=3Q!z/&^!wv0^!z/;Q!z/&!#I_/3_!z/;Q!z/&`!sU0`!z/;Q!z/&!#J//3a!z/;Q!us/b!sZ0b!z/7Q!z/1^Q3_O2Q3`O2Q3aO2Q3b!~]P!~`-cO1S3d!~e&d!~e+e!z5'B!#j9%3f!~m&g!~m$eQ3gQ!~m7!~p-hO1S3i!wl&!#Hx/3j!wl;i!wl&!#Hy/3k!wl;i!wl&!#Hz/3l!wl;i!wl&!#Hv/3m!wl;i!wl/!#Gf/3n!wl7i!wl1jQ3kO2Q3lO2Q3mO2Q3n!~uMDO1S3oO2S3p!wa$o!~p&q!~p&D!~k,pQ3qQ!~k8!uD,d!~`&r!s7,!#?W$sO2S3t!sY$7Q!s4%uO2S3vO2S3wO2S3xO2!t2'!~\%x!~\-w!~\-v!~\'tQ3uQ3[Q3rQ3s!~K&!w?%yO3S3z!#>b%3sQ3BQ3y!~RNo!yd&{!wS0{!yd;o!yd&|!sU0|!yd;o!yd&}!sU0}!yd;o!uK&~!sU0~!yd;o!yd-40!sZ/40!yd7o!yd1{Q3|O2Q3}O2Q3~O2Q40!~RQ!~I$41O1S42!~N%42!~N'43!~N&3fO1S44!~J%45Q1>Q43Q4!#By7BQ!~A$46O1S4!#Tn%48!uO08!w`:4!#To%49!sU09!w`:4!#Tp%4:!sU0:!w`:4!#Tq%4;!sU0;!w`:4!#Tr-4<!sZ0<!w`64!#Ts048Q49O2Q4:O2Q4;O2Q4<!~FMEO1S4=O2S4>!wY$=!~F%4?!~F&E!~F+4>Q4?Q!#>38!}w%V!to&16g00U_S4@!u1%1S4AQ4AO3S4BO2S4CO2S4DO2S4EO2S4FO2!t''!~?$4F!~?,4E!~?,4D!~?,4CQ!}~&VQ4BQ3]!~E&4AO2!~-M4=!yL&!#G,/4G!yL;=!yL&H!sU0H!yL;=!yL&I!sU0I!yL;=!yL&J!sU0J!yL;=!yL/K!sZ0K!yL7=!yL1GQ4HO2Q4IO2Q4JO2Q4K!~-Q!~%%LO1S4M!~-&M!~-+N!~-&44O1S4O!~-&P!~-$NQ4PQ!~-8!~%%QO1S4R!w`&S!uO0S!w`;R!w`&T!sU0T!w`;R!w`&U!sU0U!w`;R!w`&V!sU0V!w`;R!w`/W!sZ0W!w`7R!w`1SQ4TO2Q4UO2Q4VO2Q4W!~-MFO1S4XO2S4Y!wY$X!~-&Z!~-&F!~-,YQ4ZQ!~-2!u>,!#DD$S4[!s7,2bO3S4\O2S4]Q!#Ib'37Q!s:%!wv$_O2S4!wQ$aO2!t2'!~5%a!~5-`!~5&4]Q4_Q3[Q4[Q4\!#=B&!wb$!t;$c!#IE%4^!#IE&7Q4\Q3BQ4b!~FNX!yd&d!wS0d!yd;X!yd&!#id/4e!yd;X!u$&!#i`/4f!yd;X!yd&g!sU0g!yd;X!yd/h!sZ0h!yd7X!yd1dQ4eO2Q4fO2Q4gO2Q4h!~FR!~A$iO1S4j!~F&j!~F+k!~F'OO1S4l!~F&m!~F$kQ4mQ!~F9!~A$nO1S4!#B0%4!#fA/4p!w`;!#B0%4!#fB/4q!w`;!#B0%4!#f>/4r!w`;!#B0%4s!sU0s!w`;!#B0/!#dl/4t!w`7!#B004pQ4qO2Q4rO2Q4sO2Q4t!~FMGO1S4uO2S4v!wY$u!~F&w!~F&G!~F,vQ4wQ!~F2!}w0!#=N+Q4@!#rQ,4xO1S4yQ4yO3S4zO2S4{O2S4|O2S4}O2S4~O2!t-'!~B%~!~B-}!~B-|Q!~%,{!#TH+4z!#=Q,y!#=QOu!yO%5!#FH/50!yO;u!yO%51!sU01!yO;u!yO%52!sU02!yO;u!yO%53!sU03!yO;u!yO-54!sZ04!yO7u!yO050Q51O2Q52O2Q53O2Q54!~1RiO1S55O1S56!~1%56!~1'57!~1'lO1S58!~1%59Q1>Q57Q59Q!~19nO1S5:O1S5;!w`&!#FH/5<!w`:5;!w`&=!sU0=!w`:5;!w`&>!sU0>!w`:5;!w`&?!sU0?!w`:5;!w`/@!sZ0@!w`65;!w`1<Q5=O2Q5>O2Q5?O2Q5@!~1MHO1S5AO2S5B!wY$A!~1%5C!~1&H!~1+5BQ5CQ!~19!#SR&!to%16Q17Q!#HW+5DO1S5EQ5EO3S5FO2S5GO2S5HO2S5IO2S5JO2!t-'!~1$5J!~1,5I!~1,5H!~1'tQ5G!#H\&7Q5FQ3B!~1&5E!~1O5A!yO&!#FK/5K!yO;A!yO&!#fp/5L!yO;A!yO&!#fp/5M!yO;A!yO&!#fp/5N!yO;A!yO/!#fu/5O!yO7A!yO1KQ5LO2Q5MO2Q5NO2Q5O!~1Q!~+%PO1S5Q!~1&Q!~1+R!~1&58O1S5S!~1&T!~1$RQ5TQ!~18!~+%UO1S5V!w`&!#FK/5W!w`;V!w`&X!sU0X!w`;V!w`&Y!sU0Y!w`;V!w`&Z!sU0Z!w`;V!w`/[!sZ0[!w`7V!w`1WQ5XO2Q5YO2Q5ZO2Q5[!~1MIO1S5\O2S5]!wY$\!~1&^!~1&I!~1,]Q5^Q!~1?!#=<0!~1-_O1S5`Q5`O3S5aO2S5!vl$cO2S5!vG$eO2!t-'!~1%e!~1-d!~1-c!~1-b!#Sg+5a!#=<+5`!~1P\!yO&!#GA/5f!yO;\!yO&!#GA/5g!yO;\!yO&!#G</5h!yO;\!yO&!$1Z/5i!yO;\!yO/!#gf/5j!yO7\!yO1fQ5gO2Q5hO2Q5iO2Q5j!~1R!~+$kO1S5l!~1&l!~1+m!~1'SO1S5n!~1&o!~1$mQ5oQ!~19!~+$pO1S5q!w`&!#GA/5r!w`;q!w`&!#GA/5s!w`;q!w`&!#G</5t!w`;q!w`&!$+~/5u!w`;q!w`/!$,#/5v!w`7q!w`1rQ5sO2Q5tO2Q5uO2Q5v!~1MJO1S5wO2S5x!wY$w!~1&y!~1&J!~1,xQ5yQ!~1+!u8,!#r2$S5z!s7,2!}s${O2S5|Q1!#vK037Q!s@%}O2S5~O2S60O2S61O2!t2'!~5$61!~5&5|Q60Q3[Q5zQ5{!#S[&`O2S62O3S63!~6$3Q5~!#v-+5}!#Sg+5{Q3BQ6!~FOw!yd%6!#FK/64!yd;w!t]&5!sU05!yd;w!yd%66!sU06!yd;w!yd%67!sU07!yd;w!yd-6!#gf/68!yd7w!yd064Q65O2Q66O2Q67O2Q68!~FRkO1S69O1S6:!~F%6:!~F'6;!~F'nO1S6<!~F%6=Q1>Q6;Q6=Q!~F9pO1S6>O1S6?!w`&!#FK/6@!w`:6?!w`&A!sU0A!w`:6?!w`&B!sU0B!w`:6?!w`&!$/r/6C!w`:6?!w`/!$/r/6D!w`66?!w`1@Q6AO2Q6BO2Q6CO2Q6D!~FMKO1S6EO2S6F!wY$E!~F%6G!~F&K!~F+6FQ6GQ!~F+!}w6!#Sg1!xY$HO1S6IQ6IO3S6JO2S6KO2S6LO2S6MO2S6NO2!t%'!~=%N!~=-MQ!}|+6L!}|,6K!#Sb+6J!#=L+6I!#=LN6E!yJ&!#FF/6O!yJ;E!yJ&!$-8/6P!yJ;E!yJ&Q!sU0Q!yJ;E!yJ&R!sU0R!yJ;E!yJ/!#gd/6S!yJ7E!yJ1OQ6PO2Q6QO2Q6RO2Q6S!~+Q!~#%TO1S6U!~+&U!~++V!~+&6<O1S6W!~+&X!~+$VQ6XQ!~+8!~#%YO1S6Z!w`&!#FF/6[!w`;Z!w`&\!sU0\!w`;Z!w`&]!sU0]!w`;Z!w`&!$/$/6^!w`;Z!w`/!$/,/6_!w`7Z!w`1[Q6\O2Q6]O2Q6^O2Q6_!~+MLO1S6!v%$a!wY$`!~+&b!~+&L!~+,aQ6bQ!~+9!#Sb7xO1S6cO1S6dQ6dO3S6eO2S6fO2S6gO2S6hO2S6iO2!t%'!~+%i!~+-h!~+-g!#u;+6f!#S]+6e!#S]+6d!~+P`!yJ&!#FA/6!$/%:6`!yJ&!$/%/6!$/%:6`!yJ&!$/%/6!$/%:6`!yJ&!$/%/6!$/%:6`!yJ/!$/%/6!$/%66`!yJ1jQ6kO2Q6lO2Q6mO2Q6n!~+R!~#$oO1S6p!~+&p!~++q!~+'WO1S6r!~+&s!~+$qQ6sQ!~+9!~#$tO1S6!#cJ%6!#FA/6v!w`;!#cJ%6!$L>/6w!w`;!#cJ%6!$L5/6x!w`;!#cJ%6y!sU0y!w`;!#cJ-6z!sZ0z!w`7!#cJ06vQ6wO2Q6xO2Q6yO2Q6z!~+MMO1S6{O2S6|!wY${!~+&}!~+&M!~+,|Q6}Q!~+?!#S]1!~+$~O1S70Q70O3S71O2S72O2S73O2S74O2S75O2!t%'!~+$75!~+,74!~+,73!~+,72!#SX+71!#=2+70!~+P{!yJ%7!#G2/76!yJ;{!yJ%7!#G2/77!yJ;{!yJ%7!#G,/78!yJ;{!yJ%7!$/m/79!yJ;{!yJ-7!$/r/7:!yJ7{!yJ076Q77O2Q78O2Q79O2Q7:!~+RoO1S7;O1S7!$nu%7<!~+'7=!~+'rO1S7>!~+%7?Q1>Q7=Q7?Q!~+9tO1S7@O1S7!#cE%7!#G2/7B!w`:7!#cE%7!#G2/7C!w`:7!#cE%7!#G,/7D!w`:7!#cE%7!$Ot/7E!w`:7!#cE-7!$Ot/7F!w`67!#cE07BQ7CO2Q7DO2Q7EO2Q7F!~+MNO1S7GO2S7H!wY$G!~+%7I!~+&N!~++7HQ7IQ!~+2!$#r1!to%!#=2$5DO1S7JO1S7KQ7KO3S7LO2S7MO2S7NO2S7OO2S7PO2!t%'!~+%P!~+-O!~+&4]Q7N!#tt+7M!#S6+7L!#=2+7K!~+O7G!yJ&!#G2/7Q!yJ;G!yJ&!#G2/7R!yJ;G!yJ&!#G,/7S!yJ;G!yJ&!$/k/7T!yJ;G!yJ/!$/p/7U!yJ7G!yJ1QQ7RO2Q7SO2Q7TO2Q7U!~+Q!~#%VO1S7W!~+&W!~++X!~+&7>O1S7Y!~+&Z!~+$XQ7ZQ!~+8!~#%[O1S7!#c@%7!#G2/7]!w`;!#c@%7!#G2/7^!w`;!#c@%7!#G,/7_!w`;!#c@%7!$O4/7`!w`;!#c@-7!$O9/7a!w`7!#c@07]Q7^O2Q7_O2Q7`O2Q7a!~+MOO1S7!uR$c!wY$b!~+&d!~+&O!~+,cQ7dQ!~+?!#=20!~+%eO1S7fQ7fO3S7gO2S7hO2S7iO2S7jO2S7kO2!t%'!~+%k!~+-j!~+-i!~+-h!#S>+7g!#=2,f!~+Pb!yJ&!#G2/7l!yJ;b!yJ&!#G2/7m!yJ;b!yJ&!#G,/7n!yJ;b!yJ&!$oq/7o!yJ;b!yJ/!$0\/7p!yJ7b!yJ1lQ7mO2Q7nO2Q7oO2Q7p!~+R!~#$qO1S7r!~+&r!~++s!~+'YO1S7t!~+&u!~+$sQ7uQ!~+9!~#$vO1S7!#b~%7!#G2/7x!w`;!#b~%7!#G2/7y!w`;!#b~%7!#G,/7z!w`;!#b~%7!$Ol/7{!w`;!#b~-7!$Oq/7|!w`7!#b~07xQ7yO2Q7zO2Q7{O2Q7|!~+MPO1S7}O2S7~!wY$}!~+%80!~+&P!~+,~Q80Q!~+9!#S>65_O1S81O1S82Q82O3S83O2S84O2S85O2S86O2S87O2!t%'!~+$87!~+,86!~+,85!#tj+84!#S>+83!#=2+82!~+P}!yJ%8!#G2/8!$Oy:7}!yJ%8!#G2/8!$Oy:7}!yJ%8!#G,/8!$Oy:7}!yJ%8!$Oy/8!$Oy:7}!yJ-8!$0W/8!$Oy67}!yJ088Q89O2Q8:O2Q8;O2Q8<!~+RqO1S8=O1S8>!~+%8>!~+'8?!~+'tO1S8@!~+%8AQ1>Q8?Q8AQ!~+9vO1S8BO1S8C!w`&!#G2/8D!w`:8C!w`&!#G2/8E!w`:8C!w`&!#G,/8F!w`:8C!w`&!$Oj/8G!w`:8C!w`/!$Oo/8H!w`68C!w`1DQ8EO2Q8FO2Q8GO2Q8H!~+MQO1S8IO2S8J!wY$I!~+&K!~+&Q!~++8JQ8KQ!~+?!#=21!~+$LO1S8MQ8MO3S8NO2S8OO2S8PO2S8QO2S8RO2!t%'!~+%R!~+-Q!~+-P!~+-O!#S>+8N!#=2+8M!~+O8I!yJ&!#G2/8!$Ow:8I!yJ&!#G2/8!$Ow:8I!yJ&!#G,/8!$Ow:8I!yJ&!$Ow/8!$Ow:8I!yJ/!$0R/8!$Ow68I!yJ1SQ8TO2Q8UO2Q8VO2Q8W!~+Q!~#%XO1S8Y!~+&Y!~++Z!~+&8@O1S8[!~+&\!~+$ZQ8\Q!~+8!~#%]O1S8^!w`&!#G2/8!%9y9Q8^!w`&!#G2/8`!w`;^!w`&!#G,/8a!w`;^!w`&!$o;/8b!w`;^!w`/!%:v/8c!w`7^!w`1_Q8`O2Q8aO2Q8bO2Q8c!~+MRO1S8!t{$e!wY$!$od$S8f!~+&R!~+,eQ8f!u21!#Kn$S8g!s7,2^O3S8hO2S8i!~A$!$w=337Q!sF%jO2S8kO2S8lO2S8mO2!t2'fQ8iQ8mQ3[Q8gQ8h!$#d&!xP$nO3S8o!~&$1Q8l!$`%+8k!#tr+8j!#S`+8hQ3BQ8n!~FNd!t:&!#FA/8!$Ow:8d!yd&!$Ow/8!$Ow:8d!yd&!$/\/8!$Ow:8d!yd&!$/\/8!$Ow:8d!yd/!$/a/8!$Ow68d!yd1pQ8qO2Q8rO2Q8sO2Q8t!~FR!~A$uO1S8v!~F&v!~F+w!~F'[O1S8x!~F&y!~F$wQ8yQ!~F9!~A$zO1S8!#c@%8!#FA/8|!w`;!#c@%8!$o4/8}!w`;!#c@%8!$o4/8~!w`;!#c@%9!$Oe/90!w`;!#c@-9!$Oj/91!w`7!#c@08|Q8}O2Q8~O2Q90O2Q91!~FMSO1S92O2S93Q15Q9!%KA%94!~F&S!~F+93Q94Q11Q!}w<!$#p1:O1O1S95Q95O3S96O2S97O2S98O2S99O2S9:O2!s~'!~:$9:Q!}y+99!}y,98!}y,97!#SU+96!#=I+95!#=IN9!%CA%9!#Fr/9;!yG:9!%CB%9!#Fm/9<!yG:9!%CC%9!$PF/9=!yG:9!%CD%9!$PF/9>!yG:9!%CE-9!$PK/9?!yG69!%CF09;Q9<O2Q9=O2Q9>O2Q9?!~%RuO1S9@O1S9A!~%%9A!~%'9B!~%'xO1S9!%>J$S9DQ1>Q9BQ9DQ!~%9zO1S9EO1S9F!w`&!#Fr/9!$o^:9F!w`&!#Fm/9!$o^:9F!w`&!$o^/9!$o^:9F!w`&!$o^/9!$o^:9F!w`/!$P9/9!$o^69F!w`1GQ9HO2Q9IO2Q9JO2Q9K!~%MTO1S9LO2S9M!wY$L!~%&N!~%&T!~%,MQ9NQ!~%9!#SU66H!~%%OQ9OO3S9PO2S9QO2S9RO2S9SO2S9TO2!s~'!~%%T!~%-S!~%-R!#td+9Q!#SR+9P!#SR+9O!~%PL!yG&!#GF/9U!yG;L!yG&!#GF/9V!yG;L!yG&!#GA/9W!yG;L!yG&!$Pm/9X!yG;L!yG/!$Pr/9Y!yG7L!yG1UQ9VO2Q9WO2Q9XO2Q9Y!~%Q!}|%ZO1S9[!~%&[!~%+\!~%&9CO1S9]!~%&^!~%$\Q9^Q!~%8!}|%_O1S9!$+L%9!#GF/9a!w`;!$+L%9!#GF/9b!w`;!$+L%9!#GA/9!%[99!sU$!w`$!$pv/9d!w`;!$+L-9!$p{/9e!w`7!$+L09aQ9bO2Q9cO2Q9dO2Q9e!~%MUO1S9fO2S9g!wY$f!~%&h!~%&U!~%,gQ9hQ!~%?!#=+0!~%'iQ9iO3S9jO2S9kO2S9lO2S9mO2S9nO2!s~'!~%%n!~%-m!~%-l!~%-k!#SO+9j!#=+,i!~%Pf!yG&!#g~/9o!yG;f!yG&!#H^/9p!yG;f!yG&!#H^/9q!yG;f!yG&!#H^/9r!yG;f!yG/!#Hc/9s!yG7f!yG1oQ9pO2Q9qO2Q9rO2Q9s!~%R!}|$tO1S9u!~%&u!~%+v!~%']O1S9w!~%&x!~%$vQ9xQ!~%9!}|$yO1S9z!w`&!#g~/9!%8l:9z!w`&!#H^/9!%8l:9z!w`&!#H^/9!%8l:9z!w`&!#H^/9!%8l:9!$2R+2S:!#Hc/:!%8l69z!w`1{Q9|O2Q9}O2Q9~O2Q:0!~%MVO1S:!tG$!wY$:!%X{%:3!~%&V!~%+:2Q:!}o$!~%/!$#g=6c!~%$:4Q:4O3S:5O2S:6O2S:7O2S:8O2S:9O2!s~'!~%$:9!~%,:8!$_D+:7!#t^+:6!#S&+:5!#=++:4!~%O:!%VY%:!#hR/::!yG::!%VT%:!#H^/:;!yG::!%VO%:!#H^/:<!yG::!%VJ%:!#H^/:=!yG::!%VE-:!#Hc/:>!yG6:!%V@0::Q:;O2Q:<O2Q:=O2Q:>!~%RtO1S:?O1S:@!~%%:@!~%':A!~%'wO1S:B!~%%:CQ1>Q:AQ:CQ!~%9yO1S:DO1S:!$MX%:!#hR/:F!w`;!$MX%:!#H^/:G!w`;!$MX%:!#H^/:H!w`;!$MX%:!#H^/:I!w`;!$MX-:!#Hc/:J!w`7!$MX0:FQ:GO2Q:HO2Q:IO2Q:J!~%MWO1S:KO2S:L!wY$K!~%&M!~%&W!~%,LQ:MQ!~%?!#=+1!~%&NQ:NO3S:OO2S:PO2S:QO2S:RO2S:SO2!s~'!~%%S!~%-R!~%-Q!~%-P!#S2+:O!#=++:N!~%P!%\m%:!#h~/:T!yG;!%\m%:!#H^/:U!yG;!%\m%:!#H^/:V!yG;!%\m%:!#H^/:W!yG;!%\m-:!#Hc/:X!yG7!%\m0:TQ:UO2Q:VO2Q:WO2Q:X!~%Q!}|%YO1S:Z!~%&Z!~%+[!~%&:BO1S:\!~%&]!~%$[Q:]Q!~%8!}|%^O1S:_!w`&!#h~/:`!w`;_!w`&!#H^/:!%|I9!sU$!t_$!#H^/:b!w`;_!w`&!#H^/:c!w`;_!w`/!#Hc/:d!w`7_!w`1`Q:aO2Q:bO2Q:cO2Q:d!~%MXO1S:eO2S:f!wY$e!~%&g!~%&X!~%,fQ:gQ!~%9!#S27~!~%%hQ:hO3S:iO2S:jO2S:kO2S:lO2S:mO2!s~'!~%%m!~%-l!~%-k!#tX+:j!#S2+:i!#=+,h!~%Pe!yG&!$1^/:!%zP9!sU$!yG$!#H^/:!%zQ9!sU$!yG$!#H^/:!%zR9!sU$!yG$!#H^/:!%zS9!wk$!yG,!#Hc/:!%zT5!t,$!yG/nQ:oO2Q:pO2Q:qO2Q:r!~%R!}|$sO1S:t!~%&t!~%+u!~%'\O1S:v!~%&w!~%$uQ:wQ!~%9!}|$xO1S:y!w`&!$1^/:z!w`;y!w`&!#H^/:{!w`;y!w`&!#H^/:|!w`;y!w`&!#H^/:}!w`;y!w`/!#Hc/:~!w`7y!w`1zQ:{O2Q:|O2Q:}O2Q:~!~%MYO1S;0O2S;1Q15Q;!&7p%;!&#'$Q1Y!~%+;1Q;!sc$!~%<!#=+1!~%%;3Q;3O3S;4O2S;5O2S;6O2S;7O2S;8O2!s~'!~%$;8!~%,;7!~%,;6!~%,;5!#S2+;4!#=++;3!~%O;!#uO%;!$22/;9!yG:;!$vd%;!#H^/;:!yG:;!%Kp%;!#H^/;;!yG:;!%bc%;!#H^/;<!yG:;!#N5+2S;!#Hc/;=!yG6;0!yG0;9Q;:O2Q;;O2Q;<O2Q;=!~%RsO1S;>O1S;?!~%%;?!~%';@!~%'vO1S;A!~%%;BQ1>Q;@Q;BQ!~%9xO1S;CO1S;D!w`&!$22/;E!w`;D!w`&!#H^/;F!w`;D!w`&!#H^/;G!w`;D!w`&!#H^/;H!w`;D!w`/!#Hc/;I!w`7D!w`1EQ;FO2Q;GO2Q;HO2Q;I!~%MZO1S;JO2S;K!wY$J!~%&L!~%&Z!~%,KQ;LQ!~%+!%#~7!to%!#=+$7J!~%%MQ;MO3S;NO2S;OO2S;PO2S;QO2S;RO2!s~'!~%%R!~%&5|Q;Q!$^v+;P!#t;+;O!#S2+;N!#=++;!$2^O;J!yG&!$2^/;!$2^:;J!yG&!#H^/;!$2^:;J!yG&!#H^/;!$2^:;J!yG&!#H^/;!$2^:;J!yG/!#Hc/;!$2^6;J!yG1SQ;TO2Q;UO2Q;VO2Q;!$2^Q!}|%XO1S;!$2^%;!$2^';!$2^&;AO1S;!$2^%;\!~%$ZQ;!$2^9!}|%]O1S;!$2^%;!$2^/;!$2^:;!$2^%;!#H^/;!$2^:;!$2^%;!#H^/;!$2^:;!$2^%;!#H^/;!$2^:;!$2^-;!#Hc/;!$2^6;!$2^0;_Q;`O2Q;aO2Q;bO2Q;!$2^M[O1S;!t{$e!wY$!$2^%;!$2^&[!~%,eQ;fQ!~%?!#=+0!~%'gQ;gO3S;hO2S;iO2S;jO2S;kO2S;lO2!s~'!~%%l!~%-k!~%-j!~%-i!#S2+;h!#=+,g!~%P!$2A%;!$S>/;m!yG;!$2A%;!#H^/;n!yG;!$2A%;!#H^/;o!yG;!$2A%;!#H^/;p!yG;!$2A-;!#Hc/;q!yG7!$2A0;mQ;nO2Q;oO2Q;pO2Q;q!~%R!}|$rO1S;s!~%&s!~%+t!~%'!yq$u!~%&v!~%$tQ;vQ!~%9!}|$wO1S;x!w`&!$S>/;y!w`;x!w`&!#H^/;z!w`;x!w`&!#H^/;{!w`;x!w`&!#H^/;|!w`;x!w`/!#Hc/;}!w`7x!w`1yQ;zO2Q;{O2Q;|O2Q;}!~%M\O1S;~O2S<0!wY$~!~%%<1!~%&\!~%+<0Q<1Q!~%9!#S267e!~%$<2Q<2O3S<3O2S<4O2S<5O2S<6O2S<7O2!s~'!~%$<7!~%,<6!~%,<5!#t;+<!$Sj,<!$Sj,<2!~%P~!yG%<!$Sj/<!$Sj:;~!yG%<!#H^/<!$Sj:;~!yG%<!#H^/<!$Sj:;~!yG%<!#H^/<!$Sj:;!#N5+2S<!#Hc/<!$Sj6;~!yG0<8Q<9O2Q<:O2Q<;O2Q<!$SjQ!}|$<=O1S<!$Sj%<!$Sj'<!$Sj&;uO1S<!$Sj%<AQ1>Q<?Q<!$Sj9!}|$<BO1S<!$Sj%<!$Sj/<!$Sj:<!$Sj%<!#H^/<!$Sj:<!$Sj%<!#H^/<!$Sj:<!$Sj%<!#H^/<!$Sj:<!$Sj-<!#Hc/<!$Sj6<!$Sj0<DQ<EO2Q<FO2Q<GO2Q<!$SjM]O1S<IO2S<J!wY$!$Sj%<!$Sj&]!~%,JQ<KQ!~%?!#=+1!~%&LQ<LO3S<MO2S<NO2S<OO2S<PO2S<QO2!s~'!~%%Q!~%-P!~%-O!~%-N!#S2+<M!#=++<L!~%O<!$Sg%<!$tJ/<R!yG;!$Sg%<!#H^/<S!yG;!$Sg%<!#H^/<T!yG;!$Sg%<!#H^/<U!yG;!$Sg-<!#Hc/<V!yG7!$Sg0<RQ<SO2Q<TO2Q<UO2Q<V!~%Q!}|%WO1S<X!~%&X!~%+Y!~%&<@O1S<!#N_$S<[!~%$YQ<[Q!~%8!}|%\O1S<]!w`&!$tJ/<!&DX:<]!w`&!#H^/<!&DX:<]!w`&!#H^/<!&DX:<]!w`&!#H^/<!&DX:<]!w`/!#Hc/<!&DX6<]!w`1^Q<_O2Q<`O2Q<aO2Q<b!~%M^O1S<cO2S<d!wY$c!~%&e!~%&^!~%,dQ<eQ!~%2!$#>=8!&E'$<fQ<fO3S<gO2S<hO2S<iO2S<jO2S<kO2!s~'!~%%k!~%-!$tv,<!$tv,<!$tv'7Q<g!#=+,!$tvO<c!yG&!$tv/<!$tv:<c!yG&!#H^/<!$tv:<c!yG&!#H^/<!$tv:<c!yG&!#H^/<!$tv:<c!yG/!#Hc/<!$tv6<c!yG1lQ<mO2Q<nO2Q<oO2Q<!$tvQ!}|%qO1S<!$tv%<!$tv'<!$tv&<ZO1S<!$tv%<u!~%$sQ<!$tv9!}|%vO1S<!$tv%<!$tv/<!$tv:<!$tv%<!#H^/<!$tv:<!$tv%<!#H^/<!$tv:<!$tv%<!#H^/<!$tv:<!$tv-<!#Hc/<!$tv6<!$tv0<xQ<yO2Q<zO2Q<{O2Q<!$tvM_O1S<}O2S<~!wY$!$tv%=!$tv&_!~%,~Q=0Q!~%?!#=+0!~%&=1Q=1O3S=2O2S=3O2S=4O2S=5O2S=6O2!s~'!~%$=6!~%,=5!~%,=4!~%,=3!#S2+=2!#=++=1!~%P!$ts%=!%=V/=7!yG;!$ts%=!#H^/=8!yG;!$ts%=!#H^/=9!yG;!$ts%=!#H^/=:!yG;!$ts-=!#Hc/=;!yG7!$ts0=7Q=8O2Q=9O2Q=:O2Q=;!~%RqO1S=<O1S==!~%%==!~%'=>!~%'tO1S=?!~%%=@Q1>Q=>Q=@Q!~%9vO1S=AO1S=B!w`&!%=V/=!&fV:=B!w`&!#H^/=!&fQ:=B!w`&!#H^/=!&fL:=B!w`&!#H^/=!&fG:=B!w`/!#Hc/=!&fB6=B!w`1CQ=DO2Q=EO2Q=FO2Q=G!~%M`O1S=HO2S=I!wY$!&f:$S=J!~%&`!~%+=IQ=JQ!~%9!#S268L!~%%KQ=KO3S=LO2S=MO2S=NO2S=OO2S=PO2!s~'!~%%P!~%-!%>&,=!%>&'tQ=M!#S2+=!%>&,=!%>&O=H!yG&!%>&/=!%>&:=H!yG&!#H^/=!%>&:=H!yG&!#H^/=!%>&:=H!yG&!#H^/=!%>&:=H!yG/!#Hc/=!%>&6=H!yG1QQ=RO2Q=SO2Q=TO2Q=!%>&Q!}|%VO1S=!%>&%=!%>&'=!%>&&=?O1S=!%>&%=Z!~%$XQ=!%>&9!}|%[O1S=!%>&%=!%>&/=!%>&:=!%>&%=!#H^/=!%>&:=!%>&%=!#H^/=!%>&:=!%>&%=!#H^/=!%>&:=!%>&-=!#Hc/=!%>&6=!%>&0=]Q=^O2Q=_O2Q=`O2Q=!%>&MaO1S=!uR$c!wY$!%>&%=!%>&&a!~%,cQ=dQ!~%?!#=+1!~%&eQ=eO3S=fO2S=gO2S=hO2S=iO2S=jO2!s~'!~%%j!~%-i!~%-h!~%-g!#S2+=f!#=+,e!~%P!%>#%=!%^b/=k!yG;!%>#%=!#H^/=l!yG;!%>#%=!#H^/=m!yG;!%>#%=!#H^/=n!yG;!%>#-=!#Hc/=o!yG7!%>#0=kQ=lO2Q=mO2Q=nO2Q=o!~%RV!xI%!%_6%=!%_6&!}{'Y!&s/&1jQ!}o9!}j$qO1S=r!wN&!$Ua/=s!wN&S=t!ut4r!wQ&!&#P/=!',P&S=v!sX7!wT$!%_\/=w!wT&S=x!sX7!wW$!#I+/=!%_0&S=z!sX6!wZ-!#H]/={!wZ/S=!'&1&=r!w]1sQ=uO2Q=wO2Q=yO2Q={O2S=}O3S=~O2S>0O2S>1O2S>2O2S>!y0&!v@%!ul%!u@%!tl%!t6+!t3/!s%w!'0D3>4!s3/5!s3/6!s3/!&c{->8!s3/9!s3/:!s3/!&B|-><!s3/!&^K->>!s3/!%yz->@!s3/!%Y&->!#B0->!#cF->!$+\->!$Mr->!$o0->!%ST->!#<]->!#]s->!$#1->!$HG->!$i]->M!s3/N!s3/O!s3/P!s3/!&w{->!&\r->SQ!y_$>TO2S>UO2S>VO2S>WO2S>XO2g00VDS>YQ=tQ>3!s+$Xg00VmS>ZQ=t!y{$qp-0Q=tO2O3Q>YQ=vQ>2!s+$WQ>ZQ=v!zB$!sK%v!sK+xQ>!zU$>V!sK$x!za$!sK%x!sK+zQ>0!s+$U!sK$z!{$$!sK%z!sK+|Q=~Q=|Q>T!sK$|!{G$!sK%|!sK$!'c;7pB!'c60pQ=rQ>SQ!'bCNtQ=q!sZ-!s]+B!s]+Q2gf!$7S,!s_%S>[g00WSS>\Q=[Q>R!sg<>[Q>\Q=AQ>Q!sJB<vQ>P!sJC\Q>O!sJCBQ>N!sJB;wQ>M!sJC]Q>L!sJCCQ>K!sJB:xQ>J!sJC^Q>I!sJCDQ>H!sJB9yQ>G!sJC_Q>F!sJCEQ>E!sJB8zQ>D!sJC]Q>C!sJCBQ>B!sJB7vQ>A!sJC[Q>@!sJC@Q>?!sJB6tQ>>!sJCYQ>=!sJC>Q><!sJB5pQ>;!sJCUQ>:!sJC:Q>9!sJB4nQ>8!sJCQQ>7!sJC6Q>6!sJB3hQ>5!sJB!'-I$Q>4!sNAf2!#<t'q!sD$!s3$O2O<S>]O<!s$aQ=}Q=!'BU&=}O2O<O6!s$'g00X7S>^Q1AQ=q!#C|%5Q>S!#Jf$>_!'`U4Q2WQ=q!u/$!s%~!uz'1S>`O1S>aO1S>bO1S>cO1S>dO1S>eO1S>fO1S>gO1S>hO1S>iO1S>jO1S>kO1S>lO1S>mO1S>nO1S>oO1S>pO1S>qO1S>rO1S>sO1S>tO1S>uO1S>vO1S>wO1S>xO1S>yO1S>zO1S>{O1S>|O1S>}O1S>~O1!xkB=[Q>~!sJCAQ>}!sJB<vQ>|!sJC\Q>{!sJCBQ>z!sJB;wQ>y!sJC]Q>x!sJCCQ>w!sJB:xQ>v!sJC^Q>u!sJCDQ>t!sJB9yQ>s!sJC_Q>r!sJCEQ>q!sJB8zQ>p!sJC]Q>o!sJCBQ>n!sJB7vQ>m!sJC[Q>l!sJC@Q>k!sJB6tQ>j!sJCYQ>i!sJC>Q>h!sJB5pQ>g!sJCUQ>f!sJC:Q>e!sJB4nQ>d!sJCQQ>c!sJC6Q>b!sJB3hQ>a!sJB!#9'&`Q!#8Kb!'pk%2XO<f0O4Q>_Q>^!#Ud2!s%~Bf3O1O1S?0O1S?!s0$2O1S?3O1S?4O1S?5O1S?6O1S?7O1S?8O1S?9O1S?:O1S?;O1S?<O1S?=O1S?>O1S??O1S?@O1S?AO1S?BO1S?CO1S?DO1S?EO1S?FO1S?GO1S?HO1S?IO1S?JO1S?KO1S?LO1S?MO1S?NO1S?OO2S?PQ15Q?O!#;;$?QO!#_L,!#SXU!s%P!'e'$!#KC+!s0~!s0~!s0~!s0HS?RO2!x3$R!#hc&?SQ>YQ?PQ?Q!{V'!#O{+>[!s%~!#@L$!{a&TO1S?UO1S?VO1S?WO1S?XO1S?YO1S?ZO1S?[O1S?\O1S?]O1S?^O1S?_O1S?`O1S?aO1S?bO1S?cO1S?dO1S?eO1S?fO1S?gO1S?hO1S?iO1S?jO1S?kO1S?lO1S?mO1S?nO1S?oO1S?pO1S?qO1S?rO1S?sO1S?!$lS%?!$lS$!#T4,2!#SK/2!s='nQ12f1f0O2O!+$]$!#S5%!w#$3Q3=Q?O!st$s!#57,!#TPC?NQ?!#=6B?MQ?!#=6B?LQ?!#=6B?KQ?!#=6B?JQ?!#=6B?IQ?!#=6B?HQ?!#=6B?GQ?!#=6B?FQ?!#=6B?EQ?!#=6B?DQ?!#=6B?CQ?!#=6B?BQ?!#=6B?AQ?!#=6B?@Q?!#=6B??Q?!#=6B?>Q?!#=6B?=Q?!#=6B?<Q?!#=6B?;Q?`!sJC:Q?_!sJC9Q?^!sJC8Q?]!sJC7Q?\!sJC6Q?[!sJC5Q?Z!sJC4Q?Y!sJC3Q?X!sJC2Q?W!sJC1Q?V!sJC0Q?U!sJB!#?m$Q?T!sNA!+'A$3!#T3-3O1O2!#BED!s$CS?uO<!#6X,5!#5S/5!s='nQ15!#6X7!#6O$?uQ1<!#CU&O6f2O4Q?Sg00X^f4O1Q2s!+/v%!+5-%!+5++7!s<$!s+%!+A}$f1Q!+B@$1O2O4f1!s>'O4!+5WC!+=QEGQ10Q5DO2S?v!+=\'!+4fA!s}>g00YCS?wQ10Q!s+~!s+~!s+$v!+6A&!#@B+xO3Q!s'~!s'c!+7Z-!x/,!+9A83O6!+7}I8!+7]&4Q15Q!#GXU!s%Of!#H$~!#H$~!#H$~!#H$OQ1<O2f!+D@:8f0!#~a8!s%~Bf6O1!s$cS?!%3Q%?!$H9/?!%3Q:?!%3Q%?!#~Z/?!%3Q:?!%3Q%?!$H4/?!%3Q:?!%3Q%?!$il/?!%3Q:?!%3Q-?!%3Q/?!%3Q6!|FU!s%Q1@f6!#Qz~!#Qz~!#Qz~!#QzP!vq0?zQ?{O2Q?|O2Q?}O2Q?!%8=1!w<&f1f3O4!+Mu&B4cstr!s4$Bi2C3Hm!+Mx$Ci2D3Hk!s3%D!$5v%!$2@%!s+$0f0O1i2E1nn0112E0102011112E!#?z$!sX9!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS~!sS7f9f0f8O!+Xb$A!sF%n201100001012!s/$0!#Pd$A!t%&!sL6!sO%i2F1EpB212F!tZ-?o").
Qed.

