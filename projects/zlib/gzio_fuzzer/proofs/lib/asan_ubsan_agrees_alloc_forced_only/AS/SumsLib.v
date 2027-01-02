(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/AS/SumsLib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 289 lines of code is new or changed and 19 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Export StartupTac RefMemcpyLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SumsLib () := KReplay.lz_vm "##HEI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3!uO82or!ui:2eq00!t#G1C!se78eq_ind_r!uq<3div!sC=mul!sC=pow!sC<6modulo!sc=addC4!sC&9micromega9SatDivModCZ_mod_nonneg!s,&K!uY19Datatypes4list02I!sw5:ZM!s1';!tQ%Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK3!sO67EnvRing3Pol01!spK2!v[<3nat01!sEA!uyL4!|V@3!w<N!uPL7!y,B1I!sFA!xy76VarMap1t!u%8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!u{C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wU8!t|34K!t|L1!{?>5PExpr!xoF3Op2!|1@!sp&!{b=!ur%!{c=6option!xV8!t32!tVF5!uHI!uoJ5!wXF5!y'<8B!sJ&!sH6!}I-CZ!sT$Checker_soundK!#:G:!|x>bool!#:g-!sF81!tZA=!tZ0!sR6!|j&4find!#;U76!#;U$!#:4;9mod_smal!#;<<7mul_1_!tM,!sG&4ZdivAZmult_mod_idemp!#<f=7add_0!sG>9div!tZ%!yo>3Pol03!sjAadd_l!yBF7!#?g75False!#@+3!x%,:comparison!xO>!sL/2!wb,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!v1<;le_preorde!wB=6shift!sF=?!sF%_div_pow!~|7!#:u:3!wPF6C99OSSVerify6!s^$s4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS7SumsLib2M8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Fixpoint code_at (segs : list Segment) (base : word) (off : Z) (ws : list (bv 32)) : Prop :=
  match ws with
  | [] => True
  | w :: ws' => fetch_word segs (at_ base off) = Some w /\ code_at segs base (off + 4)%Z ws'
  end.

Ltac code_at_vm :=
  cbn [code_at Z.add Pos.add Pos.succ];
  repeat split;
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Ltac zlit_at :=
  repeat match goal with
  | |- context [at_ ?b (?x + ?y)%Z] =>
      is_Z_lit x; is_Z_lit y;
      let z := eval cbv in (x + y)%Z in change (at_ b (x + y)%Z) with (at_ b z)
  end.

Ltac rwH :=
  repeat match goal with
         | H : getr ?rg ?i = _ |- context [getr ?rg ?i] => rewrite !H
         end.

Ltac fold_at_vars :=
  repeat match goal with
         | |- context [v_addi ?b ?e] => is_var b; change (v_addi b e) with (at_ b e)
         end.

Ltac vn :=
  gres; rwH; imm_norm; unfold btgt;
  rewrite ?at_addi; rewrite ?v_addi_0, ?v_add_0_r, ?v_add_0_l;
  fold_at_vars; rewrite ?at_addi; zlit_at; vals_lit.
Ltac pcn := vn.

Ltac an F D :=
  lazymatch type of D with
  | decode_any _ = Some (Jal _ _, _) => stepj F D; vn
  | _ => stepi F D; vn
  end.

Ltac av F D v tac := stepiv F D v ltac:(gres; rwH; imm_norm; tac); vn.

Ltac ab_tk F D tac :=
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
    [ exact F | reflexivity | exact D | gres; rwH; imm_norm; tac ]
  | step_simpl; vn ].

Ltac ab_ft F D tac :=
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
    [ exact F | reflexivity | exact D | gres; rwH; imm_norm; tac ]
  | step_simpl; vn ].

Ltac aret F D k :=
  stepjr F D k ltac:(gres; rwH; reflexivity);
  imm_norm;
  try lazymatch goal with
      | Hk : ret_ok k |- _ => rewrite (Hk : v_jalr k 0 = k)
      end.

Ltac condz :=
  rwH; unfold at_, c_eq, c_ltu, bv_eqb, bv_ltu; imm_norm; unorm;
  first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge]; unorm; lia.

Ltac post := repeat split; gres; rwH; rewrite ?at_addi; try reflexivity; try (f_equal; lia).

Lemma v_add_at : forall (a : word) z, (0 <= z < 2 ^ 64)%Z -> v_add a (Z_to_bv 64 z) = at_ a z.
Proof. intros a z Hz. unfold v_add, at_. rewrite (u_Z2bv z) by lia. reflexivity. Qed.

Record cpyH (segs : list Segment) (mem0 : word -> option byte) (dst src : word) (n : Z) (bs : list byte) : Prop := CPYH {
  cHn : (0 <= n)%Z;
  cHlen : length bs = Z.to_nat n;
  cHsrc : rdn segs mem0 src (length bs) = Some bs;
  cHdst : store_ok segs mem0 dst (length bs) = true;
  cHdisj : (bv_unsigned dst + n <= bv_unsigned src \/ bv_unsigned src + n <= bv_unsigned dst)%Z;
  cHnws : (bv_unsigned src + n < 2 ^ 64)%Z;
  cHnwd : (bv_unsigned dst + n < 2 ^ 64)%Z }.

Section MEMK.
  Variable segs : list Segment.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Hypothesis HOK : cpyH segs mem0 dst src n bs.

  Let Hn := cHn _ _ _ _ _ _ HOK.
  Let Hlen := cHlen _ _ _ _ _ _ HOK.
  Let Hsrc := cHsrc _ _ _ _ _ _ HOK.
  Let Hdst := cHdst _ _ _ _ _ _ HOK.
  Let Hdisj := cHdisj _ _ _ _ _ _ HOK.
  Let Hnws := cHnws _ _ _ _ _ _ HOK.
  Let Hnwd := cHnwd _ _ _ _ _ _ HOK.

  Definition memk (k : Z) : word -> option byte := wbytes mem0 dst (firstn (Z.to_nat k) bs).

  Definition b_ (j : Z) : byte := nth (Z.to_nat j) bs (Z_to_bv 8 0).

  Lemma memk_n : memk n = wbytes mem0 dst bs.
  Proof. unfold memk. rewrite <- Hlen, firstn_all. reflexivity. Qed.

  Lemma rd_src1 : forall k j,
      (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 1 <= n)%Z ->
      rdn segs (memk k) (at_ src j) 1 = Some [b_ j].
  Proof.
    intros k j Hk Hj H1. unfold memk, b_.
    pose proof (u64_range src). pose proof (u64_range dst).
    rewrite rdn_wbytes_out.
    - replace (at_ src j) with (at_ src (Z.of_nat (Z.to_nat j))) by (f_equal; lia).
      rewrite (rdn_sub segs mem0 (length bs) src bs (Z.to_nat j) 1 Hsrc) by (rewrite Hlen; lia).
      rewrite sub_nth by (rewrite Hlen; lia). reflexivity.
    - rewrite length_firstn, Hlen, at_u; cbn; lia.
    - rewrite at_u; cbn; lia.
    - rewrite length_firstn, Hlen. lia.
  Qed.

  Lemma wr_dst : forall k j m,
      (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z ->
      store_ok segs (memk k) (at_ dst j) m = true.
  Proof.
    intros k j m Hj Hm. unfold memk.
    apply (store_ok_at segs mem0 dst (length bs)); try assumption; rewrite ?Hlen; lia.
  Qed.

  Lemma memk_extend1 : forall k,
      (0 <= k)%Z -> (k + 1 <= n)%Z ->
      wbytes (memk k) (at_ dst k) [b_ k] = memk (k + 1).
  Proof.
    intros k Hk H1. unfold memk, b_.
    replace (at_ dst k) with (at_ dst (Z.of_nat (Z.to_nat k))) by (f_equal; lia).
    rewrite <- sub_nth by (rewrite Hlen; lia).
    rewrite wbytes_extend' by (rewrite Hlen; lia). f_equal. f_equal. lia.
  Qed.

  Lemma mc_lbu : forall regs pc rom w rd rs (imm : bv 12) k j0 j,
    fetch_word segs pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) ->
    getr regs rs = at_ src j0 -> (j0 + bv_signed imm = j)%Z ->
    (0 <= k <= n)%Z -> (0 <= j)%Z -> (j + 1 <= n)%Z ->
    RiscvSemantics.step segs (mkst regs pc (memk k) rom) =
    MachineOk (mkst (if bv_eqb rd 0 then regs else regupd regs rd (Z_to_bv 64 (bv_unsigned (b_ j)))) (v_addi pc 4) (memk k) rom).
  Proof.
    intros regs pc rom w rd rs imm k j0 j Hf He Hd Hrs Hj Hk Hj0 Hj1.
    eapply step_lbu; [exact Hf | exact He | exact Hd |].
    rewrite Hrs, at_addi, Hj. apply rd_src1; lia.
  Qed.

  Lemma mc_sb : forall regs pc rom w rs1 rs2 (imm : bv 12) k k0 (v : word),
    fetch_word segs pc = Some w -> is_ecall w = false ->
    decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
    getr regs rs1 = at_ dst k0 -> (k0 + bv_signed imm = k)%Z ->
    getr regs rs2 = v -> Z_to_bv 8 (bv_unsigned v) = b_ k ->
    (0 <= k)%Z -> (k + 1 <= n)%Z ->
    RiscvSemantics.step segs (mkst regs pc (memk k) rom) =
    MachineOk (mkst regs (v_addi pc 4) (memk (k + 1)) rom).
  Proof.
    intros regs pc rom w rs1 rs2 imm k k0 v Hf He Hd Hrs1 Hk Hrs2 Hb Hk0 Hk1.
    rewrite <- (memk_extend1 k) by lia.
    eapply MmapSim.step_sb_at; [exact Hf | exact He | exact Hd | | exact Hrs2 | exact Hb |].
    - rewrite Hrs1, at_addi, Hk. reflexivity.
    - apply wr_dst; cbn; lia.
  Qed.

End MEMK.

Lemma sb_val_b : forall bs j, Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (bv_unsigned (b_ bs j)))) = b_ bs j.
Proof.
  intros bs j. pose proof (u8_range (b_ bs j)). rewrite u_Z2bv by lia. apply Z_to_bv_bv_unsigned.
Qed.

Section MSETK.
  Variable segs : list Segment.
  Variable mem0 : word -> option byte.
  Variable s : word.
  Variable n : Z.
  Variable b : byte.
  Hypothesis Hn : (0 <= n)%Z.
  Hypothesis Hnw : (bv_unsigned s + n < 2 ^ 64)%Z.
  Hypothesis Hok : store_ok segs mem0 s (Z.to_nat n) = true.

  Definition msetk (k : Z) : word -> option byte := wbytes mem0 s (repeat b (Z.to_nat k)).

  Lemma wr_s : forall k j m,
      (0 <= j)%Z -> (j + Z.of_nat m <= n)%Z ->
      store_ok segs (msetk k) (at_ s j) m = true.
  Proof.
    intros k j m Hj Hm. unfold msetk.
    apply (store_ok_at segs mem0 s (Z.to_nat n)); try assumption; lia.
  Qed.

  Lemma msetk_extend : forall k m,
      (0 <= k)%Z ->
      wbytes (msetk k) (at_ s k) (repeat b m) = msetk (k + Z.of_nat m).
  Proof.
    intros k m Hk. unfold msetk.
    replace (Z.to_nat (k + Z.of_nat m)) with (Z.to_nat k + m)%nat by lia.
    rewrite repeat_app, wbytes_app, repeat_length. f_equal. f_equal. lia.
  Qed.

  Lemma msetk_extend1 : forall k, (0 <= k)%Z -> wbytes (msetk k) (at_ s k) [b] = msetk (k + 1).
  Proof. intros k Hk. apply (msetk_extend k 1). exact Hk. Qed.
End MSETK.

Lemma land_shl_disjoint : forall a b k, (0 <= a)%Z -> (0 <= k)%Z -> (0 <= b < 2 ^ k)%Z ->
  Z.land (a * 2 ^ k) b = 0%Z.
Proof.
  intros a b k Ha Hk Hb. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i k) as [Hl|Hh].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite (Z_testbit_high k b i) by lia. apply Bool.andb_false_r.
Qed.

Lemma lor_shl_disjoint : forall a b k, (0 <= a)%Z -> (0 <= k)%Z -> (0 <= b < 2 ^ k)%Z ->
  Z.lor (a * 2 ^ k) b = (a * 2 ^ k + b)%Z.
Proof.
  intros a b k Ha Hk Hb.
  rewrite <- Z.lxor_lor by (apply land_shl_disjoint; lia).
  symmetry. apply Z.add_nocarry_lxor. apply land_shl_disjoint; lia.
Qed.

Lemma v_slli_mul : forall (x : word) k, (0 <= k)%Z -> v_slli x k = Z_to_bv 64 (bv_unsigned x * 2 ^ k).
Proof. intros x k Hk. unfold v_slli. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

Lemma v_or_shl : forall (x : word) a k, (0 <= a)%Z -> (0 <= k)%Z -> (a * 2 ^ k < 2 ^ 64)%Z ->
  (bv_unsigned x < 2 ^ k)%Z ->
  v_or (Z_to_bv 64 (a * 2 ^ k)) x = Z_to_bv 64 (a * 2 ^ k + bv_unsigned x).
Proof.
  intros x a k Ha Hk Hak Hx. pose proof (u64_range x). unfold v_or.
  pose proof (Z.pow_nonneg 2 k ltac:(lia)).
  rewrite u_Z2bv by nia. rewrite lor_shl_disjoint by lia. reflexivity.
Qed.

Definition M8 : Z := 72340172838076673.

Lemma M8_digit : forall c k, (0 <= c < 256)%Z ->
  (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7)%Z ->
  (Z.shiftr (c * M8) (8 * k) mod 256 = c)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_SumsLib ()) [] "#$?hp%1p%2p'2g0000S10Q10g000NS11g000iS12g001ES13f1O!s2$cS14f1g002?S15g002]S16Q!s%7g003BS17O1O1S18O1S19O1S1:O1S1;!s<%<!s,%=O2O2S1>g003gS1?g004AS1@Q10f1Q13O3S1AQ1?Q!s9+5Q!t#$3!s;36Q!t?'B!sC3g004[S1C!sH+D!se5!tt$E!s>5C!t$/FO1S1G!tJ8!t',HO1S1IO3!sm3!sH,JO1S1KO3O2!s$/g005@S1L!wR%5^S1Mg006;S1Nf3!tZ-!s%5!s>~!s>C<O1S1OO1!s$1S1P!s95Q!s95R!s95S!s95T!s93O1S1UO2S1Vg006XS1WQ1BQ1N!vC$!z$$Xf!ym$YO2O2Q10!wQ%g0075S1Zf0Q1=O2S1[f4O3i201zpB0120!sP$!s%%4Q13f0O2S1\!sc,US1]Q1Nf!{z$f!t%$UO3S1^Q12Q13f3O2S1_!sc$N!xd-!s%+J!u5,`O1S1aO1S1bf4O2!sa%c!t9%Q1Zf6!tq$!{T,S1dg0082S1ef7!sB&!tB$7!s0'!uJ&f!s4'Zf9!s9$O2pB1000!s+%!uY-0g008cS1gg009CS1hg009oS1ig00:[S1j!sI%;DS1k!s1&mS1l!s1%<VS1m!sm$!tp&2S1n!{&$=7S1o!sK%=`S1pO2S1qO3S1rQ!sy$Q!st$Q!sJ'>?S1sQ1p!si%t!s>%Q1s!s%-p!vQ%uO1S1vO1S1wO2S1xO3S1yg00>^S1z!s[$m!sy%?GS1{Q1aO1O2Q1xO3O3O3g00?eS1|O2Q1gQ1hQ1i!t^'!tg+!sl,Q1{!uM+}Q1yO3Q!u{'@Q!sF$bO2S1~!t,+Q1|!ut$A:S20Q1hO1!tC&AZS21!s7$g00B:S2!zN$!s+$g00BXS23Q10f4O2S24f2g00C6S25Q10O1O4f1Q!sF%3O2O4g00CTS26!sC$g00D2S27g00DVS28!s;'EAS29g00E`S2:Q2:g00F@S2;g00F`S2<Q!sQ&Q29Q!sG$Q!sB$GDS2=!tc%GoS2>!u[$3O2S2?g00HRS2@g00I9S2A!sA$8O2S2B!tb$I\S2CO7g00J<S2DQ2:O1Q27!t77Q!tN9Q!tI'J^S2E!s1%KAS2F!vJ$!t?%!#7+%2S2G!s9'C!s9+HO3Q2B!w7$KdS2IQ!u7&UO2S2JO4Q2CO7Q!tj^Q!u}$LKS2KQ2H!sw&S2L!szBg00M2S2M!t>WQ2@!u_'7O2S2N!u=+!s^@NQ2K!uu'=O2!s[&O7S2O!t{,!sh@E!s+$F!s+-NQ2GO3S2PQ!w0%!s<+B!{b$2I!s9-JO3!tB'8!s$%g00MV!t?,;O2S2Qg00N8f0!{X$NjS2Rg00ODS2Sg00OdS2TO2Q1@Q!s6$PDf0f2O2Q2TO3dg00Q!#4p$3f1O3O4S2Ui214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7!tD$!s%+_!#7U&]Q1Nf2f3O2f4!#8c%!#98%!s5$1!sQ$4f!#7I$!uN%!s]'Q1Nf4f5O2f6O2!s3%7!sJ%Nf4!z~$O3!#7f-!s+2124!s+$5!s+$6!s+$7f0f8f7f9f=f4f5f6f;O8i287__arith!uy$8i296__sat2!s6$9!tc3;f7O2f5!tX%;f6!tc';!|c&V!|{$QOS2W!s^0<f!~x$X!uF'<f!z{$YO2S2Z!sP$!#;%%Q1Mf0!#:]$=O2f=O3!#<s&L!sw&2XQ1MQ2Yf6O2S2[O!#=`+Q1[!sW,S2\!sZ'3!t/1!w^$=f9O2f0!t6;2XQ2\Q!u;&Z!u$$Q1Zf8!#<=$2]!s^&!t#+f0!ty5!#;I$!tJ1Nf=!tC<f<Q2\g00Qkf<Q1=Q1e!t>+!#?1&8O2Q!#=b-:!#=b5S2_!u8$!#9f$Q!#9]%!#9#%1O2S2`Q!#8{%!#5I;!~r-OO8Q2QQ2U!|S%!|G%!|>%!|6%!uQ$1!to&!uR$4!#B%%O2Q1>!zS/f0f>f<O!se%8!yx%O3!v|&!#>p&g00RNf<O1O6Q2]f1O6Q1Z!xd$=!sC%of8!v?$O3O6!y#'3!sA$SVQ2X!s_%[g00T7!y=$Q2^Q!v2%!s%,!#>&1!#?b$!#>,+g00TZS2a!s7$nQ17!#>>&3O2S2bO4S2cQ1xO3Q1qO3Q1tO3!sq1l!wI$cO!#?P$S2d!#@t4Q1vO2!sa6!sB%uO2S2e!#A-0wO1S2fO1O2!sZ22e!tV&!sn/~!#@/%!#@M1!#I+:6Q1`!#Gx4!#Ac/!s$'Q!#Af7!vb3Q!v]&}Q17Q2bO4!vO-2e!t|+!v922e!s/-!us$2fO2O3S2g!uW3tQ!s:%!s4'1q!tq3!#BR,!{n,!#BH$!{t$2O2f!s8+4f3Q!#B@'O4!|2D!#;s?!#;>$!#<]$bO2Q2GO3Q!#>c-!#?\aQ2@Q2G!srh!#=n-!#?>$FO2!#=h%G!#=]%!#AbK!#A0B!#3a/!#A6\P!#A'HP!w90!#?a+!#5%B!#>1$!#>%$!#=y6!#O0$b!#OV+2Q13f!#=Z1f5!#O%&!#>9-5O2!#6++4!#6+$4!#6+'!s?&!sd%6O2S2h!sI$Q2h!#>?$!#>3=!#>9@:f8f9f>!#>9%7f<O9!#7+0O6Q1MQ2Zf6O2g00U;Q2Xf6Q2Y!#6=+!#9I3`!|3a?!we$N!yr2g00U^!stVN!zh$?!#HS'iO6!#:YG\Q1Ag00VB!vh5!#Ai$!#:N14O6!#:P%UO2f0O6i2:1H!sC$:i2;3Hm!#Do$;i2<3Hlt!s3$<i2=3Hlo!s3$=i2>2HM!s2$>i2?2HB!s2$?i2@1!s1%@i2A3M!sV&Ai2B3Mhi!s3$B!zF-\Q1^Q1_Q1cQ1d!#Ay-Q2V!z$%=O2f;!#DZ?!uc'@!s+$A!s+$B!#]`+3Q13O3!s60!#_Q43Q!#_D03Q!#_203Q!#_&03Q!#^m03Q!#^X,3Q!#^C2!uP01Nf5!wA$Q!#Z~+Xf4!sP'=O2f5O3f1!st&4!u6&!#D87!st$7!#F9%j!sw00O2O2S2k!sz'7O3i2C1k!wJ$Cf2Q1U!su$!#Ck%2Rg00V_g00WEO2S2lQ2R!t4$!t%$mg00W!#:E$2g00XY!s1+YNO!w$$4Q!sY,!#Y1'2nO8f5f0O!#43$:f0O1!vS,4!wP74!wP24!wP24!wP24!wP24!wP/4!wP6!sO'5!tL75!tL25!tL25!tL25!tL25!tL/5!tL2!w~0!wt26!xm/7O3f!#He&6!tu/!#He<!xw$9!wt&oQ!xe,9!#Hq%C!w5&TO1S2p!sk,!tR%XO2!x-$m!#5y4!#?7$!#5~+!#:{E>!xt2q!#5w'!#4z8!#9&&!sX'f0!#4^$!ta$nO8f7!yY;6!wv26!wv26!wv26!wv26!wv/6!wv4!sM'7!t527!t527!t527!t527!t5/7!t50!y'1o!y'08!y'/9!y'-8!t^&!x~%B!xy32V!xo-;!xo+!ya%SO1S2r!s1$OO1S2s!tA'5Q1:O1!xwu2s!#ZL'!xoB2s!xj69!xj;8!wK28!wK28!wK28!wK/8!wK2!sK'9!s{29!s{29!s{29!s{/9!s{-!wW3!xF/:!xF/;!xF-:!tL&!xF%D!~A6=!~A&t!xP-!#T4&Cf8!x4$RO1S2u!s1$PO1S2v!xP-!#M>$HO1O1S2w!x]xv!x]Lv!x]6;!x];:!wP2:!wP2:!wP/:!wP0!sI';!si2;!si2;!si/;!si+!x91t!x90<!x9/=!x9-<!t:&!x9%E!x96?!x9&x!x9-?!x9+:!wu$QO1S2yQ2y!x1-;!w|xy!w|Ly!w|6=!w|;<!w%2<!w%/<!w%-!sG'=!sW2=!sW/=!sW&!wX1x!wX0>!wX/?!wX->!t$&!wX%G!wX6A!wX&z!wX-A!wX+<Q2vQ2u!|[46Q1F!#Vj,!w_su!w_Lu!w_6?!w_;>!vv/>!vv+!sE'?!sE/?!sE$!w;1z!w;0@!w;/A!w;-@!sn&!w;%I!w;6C!#G2$!w8,C!w8'S2{f>Q2sQ2r!w;02w!w1zr!w1Lr!w16A!w13!uw'K!uw,KQ!uJ$!#B\&2p!yd7J!yd~p!uYLp!uYEn2001000010211000!s'$!sF~!sFU1!sFUi2D1G!uo$Dg00Z3S2|Q1VQ1YO2g00ZS!s3%!x=$gQ1hg00[<Q1q!#b#,q!#c:&}Q2e!#`['O2S2}!#bS%!s/\!#aG,!#cW/!#WxKg00[hS2~!yG9iQ!s@;!#W`E!#I]+!sj]!#JY$B!zd-!srcD!srnE!srnG!srnI!sr-!s[LK!#|3,!s$/!#|<I!#3\$!#gM-XO2Q2N!#{m,!#]RE!#9f&0!#ZD1!#PN+!s;1B!s62D!s62E!s62G!s62!#:s+0!#Ur3O!$38'NQ1Xf1O!#c5-!#_3$3f1!#_3&!#bO$!#:j&2|Q1Nf3g00\LO2Q1Y!#:l&3O3ei2E2H!#Yo$Ei2F2Hc!s2$F!#;,$i2G1!s7%Go").
Qed.

Lemma byte_eq_mod : forall x y, (x mod 256 = y mod 256)%Z -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. exact H. Qed.

Lemma rep8_bytes : forall c, (0 <= c < 256)%Z ->
  word_to_le_bytes 8 (Z_to_bv 64 (c * M8)) = repeat (Z_to_bv 8 c) 8.
Proof.
  intros c Hc. unfold word_to_le_bytes. rewrite u_Z2bv by (unfold M8; lia).
  cbn [Z_to_le_bytes repeat]. rewrite !Z.shiftr_shiftr by lia. cbn [Z.add Pos.add Pos.succ].
  pose proof (M8_digit c) as D.
  repeat match goal with
  | |- (_ :: _) = (_ :: _) => f_equal
  | |- Z_to_bv 8 _ = Z_to_bv 8 _ => apply byte_eq_mod; rewrite (Z.mod_small c 256) by lia
  | |- [] = [] => reflexivity
  end.
  - rewrite <- (D 0%Z) at 2 by lia. rewrite Z.shiftr_0_r || (cbn [Z.mul]; rewrite Z.shiftr_0_r). reflexivity.
  - apply (D 1%Z); lia.
  - apply (D 2%Z); lia.
  - apply (D 3%Z); lia.
  - apply (D 4%Z); lia.
  - apply (D 5%Z); lia.
  - apply (D 6%Z); lia.
  - apply (D 7%Z); lia.
Qed.

Lemma step_or_at : forall segs regs pc mem rom w rd rs1 rs2 v,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op ALU_OR rd rs1 rs2, 4%Z) ->
  bv_eqb rd 0 = false ->
  v_or (getr regs rs1) (getr regs rs2) = v ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst (regupd regs rd v) (v_addi pc 4) mem rom).
Proof.
  intros segs regs pc mem rom w rd rs1 rs2 v Hf He Hd Hrd Hv.
  rewrite (step_or segs regs pc mem rom w rd rs1 rs2 Hf He Hd).
  rewrite Hrd, Hv. reflexivity.
Qed.

Ltac av_or F D vv tac :=
  chain_step;
  [ reflexivity
  | eapply step_or_at with (v := vv); [ exact F | reflexivity | exact D | reflexivity | gres; rwH; imm_norm; tac ]
  | step_simpl ]; vn.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
