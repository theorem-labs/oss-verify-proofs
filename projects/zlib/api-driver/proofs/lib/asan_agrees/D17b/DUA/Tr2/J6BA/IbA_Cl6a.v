(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS' repeat check and fill on the
   dsl ASan image. From the three NEEDBITS' ends: 17 (+0x1080) / 18 (+0x1104): len = 0, DROPBITS(here.bits), copy = 3 +
   BITS(3) / 11 + BITS(7), then s3 = S + 148 and s4 = S + 144 from the frame (+0x1120); 16 (+0x10a0): have (its shadow
   byte through s6), DROPBITS(here.bits), s9 = in_desc and s4 = S + 144 from the frame, have = 0 is "invalid bit length
   repeat" (+0x2278), else len = lens[have - 1] (its shadow byte), s3 = S + 148, copy = 3 + BITS(2). The check
   (+0x1128): s9 = in_desc again, have + copy > nlen + ndist is the same message (+0x1478); else the fill (+0x1174) keeps
   have in a3 and the count in a2 (lens[a3] = len, its shadow byte), stores have = a3 at the end (+0x11b8) and falls into
   the loop's check +0x11c4. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Cl2a IbA_Cl3a IbA_Cl4a IbA_Cl5a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

(* the check and the fill's trip head *)
Definition cl_K : Z := (addr! (AddrA.f_inflateBack + 0x1134)).
Definition cl_FH : Z := (addr! (AddrA.f_inflateBack + 0x1188)).
Definition clK_C : cfg := CFG [] [] [] [cl_K] [].
Definition clFH_C : cfg := CFG [] [] [] [cl_FH] [].
Definition clFJ_C : cfg := CFG [] [] [] [cl_FH; cl_J] [].
Definition tab_msg_rep : Z := AddrA.d_infback____str__5.   (* "invalid bit length repeat" *)

(** 17 and 18: len = 0, copy, DROPBITS, s3 / s4 from the frame *)
Section Fin.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits hb : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H19 : getr R 24 = zw hb.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhb : 0 <= hb <= 7.
  (* zlib 1.4 (                       ): +0x112c reloads s8 = &codes from frame 80 and s4 = nlen's shadow address from
     frame 32 (1.3.1: s3 = S + 148 from 232, s4 = S + 144 from 376) *)
  Hypothesis C80 : cell s6a_segs M (FA + 80) 8 (S + 1384).
  Hypothesis C32 : cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma r17_fin : hb + 3 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r17_D) M s6a_rom) (mkst R' (zw cl_K) M s6a_rom)
      /\ getr R' 11 = zw 0 /\ getr R' 12 = zw (hold / 2 ^ hb mod 2 ^ 3 + 3) /\ getr R' 27 = zw (hold / 2 ^ hb / 2 ^ 3)
      /\ getr R' 18 = zw (bits - hb - 3) /\ getr R' 24 = zw (S + 1384)
      /\ getr R' 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [10; 11; 12; 18; 24; 20; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb. unfold r17_D, cl_K.
    pose proof (Z.div_pos hold (2 ^ hb) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp.
    pose proof (Z.div_le_upper_bound hold (2 ^ hb) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 hb ltac:(lia) ltac:(lia)); nia)) as Du.
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132. rewrite shadow_of_div in R132. unfold SHB in R132.
    symexF s6a_segs clK_C 20%nat (@nil bool) [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (24, EVar 33%nat); (27, EVar 34%nat); (18, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^60)]
      NoRegions [FA; hb; hold; bits; S + 1384; (S + 148) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x108c))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F17" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F17" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F17" G end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G26-F17" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma r18_fin : hb + 7 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r18_D) M s6a_rom) (mkst R' (zw cl_K) M s6a_rom)
      /\ getr R' 11 = zw 0 /\ getr R' 12 = zw (hold / 2 ^ hb mod 2 ^ 7 + 11) /\ getr R' 27 = zw (hold / 2 ^ hb / 2 ^ 7)
      /\ getr R' 18 = zw (bits - hb - 7) /\ getr R' 24 = zw (S + 1384)
      /\ getr R' 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [10; 11; 12; 18; 24; 20; 27]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb. unfold r18_D, cl_K.
    pose proof (Z.div_pos hold (2 ^ hb) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp.
    pose proof (Z.div_le_upper_bound hold (2 ^ hb) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 hb ltac:(lia) ltac:(lia)); nia)) as Du.
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132. rewrite shadow_of_div in R132. unfold SHB in R132.
    symexF s6a_segs clK_C 20%nat (@nil bool) [RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (24, EVar 33%nat); (27, EVar 34%nat); (18, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^48); (37%nat, 2^60)]
      NoRegions [FA; hb; hold; bits; S + 1384; (S + 148) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1110))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F18" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F18" G end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G26-F18" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End Fin.
End FXG.
