(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                 (md5         ) with the patch list                           (1 patches). CODELENS' repeat codes 17 / 18 after NEEDBITS RE-WALKED on the both image (B:L123675 .. L123685, B:L123717 .. L123726): no memory read (the ASan blocks reload two registers from the frame); the shift count is here >> 8 in x22 (IbA_Cl2a.cl_srl_here), here.bits in x20, hold x25, bits x21; one UBSan check (here.bits <= 63). cl_K = + 0x1290, cl_FH = + 0x12f4 (numbers). r17_fin and r18_fin are RE-STATED. The header's offsets and register names are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS' repeat check and fill on the
   dsl ASan image. From the three NEEDBITS' ends: 17 (+0x1080) / 18 (+0x1104): len = 0, DROPBITS(here.bits), copy = 3 +
   BITS(3) / 11 + BITS(7), then s3 = S + 148 and s4 = S + 144 from the frame (+0x1120); 16 (+0x10a0): have (its shadow
   byte through s6), DROPBITS(here.bits), s9 = in_desc and s4 = S + 144 from the frame, have = 0 is "invalid bit length
   repeat" (+0x2278), else len = lens[have - 1] (its shadow byte), s3 = S + 148, copy = 3 + BITS(2). The check
   (+0x1128): s9 = in_desc again, have + copy > nlen + ndist is the same message (+0x1478); else the fill (+0x1174) keeps
   have in a3 and the count in a2 (lens[a3] = len, its shadow byte), stores have = a3 at the end (+0x11b8) and falls into
   the loop's check +0x11c4. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl5a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

(* the check and the fill's trip head (BOTH) *)
Definition cl_K : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1290)).
Definition cl_FH : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x12f4)).
Definition clK_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_K] [].
Definition clFH_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_FH] [].
Definition clFJ_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_FH; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl2a.cl_J] [].
Definition tab_msg_rep : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_infback____str__5.   (* "invalid bit length repeat" *)

(** 17 and 18 (BOTH): len = 0, copy, DROPBITS; no memory read. here >> 8 is in s6 = x22 (the shift count), here.bits in
    s4 = x20 (IbA_Cl1a's decoded post) *)
Section Fin.
  Variables (M : word -> option byte) (R : bvmap 5 word) (hold bits c : Z).
  Hypothesis H22 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (c / 2 ^ 8).
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c).
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis Hc : 0 <= c < 2 ^ 32.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhb : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c <= 7.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.

  Lemma r17_fin : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c + 3 <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl3a.r17_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_K) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c mod 2 ^ 3 + 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c - 3)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H18 H19 H22 H26 Hc Hh Hhb.
    intros Hb. unfold r17_D, cl_K.
    pose proof (Z.div_pos hold (2 ^ code_bits c) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp.
    pose proof (Z.div_le_upper_bound hold (2 ^ code_bits c) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 (code_bits c) ltac:(lia) ltac:(lia)); nia)) as Du.
    assert (Srl : zalu ALU_SRL hold (c / 2 ^ 8) = hold / 2 ^ code_bits c) by (apply cl_srl_here; lia).
    symexF s6a_segs clK_C 20%nat [true] (@nil (option expr))
      [(22, EShr (EVar 32%nat) 8); (20, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^32); (33%nat, 8); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [c; code_bits c; hold; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x11c0))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F17" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F17" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F17" G end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G25-F17" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-F17" G end; fail]
           | fr_done Hfr].
  Qed.

  Lemma r18_fin : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c + 7 <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl5a.r18_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_K) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c mod 2 ^ 7 + 11)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c / 2 ^ 7) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits c - 7)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H18 H19 H22 H26 Hc Hh Hhb.
    intros Hb. unfold r18_D, cl_K.
    pose proof (Z.div_pos hold (2 ^ code_bits c) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp.
    pose proof (Z.div_le_upper_bound hold (2 ^ code_bits c) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 (code_bits c) ltac:(lia) ltac:(lia)); nia)) as Du.
    assert (Srl : zalu ALU_SRL hold (c / 2 ^ 8) = hold / 2 ^ code_bits c) by (apply cl_srl_here; lia).
    symexF s6a_segs clK_C 20%nat [true] (@nil (option expr))
      [(22, EShr (EVar 32%nat) 8); (20, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^32); (33%nat, 8); (34%nat, 2^64); (35%nat, 64)]
      NoRegions [c; code_bits c; hold; bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1268))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F18" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F18" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F18" G end; fail]|].
    split; [symex_reg HR (25%bv : reg) as A; rewrite A; rewrite ?Srl; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G25-F18" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-F18" G end; fail]
           | fr_done Hfr].
  Qed.
End Fin.
End FXG.
