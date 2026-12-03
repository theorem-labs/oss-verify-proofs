(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                            (1 patches). The STORED arm's check, length store and end RE-WALKED on the both image: the check + 0x7bc, the copy loop's head + 0x7fc, the end + 0xc54, bad lengths + 0x9b4. Registers: hold x25, the shifted length pointer x19, the shadow base x23; the post of the check has the length in x20, put in x19 (from frame 328), left in x21 (from frame 376), the length's shadow address in x18. The end stores put, left and the mode (three stores); the bad-lengths path stores the msg and the mode (two). Every statement is RE-STATED. *)
(* ZIB_A, arm group Stored (g-residue,           ): the STORED arm's check and length store on the dsl ASan image, and
   its end (            the check +0x738 ((hold & 0xffff) ^ (hold >> 16) = 0xffff); passed: the shadow of state+92
   checked through s9 = (S + 108) >> 3, length = hold & 0xffff stored, s2 = put, s11 = S + 156, s10 = in_desc, on to the
   copy loop +0x77c, or to the end +0xa58 when length = 0; failed: strm->msg = "invalid stored block lengths",
   mode = BAD (+0x370), the head; the end: put stored, hold = bits = 0, mode = TYPE, s9 = in_desc, the head). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(* BOTH (b3): read off the both listing. The check + 0x7bc (65535 from frame 144; `bne` to + 0x9b4); the length
   cell's shadow byte through s2 = s3 + s7 (s3 = (S + 108) >> 3 since the arm's `mv s3,s11`); length = hold & 0xffff
   into s4 and stored through frame 408 (S + 108); left from frame 376 into s5; length = 0 jumps to the end + 0xc54;
   else put from frame 328 into s3, the copy loop's head + 0x7fc (out() and its descriptor are loaded at the call,
   not here). The end: put back to frame 328, left (s5) to frame 376, the mode's shadow byte (frame 384), hold =
   bits = 0, mode = TYPE (frame 64 through frame 392), the dispatch + 0x388. Bad lengths (+ 0x9b4): the msg (its
   shadow byte through frame 208, `lbu`; the pointer from frame 200), the mode's shadow, mode = BAD (frame 280
   through frame 392), the dispatch. *)
Definition sto_C : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x7fc)).
Definition sto_Z : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0xc54)).
Definition isC_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [sto_C; sto_Z] [].
Definition isD_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp] [].

Local Ltac elia := lazymatch goal with |- @ex _ _ => fail | |- _ => Z.to_euclidean_division_equations; lia end.

Section Chk.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold P LF : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 59.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis HP : 0 <= P < 2 ^ 63.
  Hypothesis HLF : 0 <= LF < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C144 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 144) 8 65535.
  Hypothesis C408 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 408) 8 (S + 108).
  Hypothesis C376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 LF.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 108) AmS AmS ltac:(lia)) as A92;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 108) ltac:(lia)) as R92; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R92; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R92, H23;
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** BOTH: passed, length <> 0: to the copy loop's head; s4 = the length, s3 = put (frame 328), s5 = left (frame
      376), s2 = the length cell's shadow address *)
  Lemma sto_chk_ok :
    Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> hold mod 2 ^ 16 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 P ->
    (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sto_C) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold mod 2 ^ 16) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw P /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw LF
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 19; 20; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H25 H19 H23 HFA HS HSa Hh HP HLF DS AmS ZS C144 C408 C376 Rf Rs Rsh.
    intros Hc Hz C328 W92. pre. unfold sto_E, sto_C. symex_pc_lit.
    symexF s6a_segs isC_C 30%nat [false; true; false]
      [RVal (ELit 65535); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (25, EVar 33%nat); (19, EVar 34%nat); (23, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^64); (36%nat, 2^63); (37%nat, 2^63)]
      NoRegions [FA; hold; (S + 108) / 2 ^ 3; LF; S + 108; P] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x7bc))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try side.
    all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc. all: try exact Hz.
    all: try elia.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHK" G end.
    exists R'. split.
    { symex_pc_lit.
      first [exact Hms
            | match type of Hms with context [Z_to_le_bytes 4 ?e] =>
                replace e with (hold mod 2 ^ 16) in Hms by (Z.to_euclidean_division_equations; lia); exact Hms end
            | match type of Hms with ?T => idtac "HMS-CHK" T end; fail]. }
    split; [symex_reg HR (20%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; Z.to_euclidean_division_equations; lia
                  | match goal with |- ?G => idtac "G20" G end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G18" G end; fail]|].
    fr_done Hfr.
  Qed.

  (** BOTH: passed, length = 0: to the end (+ 0xc54); s5 = left *)
  Lemma sto_chk_ok0 :
    Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> hold mod 2 ^ 16 = 0 ->
    (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sto_Z) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw LF
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 20; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H25 H19 H23 HFA HS HSa Hh HP HLF DS AmS ZS C144 C408 C376 Rf Rs Rsh.
    intros Hc Hz W92. pre. unfold sto_E, sto_Z. symex_pc_lit.
    symexF s6a_segs isC_C 30%nat [false; true; true]
      [RVal (ELit 65535); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (25, EVar 33%nat); (19, EVar 34%nat); (23, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^64); (36%nat, 2^63)]
      NoRegions [FA; hold; (S + 108) / 2 ^ 3; LF; S + 108] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x7bc))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try side.
    all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc. all: try exact Hz.
    all: try elia.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHK0" G end.
    exists R'. split.
    { symex_pc_lit.
      first [exact Hms
            | match type of Hms with context [Z_to_le_bytes 4 ?e] =>
                replace e with (hold mod 2 ^ 16) in Hms by (Z.to_euclidean_division_equations; lia); exact Hms end
            | match type of Hms with ?T => idtac "HMS-CHK0" T end; fail]. }
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** BOTH: failed: strm->msg = "invalid stored block lengths", mode = BAD, the dispatch. Two stores (the msg, the
      mode); hold, bits, have and the head's registers are untouched *)
  Lemma sto_chk_bad : forall (ZP : Z),
    0 < ZP < 2 ^ 59 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 504 <= ZP) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504 ->
    Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 208) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 48)) 1 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 200) 8 (ZP + 48) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) 1 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 280) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto1a.sto_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_infback____str__2))
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H25 H19 H23 HFA HS HSa Hh HP HLF DS AmS ZS C144 C408 C376 Rf Rs Rsh.
    intros ZP HZ HZa DZS DZF AmZ AmF Hc C208 ShZ C200 C384 Sh8 C392 Cbad WZ W8 Rz Rzsh. unfold BAD in Cbad.
    pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
    unfold SHB in RZ, R8, H23.
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ.
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS.
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 504 (ZP + 48) AmZ AmF ltac:(lia)) as AZF.
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ.
    pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 8) AmS AmF ltac:(lia)) as ASF.
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold sto_E, pcb_disp. symex_pc_lit.
    symexF s6a_segs isD_C 40%nat [true; true; true]
      [RVal (ELit 65535); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
       RVal (EVar 39%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (25, EVar 33%nat); (19, EVar 34%nat); (23, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^64); (36%nat, 2^60); (37%nat, 2^60);
       (38%nat, 2^60); (39%nat, 2^60)]
      NoRegions [FA; hold; (S + 108) / 2 ^ 3; LF; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); S + 8]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x7bc))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_sep.
    all: try side.
    all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHKB" G end.
    exists R'. split; [symex_pc_lit; unfold BAD; first [exact Hms | match type of Hms with ?T => idtac "HMS-CHKB" T end; fail]|].
    fr_done Hfr.
  Qed.
End Chk.

(** BOTH: the end (+ 0xc54): put back to its frame cell 328, left (s5) to its frame cell 376, the mode's shadow byte
    (frame 384), hold = bits = 0, mode = TYPE (frame 64 through frame 392), the dispatch *)
Lemma sto_end : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S P LF : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw LF ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 -> 0 <= P < 2 ^ 63 -> 0 <= LF < 2 ^ 64 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 P ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)) 1 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (S + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 64) 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE ->
  (forall x : word, FA + 328 <= bv_unsigned x < FA + 336 -> M x <> None) ->
  (forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sto_Z) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 328)) (Z_to_le_bytes 8 P)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 376))
                                      (Z_to_le_bytes 8 LF)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE))
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R FA S P LF H9 H21 HFA HS HSa HP HLF DS AmS AmF C328 C384 Sh8 C392 Cty W328 W376 W8 Rf Rs Rsh.
  unfold TYPE in Cty.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 8) AmS AmF ltac:(lia)) as ASF.
  unfold sto_Z, pcb_disp. symex_pc_lit.
  symexF s6a_segs isD_C 30%nat [true]
    [RVal (EVar 36%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 16191)]
    [(9, EVar 32%nat); (21, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^63)]
    NoRegions [FA; LF; shadow_of (S + 8); S + 8; P] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xc54))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-END" G end.
  exists R'. split; [symex_pc_lit; unfold TYPE; first [exact Hms | match type of Hms with ?T => idtac "HMS-END" T end; fail]|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
