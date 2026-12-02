(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_En3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the entry, part 3 (+0x25c .. +0x278;             ), inflate.c's
   `if (state->mode == TYPE) state->mode = TYPEDO;` (s_entryM):
   - ia_en3_t: mode = TYPE: behind s6's shadow check, state->mode := frame 488 - 17 = TYPEDO;
   - ia_en3_n: mode <> TYPE: straight to en_C. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(* the CONST slots' start (add a2, s2, 32) *)
Definition en_C : Z := (addr! (AddrA.f_inflate + 0x270)).

Section En3.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S mode : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw (shadow_of (S + 8)).
  (* zlib 1.4 (                 ): the test is `bne a1, a3` (a1 = mode, a3 = TYPE); the TYPEDO store goes through a1 *)
  Hypothesis H12 : getr R 11 = zw mode.
  Hypothesis H14 : getr R 13 = zw TYPE.
  Hypothesis HFA : 2 ^ 20 <= FA < 2 ^ 47.
  Hypothesis HS : 0 < S /\ S + 7176 <= 2 ^ 47.
  Hypothesis Hmode : HEAD <= mode <= SYNC.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 536 <= S.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 536.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ia_en3_t : mode = TYPE ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw en_T) M s6a_rom)
                       (mkst R1 (zw en_C) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPEDO)) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R1 q = getr R q).
  Proof using H9 H7 H22 H12 H14 HFA HS Hmode DSF ZS C488 WS Rf Rs Rsh.
    intros ET. rewrite ET in H12. rewrite shadow_of_div in H22. unfold TYPE in H12, H14. unfold BAD in C488.
    unfold en_T, en_C, TYPEDO. symex_pc_lit.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x270))] []) 14%nat [false; true]
      [RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (1, EAdd (EVar 33%nat) (ELit 8)); (30, EAdd (EShr (EAdd (EVar 33%nat) (ELit 8)) 3) (ELit 2147450880));
       (11, ELit 16191); (13, ELit 16191)]
      [(32%nat, 2^47); (33%nat, 2^47)]
      NoRegions [FA; S]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x254))) M s6a_rom) R1 HR Hfr Hms.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN3T" G end.
    exists R1. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN3T" T end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma ia_en3_n : mode <> TYPE ->
    exists R1, mstepsF s6a_segs RNG (mkst R (zw en_T) M s6a_rom) (mkst R1 (zw en_C) M s6a_rom)
      /\ (forall q, getr R1 q = getr R q).
  Proof using H12 H14 Hmode S.
    intros NT. unfold TYPE in H14, NT. unfold HEAD, SYNC in Hmode.
    unfold en_T, en_C. symex_pc_lit.
    symexF s6a_segs (CFG [] [] [] [(addr! (AddrA.f_inflate + 0x270))] []) 9%nat [true] (@nil (option expr))
      [(11, EVar 32%nat); (13, ELit 16191)] [(32%nat, 2^32)] NoRegions [mode] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x254))) M s6a_rom) R1 HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- context [mstepsF] => idtac | |- ?G => idtac "LEFT-EN3N" G end.
    exists R1. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EN3N" T end; fail]|].
    intros q. apply Hfr. reflexivity.
  Qed.
End En3.
End FXG.
