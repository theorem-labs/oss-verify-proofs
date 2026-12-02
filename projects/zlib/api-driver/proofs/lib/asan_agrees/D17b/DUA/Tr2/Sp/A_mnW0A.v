(*                           (             ,                   /       ,            1.c /    ): the r2 ASan
   (               ) edition of tree T's                       (                       , replay 0), by                 the
       rename map (D17b.AsanW -> D17b.DUA.Tr2.AsanW; D17b.D6A -> D17b.DUA.Tr2.D6A; D17b.DslSpec.{PenvA, ArmStmtA,
   SpineStmtA} -> D17b.DUA.Tr2; the image layer's D17b.DUA modules at their r2 D17b.DUA.Tr2 homes; tree T's D17b.DUA.Sp
   texts at D17b.DUA.Tr2.Sp; main's code constants from my r2 Sp/A_mnPcA). Statements and proofs otherwise word for word;
   image values by symbol plus offset (any change is named below). "Word for word" is a SOURCE fact only, not a compiled statement-SAME claim: tree T's
   world does not load beside r2's (            /        rule). The tree T header follows. *)
(* reloc14 fe6c27e2a763e36bd1d0ae76d3d92988 *)
(*        (J2-W, main() on ASan, segment M0, r0,           ): cli.c's main on the set-16 dsl ASan image, its prologue
   (       , frame 80, nine saves) and the argc test (        bne a0,s0): to         when argc = 2, to the usage
   diagnostic at         otherwise. The footprint twin of                            / main_to_P1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: StepF's zstep and the evtF branch tactics *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz z := (Z_to_bv 64 z).

Definition A_MN_ARGV : Z := A_mnPcA.AMAIN + 0x30.     (*        : ld s2,8(a1) *)
Definition A_MN_USAGE : Z := A_mnPcA.AMAIN + 0x198.   (*        : the usage diagnostic *)

(** main's prologue and argc test: the nine saves at usp - 128 (s0 := 2), then argc = 2 or not *)
Lemma A_mn_prologue : forall (RNG : footprint) (Q : machine_state -> Prop) (usp lo argc : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  stk psegs m lo (usp + -48) -> lo <= usp - 128 -> AddrA.img_hi <= lo -> usp <= 2 ^ 47 -> mem_inv psegs m ->
  0 <= argc < 2 ^ 31 ->
  rng RNG lo (usp + -48 - lo) ->
  (forall (j8 : list byte) m',
     rw_cells psegs m' (usp + -128) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegs m' lo (usp + -128) -> munch [(usp - 128, usp - 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     (argc = 2 ->
        evtF psegs RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 (wz 2) s1 (wz argc) a1 a2 a3 a4 a5 a6 a7
                                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz A_MN_ARGV) fc None m' (seg_rom psegs)))
     /\ (argc <> 2 ->
        evtF psegs RNG Q (MS (mkR ra (wz (usp + -128)) gp tp t0 t1 t2 (wz 2) s1 (wz argc) a1 a2 a3 a4 a5 a6 a7
                                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (wz A_MN_USAGE) fc None m' (seg_rom psegs)))) ->
  evtF psegs RNG Q (MS (mkR ra (wz (usp + -48)) gp tp t0 t1 t2 s0 s1 (wz argc) a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz A_mnPcA.AMAIN) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ST LO LOI SPB MI ARGC RSTK K.
  unfold A_MN_ARGV, A_MN_USAGE, A_mnPcA.AMAIN in *.
  pose proof (munch_refl [(usp - 128, usp - 48)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 80%nat ST.
  do 10 zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (MIx : mem_inv psegs mx) by assumption;
    destruct (K _ mx FR ST MU WM MIx) as [K2 KU] end.
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KC end.
  - zify_cond KC. rewrite ?unsigned_lit in KC by lia. apply KU. lia.
  - zify_cond KC. rewrite ?unsigned_lit in KC by lia. apply K2. lia.
Qed.
