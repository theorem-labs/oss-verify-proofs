(* unit-d            (ZC on ASan, W1 block 1e, part a): deflateInit_ ([a1115], 7 insns), the wrapper compress2 calls:
   `mv a7,a3; mv a6,a2; li a2,8; li a3,15; li a4,8; li a5,0; j deflateInit2_`, i.e. deflateInit2_(strm, level,
   Z_DEFLATED, MAX_WBITS, DEF_MEM_LEVEL, Z_DEFAULT_STRATEGY, version, stream_size). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EntA3.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition pcz_di2 : Z := AddrA.f_deflateInit2_.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition c2dij_C : cfg := CFG [] [] [] [pcz_di2] [].

(** deflateInit_'s seven instructions *)
Lemma c2_dij : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_dinit_) M s6a_rom) (mkst R' (zw pcz_di2) M s6a_rom)
    /\ getr R' 12 = zw 8 /\ getr R' 13 = zw 15 /\ getr R' 14 = zw 8 /\ getr R' 15 = zw 0
    /\ getr R' 16 = getr R 12 /\ getr R' 17 = getr R 13
    /\ (forall q, reg_in q [12; 13; 14; 15; 16; 17]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R.
  unfold pcz_dinit_, pcz_di2. symex_pc_lit.
  symexF s6a_segs c2dij_C 12%nat (@nil bool) (@nil (option expr))
    (@nil (Z * expr)) (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw AddrA.f_deflateInit_) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2DIJ" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  do 6 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-C2DIJ" k G end; fail ]
                 end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
