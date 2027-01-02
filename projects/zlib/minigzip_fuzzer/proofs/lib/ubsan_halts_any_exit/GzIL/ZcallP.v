(*         2026-11-02 (HNE-2 plain P4b, gzio): updatewindow's ZALLOC call, through gzio's zcalloc, to malloc's entry.
   updatewindow + 0x4c (FL_A_ZW) is `jalr ra, 0(a3)` with a3 = strm->zalloc = zcalloc, a1 = 1 << wbits, a2 = 1
   (ICall6p.inflate_fl_W's hand-over). gzio's zcalloc (4 instructions; the dsl's called           , so the line has no
   walk of it) is a0 := (a2 * a1) mod 2^32, then `j malloc`. The run ends at malloc's entry with ra = updatewindow +
   0x50 (FL_A_ZB, where ICall6Bp / ICallN6p resume) and a0 = the size. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflCtx6p InflArmLib6p FlInf6p.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition ilZc : cfg := CFG [] [] [] [AddrP.f_malloc] [].

Lemma zcalloc_to_malloc : forall R M (sz : Z),
  getr R 13 = zw AddrP.f_zcalloc -> getr R 11 = zw sz -> getr R 12 = zw 1 -> 0 <= sz < 2 ^ 32 ->
  exists R',
    msteps DPImg.psegs (mkst R (Z_to_bv 64 FL_A_ZW) M s6p_rom) (mkst R' (Z_to_bv 64 AddrP.f_malloc) M s6p_rom)
    /\ getr R' 10 = zw sz /\ getr R' 1 = zw FL_A_ZB
    /\ (forall rg, reg_in rg [1; 10]%bv = false -> getr R' rg = getr R rg).
Proof.
  intros R M sz G13 G11 G12 Hsz.
  symex DPImg.psegs ilZc 8%nat (@nil bool) (@nil (option expr))
    [(13, ELit AddrP.f_zcalloc); (11, EVar 32%nat); (12, ELit 1)] [(32%nat, 2 ^ 32)] NoRegions [sz] NoVals F0 F0'
    (mkst R (Z_to_bv 64 FL_A_ZW) M s6p_rom) R' HR' Hfr Hms.
  all: try arm_side.
  all: try match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTZ" G end.
  exists R'. split; [by_run Hms|].
  symex_reg HR' (10%bv : reg) as Q10. symex_reg HR' (1%bv : reg) as Q1.
  split; [rewrite Q10; f_equal; rewrite ?Z.mul_1_l, ?Z.mul_1_r, ?Z.mod_small by lia; first [reflexivity | lia | idtac "Q10" ] |].
  split; [rewrite Q1; reflexivity|].
  fr_weak Hfr.
Qed.

End FXG.
