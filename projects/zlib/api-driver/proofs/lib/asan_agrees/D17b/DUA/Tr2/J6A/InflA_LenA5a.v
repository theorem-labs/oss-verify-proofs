(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (1 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenA5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): LEN's slow path with        's LMEMA kit plugged in (J6A/InflMemS6a
   r2         ,            ): InflA_LenA4a.len_slowA's six memory hypotheses are lmemA_next, lmemA_upd_mode / _back /
   _length / _extra and lmemA_msg. Left as premises: the distance half's two statements (InflA_LenXa.lenext_nzA /
   lenext_ztailA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenA4a.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma len_slowAK : lenext_nzA -> lenext_ztailA ->
  forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG ->
  forall s c r R M,
    is_mode s = LEN -> (ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) ->                       
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) (mkW s c r) ->
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA7 v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (fa_ofA (ca_sp v) + 488) 8 (Z.shiftr (ca_S v + 108) 3) ->   (*             the 1.4 slot *)
    0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm LEN)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) R' M' pc'
      /\ res_frameN v (mkW s c r) M (arm_LEN ivar_16 (mkW s c r)) M'.
Proof.
  intros LNZ LZT v RNG C FP.
  exact (len_slowA v C RNG FP (lmemA_next v) (lmemA_upd_mode v) (lmemA_upd_back v) (lmemA_upd_length v)
           (lmemA_upd_extra v) (lmemA_msg v) LNZ LZT).
Qed.
End FXG.
