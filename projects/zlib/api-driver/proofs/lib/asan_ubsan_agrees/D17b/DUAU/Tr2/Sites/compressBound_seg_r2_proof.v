(*                              THE PROOF of the AU site sites/au/compressBound_seg_r2 (                                  ;
               ,    ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.compressBound_seg_r2_proof. The walk is the
   11-15 Both DUA/Sp/A11_segA.v cboundA (zlib 1.4: srl ; srl ; srl ; add ; add ; add ; add 13 ; sltu ; neg ; or ; ret), the
   same text as          's AU_A11 walk cboundAU; cbound_eqA (the stepper's sum is Deflate.compressBound_m for a 20-bit n) is
   restated (   ). No hypothesis. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import compressBound_seg_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** compressBound's sum as the stepper leaves it is the model's compressBound_m, for a 20-bit n (11-15 A11_segA.cbound_eqA) *)
Lemma cbound_eqA : forall slen, 0 <= slen < 2 ^ 20 ->
  slen + Z.shiftr slen 12 + (Z.shiftr slen 14 + Z.shiftr slen 25) + 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen.
Proof.
  intros slen H. unfold Deflate.compressBound_m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64.
  rewrite !Z.shiftr_div_pow2 by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  assert (B1 : 0 <= slen / 2 ^ 12 <= slen) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (B2 : 0 <= slen / 2 ^ 14 <= slen) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  assert (B3 : 0 <= slen / 2 ^ 25 <= slen) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  rewrite Z.mod_small by lia. lia.
Qed.

Theorem compressBound_seg_r2_proof {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : compressBound_seg_r2_stmt.
Proof.
  unfold compressBound_seg_r2_stmt. intros until x31. intros SR K. unfold A_COMPRESSBOUND.
  (* zlib 1.4: srl a1,a0,12 ; srl a2,a0,14 ; srl a3,a0,25 ; add a1,a0,a1 ; add a2,a2,a3 ; add a1,a1,a2 ; add a1,a1,13 ;
     sltu a0,a1,a0 ; neg a0,a0 ; or a0,a0,a1 ; ret: for a 20-bit n the sum does not wrap, so a0 is the sum *)
  do 10 zstep.
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS ?r _ _ _ _ _ _) =>
    lazymatch r with
    | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with (Deflate.compressBound_m n)
    | _ => idtac "CB-PROBE regs:"; idtac r; fail 1
    end end.
  2:{ rewrite <- (cbound_eqA n SR).
      assert (SBD14 : n <= n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 < 18446744073709551616).
      { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
      change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia.
      rewrite ?(Z.mod_small (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13))
        by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
      replace (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13 <? n) with false
        by (symmetry; apply Z.ltb_ge; lia).
      change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by (cbn; lia). rewrite ?Z.lor_0_l, ?Z.lor_0_r.
      reflexivity. }
  zstep. eapply K.
Qed.
