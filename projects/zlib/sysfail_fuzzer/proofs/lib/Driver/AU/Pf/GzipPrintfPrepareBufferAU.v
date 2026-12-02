(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Section Buffer.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a6 a7 s4 s8 t3 t4 t5 t6 : word).
  Variables (F : bvmap 5 word) (fc : bv 32) (m : mem) (p base next av n A VA : Z).
  Local Notation wz := (Z_to_bv 64).
  Local Notation D := (next + av).
  Local Definition entry :=
    MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz av) a1 a2 a3 a4 (wz (p+144)) a6 a7
          (wz VA) (wz A) s4 (wz (p+40)) (wz (p+136)) (wz (p+48)) s8 (wz SHB) (wz (shadow_of (p+40))) (wz (shadow_of (p+136))) t3 t4 t5 t6)
          F (wz (AddrAUS.f_gzvprintf + 0x328)) fc None m (seg_rom psegsAUS).
  Local Definition ready (w4 w5 w6 : word) (m' : mem) :=
    MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz n) (wz A) (wz VA) w4 w5 w6 a7
          (wz VA) (wz A) s4 (wz (p+40)) (wz D) (wz (p+48)) s8 (wz SHB) (wz (shadow_of (p+40))) (wz (shadow_of (p+136))) t3 t4 t5 t6)
          F (wz (AddrAUS.f_gzvprintf + 0x3e8)) fc None m' (seg_rom psegsAUS).

  Theorem prepare (sh : Z) (prefix : list byte) (b : byte) :
    0 <= p -> p+248 <= 2^47 -> 0 < base <= next -> 0 <= av < 2^32 -> 1 <= n < 2^31 -> D+n <= 2^47 ->
    (p+248 <= D \/ D+n <= p) -> (shadow_of (p+40)+1 <= D \/ D+n <= shadow_of (p+40)) ->
    0 <= sh <= 7 -> (sh=0 \/ (D+n-1) mod 8 < sh) ->
    rw_cells psegsAUS m (p+48) [C8 (wz base)] ->
    rw_cells psegsAUS m (p+136) [C8 (wz next)] -> rw_cells psegsAUS m (p+40) [C4 (wz n)] ->
    (forall x, x=40 \/ x=48 \/ x=136 -> ov_read_bytes psegsAUS m (wa (shadow_of (p+x))) 1 = Some [Z_to_bv 8 0]) ->
    (forall x, x=40 \/ x=48 \/ x=136 -> rng RNG (shadow_of (p+x)) 1) ->
    ov_read_bytes psegsAUS m (wa (shadow_of (D+n-1))) 1 = Some [Z_to_bv 8 sh] ->
    rng RNG (shadow_of (D+n-1)) 1 -> rng RNG p 248 -> rng RNG D n ->
    rw_cells psegsAUS m D [CB (Z.to_nat (n-1)) prefix] -> rw_cells psegsAUS m (D+n-1) [C1 b] ->
    mem_inv psegsAUS m ->
    (forall m' w4 w5 w6, munch [(D+n-1,D+n)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      rw_cells psegsAUS m' D [CB (Z.to_nat n) (prefix ++ [Z_to_bv 8 0])] ->
      evtF psegsAUS RNG Q (ready w4 w5 w6 m')) ->
    evtF psegsAUS RNG Q entry.
  Proof.
    intros p0 ptop nx0 avbound size top sep shsep sbound ok base_cell next_cell size_cell shadows sr dest ds state dr prior tail mi continuation.
    pose proof (shadows 40 ltac:(tauto)) as sh40. pose proof (shadows 48 ltac:(tauto)) as sh48.
    pose proof (shadows 136 ltac:(tauto)) as sh136. clear shadows.
    pose proof (sr 40 ltac:(tauto)) as s40. pose proof (sr 48 ltac:(tauto)) as s48.
    pose proof (sr 136 ltac:(tauto)) as s136. clear sr.
    unfold entry, ready, shadow_of in *.
    assert (shbounds : forall x, 0 <= x < 2^47 -> 0 <= Z.shiftr x 3 + SHB < 2^47).
    { intros x bounds. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
    pose proof (shbounds (p+48) ltac:(lia)) as b48. pose proof (shbounds (p+136) ltac:(lia)) as b136.
    pose proof (shbounds (p+40) ltac:(lia)) as b40. pose proof (shbounds (D+n-1) ltac:(lia)) as bd.
    do 3 zstep. zstep. if_false. zstep. zstep. if_false.
    zstep. zstep.
     
    zstep. rewrite (proj2 (Z.ltb_lt 0 base) ltac:(lia)).
    zstep. rewrite (proj2 (Z.ltb_ge next 1) ltac:(lia)).
    zstep. if_false.
    zstep. zstep. rewrite (proj2 (Z.ltb_ge next base) ltac:(lia)).
    zstep. assert (sign : Z.lxor (next-base) 9223372036854775808 = next-base + 2^63)
      by (change 9223372036854775808 with (2^63); rewrite zb_lxor_sign, Z.mod_small by lia; reflexivity).
    rewrite sign. rewrite (proj2 (Z.ltb_ge (next-base+2^63) (0+9223372036854775808)) ltac:(lia)).
    do 3 zstep. if_false.
    zstep. zstep. brF_f c. clear c.
    zstep. rewrite (proj2 (Z.ltb_lt 0 next) ltac:(lia)).
    zstep. rewrite (proj2 (Z.ltb_ge (next+av) 1) ltac:(lia)).
    zstep. zstep. if_false.
    zstep. zstep. if_false. zstep. try rewrite sx32_small by lia.
    zstep. replace (base + (next-base)) with next by lia.
    zstep. do 3 zstep. rewrite (Z.mod_small (n + -1) 4294967296) by lia.
    zstep. replace (next+av+(n + -1)) with (D+n-1) by lia.
    zstep. brF_f c. clear c.
    zstep. rewrite (proj2 (Z.ltb_ge (D+n-1) 1) ltac:(lia)).
    do 2 zstep. if_false. zstep. brF_f c. clear c.
    do 3 zstep. zstep.
    assert (finish : forall w2 w3 w4 w5 w6, evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (D+n-1)) (sxb (Z_to_bv 8 sh)) w2 w3 w4 w5 w6 a7
            (wz VA) (wz A) s4 (wz (p+40)) (wz D) (wz (p+48)) s8 (wz SHB) (wz (Z.shiftr (p+40) 3+SHB))
            (wz (Z.shiftr (p+136) 3+SHB)) t3 t4 t5 t6)
           F (wz (AddrAUS.f_gzvprintf+0x3cc)) fc None m (seg_rom psegsAUS))).
    { intros w2 w3 w4 w5 w6. pose proof (munch_refl [(D+n-1,D+n)] m) as mu. pose proof (wmono_refl psegsAUS m) as wm.
      zstep.
      lazymatch type of mu with munch _ _ ?mf =>
        assert (after_shadow : ov_read_bytes psegsAUS mf (wa (Z.shiftr (p+40) 3+SHB)) 1 = Some [Z_to_bv 8 0])
          by (rewrite ov_rdn, rdn_unfold in sh40 |- *; unfold mrd; rewrite mu;
              [exact sh40|cbn [outside fst snd]; rewrite wa_unsigned by lia; lia])
      end.
      zstep. zstep. if_false. zstep. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. do 3 zstep.
      eapply continuation; try eassumption.
      replace (Z.to_nat n) with (cells_size [CB (Z.to_nat (n-1)) prefix; C1 (Z_to_bv 8 0)]) by (cbn [cells_size csize]; lia).
      replace (prefix ++ [Z_to_bv 8 0]) with (cells_bytes [CB (Z.to_nat (n-1)) prefix; C1 (Z_to_bv 8 0)]) by (cbn [cells_bytes cbytes]; reflexivity).
      change [CB (cells_size [CB (Z.to_nat (n-1)) prefix; C1 (Z_to_bv 8 0)]) (cells_bytes [CB (Z.to_nat (n-1)) prefix; C1 (Z_to_bv 8 0)])]
        with ([] ++ [CB (cells_size [CB (Z.to_nat (n-1)) prefix; C1 (Z_to_bv 8 0)]) (cells_bytes [CB (Z.to_nat (n-1)) prefix; C1 (Z_to_bv 8 0)])] ++ []).
      apply rw_cells_merge. cbn [app]. apply (proj2 (Startup_kit.rw_cells_app psegsAUS _ _ [_] _)). split; [eassumption|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. replace (next+av+(n-1)) with (D+n-1) by lia. eassumption. }
    destruct (Z.eq_dec sh 0) as [->|partial].
    - if_false. apply finish.
    - rewrite Shadow.sxb_sval, Shadow.sval_lit by lia. brF_t c. clear c. zstep. rewrite Shadow.land7_mod. zstep.
      assert (lt : (D+n-1) mod 8 < sh) by tauto.
      assert (bound : 0 <= (D+n-1) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
      unfold bv_lts. rewrite !Shadow.signed_lit_small64 by lia. rewrite (proj2 (Z.ltb_lt _ _) lt).
      rewrite Shadow.sxb_sval, Shadow.sval_lit in finish by lia. apply finish.
  Qed.
End Buffer.
