(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi Require ZiSyncLemP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncLoopA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Local Ltac sh_atu E X a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; subst X; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iendFS.shb_off B); [Z.div_mod_to_equations;lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

 
Lemma shz0_prefixI : forall segs (m : mem) P len k, 0 <= P -> 8 * Z.of_nat k <= len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 segs m P len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro segs m (Z.shiftr P 3 + 2147450880) (repeat (Z_to_bv 8 0) k).
Proof.
  intros segs m P len k HP HK H. unfold shz0, u8ro, shadow_of, SHB in *.
  assert (NK : (k <= nshz P len)%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  replace (nshz P len) with (k + (nshz P len - k))%nat in H by lia.
  rewrite repeat_app in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma nshz_alI : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_litI : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

 
Lemma le4_recastI : forall (x : word) v, bv_unsigned x mod 2^32 = v mod 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le4 x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le4 (Z_to_bv 64 v).
Proof.
  intros x v E. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned x) 32) by lia. rewrite E.
  rewrite (Z_to_le_bytes_mod 4 v 32) by lia. symmetry. apply (Z_to_le_bytes_mod 4 v 64). lia.
Qed.

Lemma rw_C4_recastI : forall segs (m : mem) a (x : word) v, bv_unsigned x mod 2^32 = v mod 2^32 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m a [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 x] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m a [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 v)].
Proof.
  intros segs m a x v E H. unfold rw_cells, cells_at in *. cbn [cells_bytes cbytes] in *.
  rewrite <- (le4_recastI x v E). exact H.
Qed.

 
Lemma sx32_modI : forall G, 0 <= G < 2^32 -> bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 G)) mod 2^32 = G mod 2^32.
Proof.
  intros G HG. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.zext_sx32 G HG) as E. change 4294967295 with (Z.ones 32) in E.
  rewrite Z.land_ones in E by lia. rewrite E. rewrite (Z.mod_small G) by lia. reflexivity.
Qed.

 
Lemma sx32_ge4I : forall g, 0 <= g < 2^32 -> (4 <= bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 g)) <-> 4 <= g).
Proof.
  intros g Hg. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648.
  rewrite (Z.mod_small g) by lia. destruct (Z_lt_le_dec g 2147483648) as [Hs|Hs]; split; intros H; Z.div_mod_to_equations; lia.
Qed.

Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.
Section SearchA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  

  Definition isync_searchA : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (FR : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
           (S pv inp tin g SB : Z) (input : list Z)
           (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
       
      S mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> 0 < S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> 0 < pv -> (pv + 112 <= S \/ S + 7176 <= pv) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz inp)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz tin)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 156) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz g)] ->
      0 <= g < 2 ^ 32 -> 0 <= tin < 2 ^ 64 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes input) -> Forall (fun b => 0 <= b < 256) input -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input < 2 ^ 32 ->
      0 <= inp /\ inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input <= 2 ^ 47 ->
      (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input)) ->
      (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> 0 < inp) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 897 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv) 3 ->
      (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input)) ->
      (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of inp) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input)))) ->
       
      (forall (mX : mem) (G N : Z) (y5 y6 y7 y9 y12 y13 y14 y15 y16 y17 y18 y25 y26 y28 y29 y30 y31 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S + 156, S + 160); (pv, pv + 24)] m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.syncsearch_loop input g 0 = (G, N) -> 0 <= N <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input -> G <> 4 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 156) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz G)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX pv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (inp + N))] ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (pv + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input - N))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (pv + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (tin + N))] ->
         Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 y9 (wz pv) (wz (-3)) y12 y13 y14 y15 y16 y17 y18 x19 (wz S)
                    (wz 2147450880) x22 x23 x24 y25 y26 x27 y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x5fc))) fc None mX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
      (forall (mX : mem) (N : Z) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S + 156, S + 160); (pv, pv + 24)] m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m mX -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.syncsearch_loop input g 0 = (4, N) -> 0 <= N <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (S + 156) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz 4)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX pv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (inp + N))] ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (pv + 8) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength input - N))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS mX (pv + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (tin + N))] ->
          
         Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 y5 y6 y7 x8 y9 (wz pv) y11 y12 y13 y14 y15 y16 y17 (wz (pv + 16)) x19 (wz S)
                    (wz 2147450880) x22 x23 x24 (wz (Z.shiftr (pv + 16) 3 + 2147450880)) (wz (tin + N)) x27
                    y28 y29 y30 y31)
               FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x4a8))) fc None mX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz (pv + 8)) x12 x13
                 (wz (Z.shiftr (pv + 8) 3 + 2147450880)) x15 x16 x17 x18 x19 (wz S) (wz 2147450880) x22 x23 x24 x25
                 x26 x27 x28 x29 x30 x31)
            FR (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateSync + 0x368))) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  Lemma isync_searchA_ok : isync_searchA.
  Proof.
    unfold isync_searchA.
    intros RNG FR fc Q m S pv inp tin g SB input
      x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      MI S16 SM S0 PM P0 APS CNI CAI CTI CHV RG RT SZS PZS INB INR INL INA INSH IN0
      RS RSS RP RPS RIN RINS K3 K4.
    unfold amem_rng, HIGHMEM_LO, SHB in SM, PM.
    unfold shz0 in SZS. rewrite (nshz_alI S 7176) in SZS by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
    apply (shz0_prefixI psegsAUS m pv 112 3) in PZS; [| lia| cbn; lia].
    unfold shadow_of, SHB in SZS, RSS, RPS.
    assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 3 <= 17594333495296)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
    assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
    set (SVS := Z.shiftr S 3 + 2147450880) in *.
    assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
    set (SVP := Z.shiftr pv 3 + 2147450880) in *.
    assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
    assert (NL0 : 0 <= ZIface.zlength input) by (unfold ZIface.zlength; lia).
    pose proof (munch_refl [(S + 156, S + 160); (pv, pv + 24)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    zstep. zstep. sh_atu ESVP SVP pv 0. sh_rd PZS 0. zstep. zstep. if_false.
     
    sh_atu ESVP SVP (pv + 8) 1. sh_rd PZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. zstep. if_false.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 156) 19. sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. if_false.
     
    zstep. zstep. rewrite (zx32_litI (ZIface.zlength input)) by lia.
     
    assert (TAIL : forall (G N : Z) (y6 y9 y13 y17 y28 y29 y30 y31 : word),
      InflateSync.syncsearch_loop input g 0 = (G, N) -> 0 <= N <= ZIface.zlength input -> 0 <= G < 2 ^ 32 ->
      y17 = sx32 (wz G) -> y6 = wz N ->
      evtF psegsAUS RNG Q
        (MS (mkR x1 (wz SB) x3 x4 (wz (SVS + 19)) y6 (wz (ZIface.zlength input)) x8 y9 (wz pv) (wz (pv + 8))
                 (wz (S + 156)) y13 (wz (SVP + 1)) (wz SVP) (wz inp) y17 x18 x19 (wz S) (wz 2147450880) x22 x23 x24 x25
                 x26 x27 y28 y29 y30 y31)
            FR (Z_to_bv 64 (addr! (AddrAUS.f_inflateSync + 0x430))) fc None m (seg_rom psegsAUS))).
    { intros G N y6 y9 y13 y17 y28 y29 y30 y31 ESS RN RGG E17 E6. subst y17 y6.
       
      sh_rd SZS 19. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false. zstep.
       
      sh_rd PZS 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.land32_small N) by lia.
       
      zstep. unfold bv_ltu. rewrite ?unsigned_lit by lia. brF_f K0. clear K0.
       
      zstep. zstep. zstep. zstep.
      assert (EX : Z.lxor (Z.b2z (0 <? inp)) (Z.b2z (inp + N <? 1)) = 1).
      { destruct (Z.eq_dec inp 0) as [I0|I0].
        - assert (N0 : N = 0)
            by (destruct (Z_lt_le_dec 0 (ZIface.zlength input)) as [LP|LP]; [pose proof (IN0 LP); lia| lia]).
          subst inp N. reflexivity.
        - rewrite (proj2 (Z.ltb_lt 0 inp)) by lia. rewrite (proj2 (Z.ltb_ge (inp + N) 1)) by lia. reflexivity. }
      rewrite EX. brF_f K0. clear K0.
       
      sh_rd PZS 0. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. sh_atu ESVP SVP (pv + 16) 2. sh_rd PZS 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.land32_small N) in CNI, CTI by lia.
      apply (rw_C4_recastI _ _ _ _ (ZIface.zlength input - N) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.avail_sub_mod _ _ RN INL)) in CAI.
      apply (rw_C4_recastI _ _ _ _ G (sx32_modI G RGG)) in CHV.
      if_cases KG4; zify_cond KG4.
      -  
        assert (G4 : G <> 4) by (intros E; apply KG4; rewrite E; reflexivity).
        zstep. zstep. apply evtF_done.
        eapply K3; [exact MU| exact WM| exact MI| exact ESS| exact RN| exact G4| exact CHV| exact CNI| exact CAI
                   | exact CTI].
      -  
        assert (EG4 : G = 4) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.got_eq4 G RGG KG4). subst G.
        apply evtF_done.
        rewrite ?(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.land32_small N) by lia.
        replace (SVP + 2) with (Z.shiftr (pv + 16) 3 + 2147450880)
          by (pose proof ESVP as E'; unfold id in E'; subst SVP; rewrite !Z.shiftr_div_pow2 by lia;
              change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        eapply K4; [exact MU| exact WM| exact MI| exact ESS| exact RN| exact CHV| exact CNI| exact CAI| exact CTI]. }
    if_cases KL; zify_cond KL.
    {  
      assert (EL : input = []) by (destruct input; [reflexivity| unfold ZIface.zlength in *; cbn [length] in *; lia]).
      zstep. eapply (TAIL g 0); [rewrite EL; reflexivity| lia| lia| reflexivity| reflexivity]. }
     
    zstep. zstep. if_cases KG; zify_cond KG.
    {  
      assert (G4 : 4 <= g) by (apply (proj1 (sx32_ge4I g RG)); lia).
      destruct input as [|b rest] eqn:EI; [exfalso; unfold ZIface.zlength in KL; cbn [length Z.of_nat] in KL; lia|].
      zstep.
      eapply (TAIL g 0); [cbn [InflateSync.syncsearch_loop]; rewrite (proj2 (Z.ltb_ge g 4)) by lia; reflexivity
                         | lia| lia| reflexivity| reflexivity]. }
    assert (G3 : g <= 3) by (destruct (Z_lt_le_dec g 4) as [Hl|Hl]; [lia| exfalso; apply (proj2 (sx32_ge4I g RG)) in Hl; lia]).
    rewrite (Stdio_pure.sx32_small g) by lia.
    pose proof (IN0 ltac:(lia)) as INP.
     
    zstep. brF_f K0. clear K0.
     
    zstep. zstep. zstep. rewrite ?(lxor_ones64 inp) by lia. zstep.
    assert (T4 : bv_unsigned (wz (18446744073709551615 - inp)) = 2 ^ 64 - 1 - inp)
      by (rewrite unsigned_lit by lia; lia).
    eapply (A_isyncLoopA.isearch_loopA) with (m := m) (inp := inp) (input := input) (j := 0) (g := g);
      try (first [exact INB| exact INR| exact INL| exact INSH| exact INA| exact RIN| exact RINS| exact T4]);
      [reflexivity| lia| lia| ].
    intros G N y9 y13 y31 ESS. change (skipn (Z.to_nat 0) input) with input in ESS.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ ESS ltac:(lia)) as (RGG & RNN).
    eapply (TAIL G N).
    - exact ESS.
    - clear - RNN. lia.
    - clear - RGG. lia.
    - rewrite (Stdio_pure.sx32_small G) by (clear - RGG; lia). reflexivity.
    - reflexivity.
  Qed.
End SearchA.
