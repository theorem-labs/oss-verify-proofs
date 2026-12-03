(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_dnoteA A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_SER_BLOOP : Z := (addr! (AddrAS.f_dsl_serialize + 0x1c4)).    



Definition ser_cellsA (m : mem) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) : Prop :=
  (zlength acc + n <= 4194304
   /\ rw_cells psegsAS m S [C8 (wz (fnv64 (acc ++ bz))); C8 (wz (zlength acc + n)); C4 (wz tr)])
  \/ (exists j, 0 <= j < n /\ zlength acc + j = 4194304
      /\ rw_cells psegsAS m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat j) bz))); C8 (wz (zlength acc + j)); C4 (wz 1)]).

 
Lemma nshz_valB : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

 
Lemma cap_ctr_landA : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land (Z.land (Z.b2z (0 <? Z.shiftr c 22) + -1) 18446744073709551615)
                     (Z.land (c + -4194304) 18446744073709551615)) = Z_to_bv 64 (c - 4194304).
Proof.
  intros c Hc. rewrite <- (H_serbytes.cap_ctr_bv c Hc). f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. reflexivity.
Qed.

 
Lemma shr_off : forall S o k, S mod 8 = 0 -> 0 <= S -> o = 8 * k -> 0 <= k ->
  Z.shiftr (S + o) 3 + SHB = Z.shiftr S 3 + SHB + k.
Proof.
  intros S o k H8 H0 Ho Hk. subst o.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_add by lia. lia.
Qed.



Lemma ser_cells_conv0A_K : forall (K : nat) (m' : mem) (A : Z) (bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> ser_cellsA m' A [] 0 bz n ->
  rw_cells psegsAS m' A [C8 (wz (fnv64 (firstn K bz))); C8 (wz (zlength (firstn K bz)));
                       C4 (wz (if zlength bz <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A bz n EK LEN [(ROOM & SC)|(j & Hj & CAP & SC)]; cbn [app] in SC.
  - change (zlength (@nil Z)) with 0 in ROOM, SC.
    rewrite firstn_all2 by lia.
    replace (zlength bz <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength; lia).
    replace (zlength bz) with (0 + n) by (unfold zlength; lia). exact SC.
  - change (zlength (@nil Z)) with 0 in CAP, SC.
    replace K with (Z.to_nat j) by lia.
    replace (zlength bz <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength; lia).
    replace (zlength (firstn (Z.to_nat j) bz)) with (0 + j) by (unfold zlength; rewrite length_firstn; lia). exact SC.
Qed.

Section SerLoopA.
  Context {rc : runConstT}.

   
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

   
  Lemma ser_loopA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS P n i : Z) (acc : list Z)
      (tr : Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= zlength acc <= 4194304 -> 0 <= i < n -> zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    shz psegsAS m P n -> mem_inv psegsAS m -> bytes_at psegsAS m P bs -> bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegsAS m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 : word),
       munch [(S, S + 20)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 y19 y20 y21 x22
                                 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_SER_REL) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (S + 8)) (wz (P + i)) (wz (QS + 1)) (wz 1099511628211)
                              (wz (zlength acc + 1 + i)) (wz (zlength acc + i - 4194304)) (wz QS) x17 x18 (wz S)
                              (wz (P + i)) (wz (n - i)) x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_SER_BLOOP) fc None m (seg_rom psegsAS)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL Hi Hc Hk SZP MI PB SZS SC RS RQS RP RPS K; [lia|].
    unfold A_SER_BLOOP, A_SER_REL in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZPh : id (shz psegsAS m P n)) by exact SZP. clear SZP.
    assert (SZSh : id (bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
     
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    -  
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (shr_off S 16 2) by lia. rewrite <- EQS.
      pose proof SZSh as SZS0. unfold id in SZS0.
      srd SZS0 2 (wa (QS + 2)).
      zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; rewrite ?Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.
      

      zstep. zstep.
      unfold id in SZPh.
      destruct (shz_read psegsAS m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPh ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite nshz_valB by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (P / 8 <= (P + i) / 8) by (apply Z.div_le_mono; lia).
        assert ((P + i) / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
      set (QP := Z.shiftr (P + i) 3 + SHB) in *.
      set (SPB := Z.shiftr P 3 + SHB) in *. set (NPB := Z.of_nat (nshz P n)) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QP) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QP) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      zstep.
      destruct (Z.eqb_spec ks 0) as [KZ|KN].
      1: (subst ks; zstep; if_false).
      2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_t K3; clear K3;
          zstep; zstep;
          rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
       
      all: pose proof SZSh as SZS0; unfold id in SZS0.
      all: srd SZS0 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
       
      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegsAS _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
       
      all: zstep.
       
      all: lazymatch goal with M : munch _ _ ?mf |- _ =>
             assert (SZS1 : bytes_at psegsAS mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                          repeat split; try exact I; lia]) end.
      all: srd SZS1 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
       
      all: zstep.
       
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
       
      1,3: brF_t Br; clear Br; zstep; zstep;
           eapply K; [exact MU| exact WM| exact MI|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
       
      all: brF_f Br; clear Br; zstep.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) acc tr bs); try eassumption; try lia.
      all: lazymatch goal with
           | |- shz _ _ _ _ => eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU]
           | |- bytes_at _ _ _ (repeat _ _) =>
               unfold id in SZSh; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.bytes_at_munch;
               [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                      repeat split; try exact I; lia]
           | |- forall _, _ =>
               intros m' y5 y11 y12 y13 y14 y15 y16 y17 y19 y20 y22 MU' WM' MI' SC';
               eapply K; [eapply munch_trans; [exact MU| exact MU']| eapply wmono_trans; [exact WM| exact WM']
                         | exact MI'| exact SC']
           end.
  Qed.

  

  Lemma ser_bytesA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS P n : Z) (acc : list Z) (tr : Z)
      (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= zlength acc <= 4194304 ->
    (0 < n -> shz psegsAS m P n) -> mem_inv psegsAS m -> bytes_at psegsAS m P bs ->
    bytes_at psegsAS m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegsAS m S [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 : word),
       munch [(S, S + 20)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 y19 y20 y21 x22
                                 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_SER_REL) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz P) (wz n) x22
                              (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_SER_BYTES) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL SZP MI PB SZS SC RS RQS RP RPS K.
    unfold A_SER_BYTES, A_SER_REL in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    assert (NR : 0 <= n < 2^47) by lia.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    -  
      brF_t K0. clear K0.
      zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      left. rewrite N0 in LEN |- *. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite app_nil_r, Z.add_0_r.
      split; [lia| exact SC].
    - brF_f K0. clear K0.
       
      zstep. zstep. zstep.
      rewrite (shr_off S 8 1) by lia. rewrite <- EQS.
      srd SZS 1 (wa (QS + 1)).
      zstep. zstep. if_false.
      

      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (cap_ctr_landA (zlength acc)) by lia. rewrite <- EQS.
      pose proof (ser_loopA (Z.to_nat n) Q RNG S QS P n 0 acc tr bs m F fc) as L0.
      rewrite !Z.add_0_r, Z.sub_0_r in L0.
      change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
      eapply L0; try eassumption; try lia.
      exact (SZP ltac:(lia)).
  Qed.
End SerLoopA.
