(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_serbytesF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).
Lemma nshz_valF : forall P len, 0 <= P -> 0 < len ->
  Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.
Lemma shr_offF : forall S o k, S mod 8 = 0 -> 0 <= S -> o = 8 * k -> 0 <= k ->
  Z.shiftr (S + o) 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB
  = Z.shiftr S 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + k.
Proof.
  intros S o k H8 H0 Ho Hk. subst o.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_add by lia. lia.
Qed.
Section SerBytesF.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.
  Lemma ser_loopF : forall (k : nat) (Q : machine_state -> Prop)
      (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (S QS P n i : Z) (acc : list Z) (tr : Z)
      (bs : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 ->
    QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc <= 4194304 -> 0 <= i < n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P bs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m QS
      (repeat (Z_to_bv 8 0) 3) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64
                        (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + i));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 tr)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 20 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG QS 3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
      (Z.shiftr P 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
      (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n)) ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S, S + 20)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.ser_cellsF m' S acc tr (map bv_unsigned bs) n ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_ser_bytes + 0x10c))) fc None m'
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 QS)
            (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + 1 + i))
            (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + i - 4194304)) x8 x9
            (Z_to_bv 64 S) (Z_to_bv 64 P) (Z_to_bv 64 (n - i)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 (P + i))
            (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 (QS + 1))
            (Z_to_bv 64 (Z.b2z (0 <? P))) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Z_to_bv 64 1099511628211)
            (Z_to_bv 64 (P + i)) x30 x31)
         F (Z_to_bv 64 (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_ser_bytes + 0x74))) fc None m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL Hi Hc Hk SZP MI PB SZS SC RS RQS RP RPS K; [lia|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.ser_cellsF in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZPh : id (shz psegsAUS m P n)) by exact SZP. clear SZP.
    assert (SZSh : id (bytes_at psegsAUS m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    -
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (shr_offF S 16 2) by lia. rewrite <- EQS.
      pose proof SZSh as SZS0. unfold id in SZS0.
      srd SZS0 2 (wa (QS + 2)).
      zstep. zstep. if_false.
      zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(first [ lia
                              | (Z.div_mod_to_equations; lia)
                              | (change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                                 Z.div_mod_to_equations; lia) ]).
      clear K0.
      zstep. brF_f K1. clear K1.
      zstep. zstep. rewrite (ptr_guard_xor P (P + i)) by lia.
      zstep. brF_f K2. clear K2.
      zstep. brF_f K3. clear K3.
      zstep. zstep.
      unfold id in SZPh.
      destruct (shz_read psegsAUS m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPh ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite nshz_valF by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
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
          zstep; brF_t K4; clear K4;
          zstep; zstep;
          rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
      all: pose proof SZSh as SZS0; unfold id in SZS0.
      all: srd SZS0 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegsAUS _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      all: zstep.
      all: lazymatch goal with MUH : munch _ _ ?mf |- _ =>
             assert (SZS1 : bytes_at psegsAUS mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh;
                   eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact MUH| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                            repeat split; try exact I; lia]) end.
      all: srd SZS1 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      all: zstep.
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      1,3: brF_f Br; clear Br; zstep;
           eapply K; [exact MU| exact WM| exact MI|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
      all: brF_t Br; clear Br.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) acc tr bs); try eassumption; try lia.
      all: lazymatch goal with
           | |- shz _ _ _ _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
               [lia| lia| lia| exact BAND| exact SZPh| exact MU]
           | |- bytes_at _ _ _ (repeat _ _) =>
               unfold id in SZSh;
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;
               [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                      repeat split; try exact I; lia]
           | |- forall _, _ =>
               intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' SC';
               eapply K; [eapply munch_trans; [exact MU| exact MU']| eapply wmono_trans; [exact WM| exact WM']
                         | exact MI'| exact SC']
           end.
  Qed.
  Lemma dsl_ser_bytes_specA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp S P n : Z)
      (acc : list Z) (tr : Z) (bs : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= S -> S + 20 <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 acc));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8
         (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc));
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 tr)] ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc <= 4194304 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    Z.of_nat (length bs) = n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P bs ->
    (P + n <= S \/ S + 20 <= P) ->
    (0 < n -> 0 < P /\ P + n <= 2^47
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo ->
    (sp <= S \/ S + 20 <= lo) -> (sp <= P \/ P + n <= lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 20 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 3 ->
    (0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P)
                   (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.dsl_ser_bytes_postA
         x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp S P n acc tr bs lo m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S)
            (Z_to_bv 64 P) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.A_DSL_SER_BYTESF) fc None m
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31.
    intros S8 SH S47 SC ACL SZS LEN PB APART HP MI ST LO LOA SEPS SEPP SHB0 FSTK FIMG RS RQS FP.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    unfold shadow_of in SZS, RQS.
    set (QS := Z.shiftr S 3 + SHB) in *. assert (EQS : QS = Z.shiftr S 3 + SHB) by reflexivity. clearbody QS.
    assert (QS3 : QS + 3 <= S).
    { rewrite EQS. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (QS0 : SHB <= QS) by (rewrite EQS; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (QSW : QS + 3 <= sp - 16).
    { rewrite EQS. unfold SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20); (sp - 16, sp)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZSh : id (bytes_at psegsAUS m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS.
    assert (HPh : id (0 < n -> 0 < P /\ P + n <= 2^47 /\ shz psegsAUS m P n)) by exact HP. clear HP.
    pose proof (munch_refl [(S, S + 20); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.A_DSL_SER_BYTESF.
    zstep. carve_frame 16%nat ST. zstep.
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    -
      brF_t K0. clear K0.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.dsl_ser_bytes_postA.
      do 17 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      split.
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.ser_cellsF. left.
        rewrite N0 in LEN |- *. destruct bs; [| cbn [length] in LEN; lia]. cbn [map]. rewrite app_nil_r, Z.add_0_r.
        split; [lia| exact SC]. }
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split.
      { unfold shadow_of. rewrite <- EQS. unfold id in SZSh.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;
          [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside]; repeat split; try exact I; lia]. }
      intros NP. lia.
    - assert (NPOS : 0 < n) by lia.
      unfold id in HPh. destruct (HPh NPOS) as (P0 & P47 & SZP).
      destruct (FP NPOS) as (RP & RPS). unfold shadow_of in RPS.
      assert (SZPh : id (shz psegsAUS m P n)) by exact SZP.
      assert (NR : 0 <= n < 2^47) by lia.
      brF_f K0. clear K0.
      zstep. zstep. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.USpTac.land7_mod8 S) by lia. brF_f K1. clear K1.
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (shr_offF S 8 1) by lia. rewrite <- EQS.
      lazymatch goal with MUH : munch _ m ?mf |- _ =>
        assert (SZS1 : bytes_at psegsAUS mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh;
              eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact MUH| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                       repeat split; try exact I; lia]);
        assert (SZP1 : shz psegsAUS mf P n)
          by (unfold id in SZPh;
              eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
              [lia| lia| lia| exact BAND| exact SZPh| exact MUH]) end.
      srd SZS1 1 (wa (QS + 1)).
      zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_serbytes.cap_ctr_bv (zlength acc)) by lia. rewrite <- EQS.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
        pose proof (ser_loopF (Z.to_nat n) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.dsl_ser_bytes_postA
                      x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp S P n acc tr bs lo m)
                      RNG S QS P n 0 acc tr bs m1 F fc) as L0 end.
      rewrite !Z.add_0_r, Z.sub_0_r in L0.
      change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
      eapply L0; try eassumption; try lia.
      intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU' WM' MI' SC'.
      lazymatch type of MU' with munch _ ?m1 _ =>
        assert (SZS2 : bytes_at psegsAUS m' QS (repeat (Z_to_bv 8 0) 3))
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch;
              [exact SZS1| exact MU'| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                       repeat split; try exact I; lia]);
        assert (SZP2 : shz psegsAUS m' P n)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch;
              [lia| lia| lia| exact BAND1| exact SZP1| exact MU']);
        clear SZS1 SZP1;
        transport_after_call psegsAUS m1 m' MU' WM' end.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serbytesF.dsl_ser_bytes_postA.
      do 17 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
      split; [exact SC'|].
      split; [exact PB|]. split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split; [unfold shadow_of; rewrite <- EQS; exact SZS2|].
      intros _. exact SZP2.
  Qed.
End SerBytesF.
