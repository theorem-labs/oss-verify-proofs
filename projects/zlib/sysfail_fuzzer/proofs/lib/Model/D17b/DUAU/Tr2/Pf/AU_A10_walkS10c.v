(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require Import AU_A10_base.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition au10_res (rcz : Z) : Z := if ((rcz =? 0) || (rcz =? 1))%bool then 0 else 1.

 
Definition au10_rts (rcz sho : Z) : Z := Z.shiftr (P10_RCMAP + 4 * (rcz + 5)) 3 + sho.

 
Lemma au10_addw5 : forall r, -2^31 <= r < 2^31 - 5 -> bv_swrap 32 (r mod 18446744073709551616 + 5) = r + 5.
Proof.
  intros r R. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

 
Ltac s10c_case K UT RT KC :=
   
  do 6 zstep;
  lazymatch type of UT with u8ro _ _ (?a + ?sh) _ => let v := eval vm_compute in a in change a with v in UT, RT end;
  lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    lazymatch type of UT with u8ro _ _ ?A [Z_to_bv 8 ?k] =>
      let RD := fresh "RD" in
      pose proof (u8ro_read psegs mx A [Z_to_bv 8 k] 0 (Z_to_bv 8 k) (wa (A + 0)) UT eq_refl ltac:(lia) eq_refl) as RD;
      rewrite Z.add_0_r in RD
    end
  end;
  lazymatch type of K with context [au10_res ?X] =>
    let r := eval vm_compute in (au10_res X) in change (au10_res X) with r in K end;
   
  (first [ zstep | au10_probe 94 ]);
  (destruct KC as [-> | (KR & KM)];
   [ rewrite ?au10_sxb0; zstep; (let B := fresh "B" in first [ brF_t B | au10_probe 95 ]);
      
     (first [ zstep | au10_probe 96 ]); zstep; zstep; zstep;
     (first [ eapply K; eassumption | au10_probe 97 ])
   | rewrite au10_sxb_small by lia; zstep; (let B := fresh "B" in first [ brF_f B | au10_probe 98 ]);
      
     zstep; zstep; zstep; zstep;
     (first [ rewrite au10_lts_small by lia; cbn [negb] | au10_probe 99 ]);
     (let B := fresh "B" in first [ brF_f B | idtac ]); zstep;
     (first [ zstep | au10_probe 100 ]); zstep; zstep; zstep;
     (first [ eapply K; eassumption | au10_probe 101 ]) ]).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma au10_s10c : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv rcz sho k : Z) (w32 wop w368 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x13 x14 x15 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> -2^31 <= rcz < 2^31 - 5 -> 0 <= sho < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (pv + 32) [C4 w32] -> LibA.ExecF.rng RNG (pv + 32) 4 ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    (-5 <= rcz <= 1 ->
       u8ro psegs m (au10_rts rcz sho) [Z_to_bv 8 k] /\ LibA.ExecF.rng RNG (au10_rts rcz sho) 1 /\
       (k = 0 \/ (1 <= k <= 7 /\ (P10_RCMAP + 4 * (rcz + 5)) mod 8 + 3 < k)) /\
       (au10_rts rcz sho + 1 <= pv + 32 \/ pv + 36 <= au10_rts rcz sho)) ->
    (forall m' (y10 y11 y12 : word), munch [(pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (pv + 32) [C4 (wz 0)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) y10 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 (wz (au10_res rcz)) w368 wop x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                            F (wz P10_CLAMP) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz (pv + 32)) x11 (wz sho) x13 x14 x15 x16 x17
                              x18 x19 x20 w368 wop x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_J7) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB0 SBB P0 PB RCR SHOR MI C32 R32 RIMG KT K.
    unfold P10_J7, P10_CLAMP in *. unfold au10_rts, P10_RCMAP in KT.
    pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    destruct (Z_le_dec (-5) rcz) as [L1|L1]; [destruct (Z_le_dec rcz 1) as [L2|L2]|].
    -  
      destruct (KT (conj L1 L2)) as (UT & RT & KC & SEPT). clear KT.
       
      zstep. rewrite (au10_addw5 rcz) by lia. zstep. first [ zstep | au10_probe 90 ]. zstep.
      first [ brF_t B | au10_probe 91 ]. try clear B.
      assert (RC7 : rcz = -5 \/ rcz = -4 \/ rcz = -3 \/ rcz = -2 \/ rcz = -1 \/ rcz = 0 \/ rcz = 1) by lia.
      destruct RC7 as [->|[->|[->|[->|[->|[->| ->]]]]]].
      + s10c_case K UT RT KC.
      + s10c_case K UT RT KC.
      + s10c_case K UT RT KC.
      + s10c_case K UT RT KC.
      + s10c_case K UT RT KC.
      + s10c_case K UT RT KC.
      + s10c_case K UT RT KC.
    -  
      zstep. rewrite ?(au10_addw5 rcz) by lia. rewrite ?(swrap32_id (rcz + 5)) by lia. zstep. first [ zstep | au10_probe 92 ]. zstep.
      first [ brF_f B | au10_probe 93 ]. try clear B.
       
      do 5 zstep.
      replace (au10_res rcz) with 1 in K by (unfold au10_res; destruct (Z.eqb_spec rcz 0); destruct (Z.eqb_spec rcz 1); cbn; lia).
      first [ eapply K; eassumption | au10_probe 102 ].
    -  
      zstep. rewrite ?(au10_addw5 rcz) by lia. rewrite ?(swrap32_id (rcz + 5)) by lia. zstep. first [ zstep | au10_probe 103 ]. zstep.
      first [ brF_f B | au10_probe 104 ]. try clear B.
      do 5 zstep.
      replace (au10_res rcz) with 1 in K by (unfold au10_res; destruct (Z.eqb_spec rcz 0); destruct (Z.eqb_spec rcz 1); cbn; lia).
      first [ eapply K; eassumption | au10_probe 105 ].
  Qed.
End Seg.
