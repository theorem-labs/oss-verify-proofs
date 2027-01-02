(*               (               ; claim                     ,            's HAND-OFF 2        on           's offer       ),
               the K_DEF arm of the r2 ASan dsl_serialize (          cut,            's                    rows KD_HEAD /
   KD_TAIL), walked by symbol + offset on the r2 ASan listing (                           ). New name on purpose: A_serKdA is
   the GONE 11-15 kit. Style and frame record as          's A_serKInfA (the K_INF twin).
   - ser_kdheadA (KD_HEAD; statement                         ): A_serEntA.A_SER_K3 (+ 0x244) .. + 0x2b0, the tag + 0x524 ..
     + 0x55c, to + 0x560 (           's A_serZsA.zs_pcA true): s9 := L0 + 32 (pending), s8 := L0 + 48 (bits), the length
     cell L0 + 64, the three := 0, their shadow bytes (L0's 4 / 6 / 8) := 4, [SPF + 24] := L0 + 64, [SPF + 16] := shadow
     (S + 8), s5 := S + 8; the tag 'D' (68) hashed into S, or S + 16 := 1 at the 4 MiB cap.
   - ser_kdtailA (KD_TAIL; statement                         ,                       ): + 0x64c (A_serZsA.zs_endA true)
     .. A_serRelA.A_SER_REL (+ 0x7cc): deflatePending(z, L0 + 32, L0 + 48) and five dsl_ser_u32, deflateBound(z, 0) and
     two, ser_win / [SPF + 24] and deflateGetDictionary,          's A_serWinA.ser_winDA, a0 := 0 and the three shadow
     bytes := 0xf8. Section hypotheses ZP / ZB / ZG (the three zlib contracts); srep_defA / trepA ride by      's
     ZdRepLawsA.srep_defA_frame / ZtRepLawsA.trepA_frame. THE LEAD'S CHECK (kdt_l0_band): the cells above img_hi from
     the locals' frame line (fake: ablk's AIMG_HI floor; real: ATOP_lo); ser_win in the GETD band by
     DslcBandA.ser_win_in_dslcA. Spelling: ser_win's cell is [CB (Z.to_nat 32768) jw] (ZdStmt2GDA's own spelling; a
     nat literal 32768 is unary).
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serBytesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serEntA.
(* KD_TAIL: the model, the three zlib contracts, their frame laws, the window block, the epilogue's pc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState GzHeader DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA ZtRepLawsA DslcBandA ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA ShadowKitA A_u32 A_serRelA A_serZsA A_serWinA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdStmt2A ZdStmt2GDA A_dbStmt ZdRepLawsA A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** + 0x560: the z_stream head ZS_D (           's A_serZsA.zs_pcA true, the same value) *)
Definition A_KD_ZS : Z := (addr! (AddrA.f_dsl_serialize + 0x560)).
(** + 0x64c: K_DEF's tail (A_serZsA.zs_endA true) *)
Definition A_KD_TAIL : Z := (addr! (AddrA.f_dsl_serialize + 0x64c)).

Section SerKDefA.
  Context {rc : runConstT}.

  (* a zero shadow byte of S at offset [k] of its shadow [B], read at address [a] (A_serBytesA's srd) *)
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  (** KD_HEAD: from the dispatch's kind-3 exit (A_serEntA.ser_dispA: a0 = 3, a1 = 2, s5 = 3, s1 = SPF, s3 = S, s4 = the
      stream Zp, s6 = n, s7 = SHB, s10 = shadow L0, s11 = L0) to the z_stream head with S's stream extended by the tag 68
      (DslState's ser_tag 68 = [68]; at the cap the bytes stay and the flag goes to 1, as scellsA says). Writes a0 .. a3,
      s5, s8, s9; memory: the three cells, their shadow bytes, the two frame slots, S *)
  Lemma ser_kdheadA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS L0 SPF Zp n : Z) (s : list Z)
      (jp jb jl j16 j24 : word) (b4 b6 b8 : byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x18 x24 x25 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < L0 -> L0 mod 32 = 0 -> L0 + 68 <= 2^47 -> (L0 + 68 <= S \/ S + 20 <= L0 + 32) ->
    (shadow_of L0 + 9 <= QS \/ QS + 3 <= shadow_of L0 + 4) ->
    (* the locals' frame: the real stack or the class-1 fake frame (A_serEntA.ser_setupA's premise, word for word) *)
    ((ATOP + 4096 <= L0 /\ L0 + 96 <= SPF)
     \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk L0
          (L0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)) ->
    SPF mod 16 = 0 -> 0 < SPF -> SPF + 32 <= 2^47 ->
    (SPF + 32 <= S \/ S + 20 <= SPF + 16) -> (SPF + 32 <= L0 + 32 \/ L0 + 68 <= SPF + 16) ->
    (SPF + 32 <= shadow_of L0 + 4 \/ shadow_of L0 + 9 <= SPF + 16) -> (SPF + 32 <= QS \/ QS + 3 <= SPF + 16) ->
    mem_inv psegs m -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) -> A_serU32A.scellsA m S s ->
    rw_cells psegs m (L0 + 32) [C4 jp] -> rw_cells psegs m (L0 + 48) [C4 jb] -> rw_cells psegs m (L0 + 64) [C4 jl] ->
    rw_cells psegs m (shadow_of L0 + 4) [C1 b4] -> rw_cells psegs m (shadow_of L0 + 6) [C1 b6] ->
    rw_cells psegs m (shadow_of L0 + 8) [C1 b8] -> rw_cells psegs m (SPF + 16) [C8 j16; C8 j24] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (L0 + 32) 36 -> rng RNG (shadow_of L0 + 4) 5 -> rng RNG (SPF + 16) 16 ->
    (forall (m' : mem) (y10 y11 y12 y13 : word),
       munch [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> A_serU32A.scellsA m' S (s ++ [68]) ->
       rw_cells psegs m' (L0 + 32) [C4 (wz 0)] -> rw_cells psegs m' (L0 + 48) [C4 (wz 0)] ->
       rw_cells psegs m' (L0 + 64) [C4 (wz 0)] ->
       rw_cells psegs m' (shadow_of L0 + 4) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m' (shadow_of L0 + 6) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' (shadow_of L0 + 8) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m' (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))] ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SPF) y10 y11 y12 y13 x14 x15 x16 x17 x18 (wz S) (wz Zp)
                                 (wz (S + 8)) (wz n) (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                                 x28 x29 x30 x31)
                            F (wz A_KD_ZS) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SPF) (wz 3) (wz 2) x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp)
                              (wz 3) (wz n) (wz SHB) x24 x25 (wz (shadow_of L0)) (wz L0) x28 x29 x30 x31)
                         F (wz A_serEntA.A_SER_K3) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros S8 SH S47 EQS QS3 L0P L32 L0H APS APQ L0B SF16 SFP SFH APSS APSL APSH APSQ MI SZS SC CP CB CL H4 H6 H8 FS
           RS RQS RL RH RF K.
    unfold A_serEntA.A_SER_K3, A_KD_ZS, A_serU32A.scellsA in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    (* the locals' cells apart from their own shadow bytes and from S's shadow; those shadow bytes below S *)
    assert (APF : (shadow_of L0 + 9 <= L0 + 32 \/ L0 + 68 <= shadow_of L0 + 4)
                  /\ (QS + 3 <= L0 + 32 \/ L0 + 68 <= QS) /\ shadow_of L0 + 9 <= S).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in L0B.
      change (2 ^ (6 + 1)) with 128 in L0B.
      rewrite EQS. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - L0B L0P L0H SHu S47 AL AH. Z.div_mod_to_equations. lia. }
    destruct APF as (APL & AQL & ASS).
    (* the accepted prefix and the flag kept abstract (4194304 in unary is the stepping tactics' trap) *)
    remember (firstn (Z.to_nat 4194304) s) as acc eqn:EACC.
    remember (if zlength s <=? 4194304 then 0 else 1) as tr eqn:ETR.
    assert (ACL : 0 <= zlength acc <= 4194304) by (rewrite EACC; unfold zlength; rewrite length_firstn; lia).
    pose proof (H_serbytes.fnv64_range acc) as Rh.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof (munch_refl [(L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9); (SPF + 16, SPF + 32); (S, S + 20)] m)
      as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* add s9,s11,32 ; add s8,s11,48 ; add a1,s11,64 ; li a0,4 ; add s5,s3,8 *)
    zstep. zstep. zstep. zstep. zstep.
    (* sb a0,4(s10) ; sw zero,0(s9) ; sb a0,6(s10) ; sw zero,0(s8) ; sb a0,8(s10) ; sd a1,24(s1) ; sw zero,0(a1) *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    (* srl a0,s5,3 ; add a3,a0,s7 ; lbu a0,0(a3) = shadow (S + 8) ; bnez (not taken) *)
    zstep. zstep.
    rewrite (A_serBytesA.shr_off S 8 1) by lia. rewrite <- EQS.
    lazymatch goal with M : munch _ _ ?mf |- _ =>
      assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
        by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
            [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                   repeat split; try exact I; lia]) end.
    srd SZS1 1 (wa (QS + 1)).
    zstep. zstep. if_false.
    (* ld a0,0(s5) = the count ; srl a1,a0,22 ; sd a3,16(s1) *)
    zstep. zstep.
    zstep; try rewrite le1_Z; try mem_after_store.
    (* beqz a1: under the cap -> + 0x524 *)
    zstep.
    destruct (Z.eq_dec (zlength acc) 4194304) as [CAP|ROOM].
    - (* the cap: add a0,s3,16 ; S + 16's shadow (lb ; bnez not taken) ; li a1,1 ; sw a1,0(a0) ; j + 0x560 *)
      brF_f_by K0 ltac:(rewrite ?Z.shiftr_div_pow2 in K0 by lia; change (2 ^ 22) with 4194304 in K0;
                        Z.div_mod_to_equations; lia).
      clear K0.
      zstep. zstep. zstep.
      rewrite (A_serBytesA.shr_off S 16 2) by lia. rewrite <- EQS.
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS2 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                     repeat split; try exact I; lia]) end.
      srd SZS2 2 (wa (QS + 2)).
      zstep. zstep. if_false.
      zstep. zstep; try rewrite le1_Z; try mem_after_store. zstep.
      eapply K; [exact MU| exact WM| exact MI| | exact CP| exact CB| exact CL| exact H4| exact H6| exact H8| exact FS].
      exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) _ S s [68] 1 (Z2Nat.id 4194304 ltac:(lia)) eq_refl ltac:(lia)
               ltac:(right; exists 0; rewrite <- ?EACC, <- ?ETR; split; [lia|]; split; [lia|];
                     change (firstn (Z.to_nat 0) [68]) with (@nil Z); rewrite app_nil_r, Z.add_0_r; exact SC)).
    - (* under the cap: S's shadow (lbu ; bnez not taken) ; the FNV step with 68 ; S + 8's shadow ; count + 1 *)
      brF_t_by K0 ltac:(rewrite ?Z.shiftr_div_pow2 in K0 by lia; change (2 ^ 22) with 4194304 in K0;
                        Z.div_mod_to_equations; lia).
      clear K0.
      zstep. zstep.
      rewrite <- EQS.
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS2 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                     repeat split; try exact I; lia]) end.
      srd SZS2 0 (wa QS).
      zstep. zstep. if_false.
      (* ld a1,0(s3) ; li a2,1 ; sll a2,a2,40 ; xor a1,a1,68 ; add a2,a2,435 ; mul a1,a1,a2 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      replace (wz (Z.lxor (fnv64 acc) 68 * 1099511628211)) with (wz (fnv64 (acc ++ [68])))
        by (rewrite H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
            change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd a1,0(s3): the hash *)
      zstep; try rewrite le1_Z; try mem_after_store.
      (* lbu a1,0(a3) = shadow (S + 8) ; bnez (not taken) *)
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS3 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                     repeat split; try exact I; lia]) end.
      srd SZS3 1 (wa (QS + 1)).
      zstep. zstep. if_false.
      (* add a0,a0,1 ; sd a0,0(s5): the count *)
      zstep. zstep; try rewrite le1_Z; try mem_after_store.
      eapply K; [exact MU| exact WM| exact MI| | exact CP| exact CB| exact CL| exact H4| exact H6| exact H8| exact FS].
      exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) _ S s [68] 1 (Z2Nat.id 4194304 ltac:(lia)) eq_refl ltac:(lia)
               ltac:(left; rewrite <- ?EACC, <- ?ETR; split; [lia| exact SC])).
  Qed.
End SerKDefA.

(* ===================================================================== *)
(** ** KD_TAIL: + 0x64c .. A_serRelA.A_SER_REL (+ 0x7cc)                   *)
(* ===================================================================== *)
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation zstrm := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zstrm.
Local Notation deflate_state := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state.
Local Notation ds_gzhead := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead.
Local Notation ds_strstart := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart.
Local Notation ds_lookahead := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead.
Local Notation ds_high_water := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water.
Local Notation gzh_name := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name.
Local Notation gzh_comment := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment.
Local Notation deflatePending14_m := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m.
Local Notation deflateBound_gm := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateBound_gm.
Local Notation deflateGetDictionary_m := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateGetDictionary_m.
Local Notation Z_STREAM_ERROR := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR.
Local Notation Z_OK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK.
Local Notation slice_okA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA.
Local Notation zd_fpA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_fpA.
Local Notation stk_apartA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA.
Local Notation srep_defA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA.
Local Notation trepA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.trepA.
Local Notation tfpA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.tfpA.
Local Notation fp_strmA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.fp_strmA.
Local Notation fp_blksA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.fp_blksA.
Local Notation def_blksA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.def_blksA.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation GETDICT_STACK_A := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A.

(** the three call blocks' pcs (internal) *)
Definition A_KD_BND : Z := (addr! (AddrA.f_dsl_serialize + 0x6a0)).   (** deflateBound(z, 0) *)
Definition A_KD_GD : Z := (addr! (AddrA.f_dsl_serialize + 0x6c8)).    (** ser_win, [SPF + 24], deflateGetDictionary *)

(**     restatements, SAME NAMES AND STATEMENTS, of D17b/DU/Tr2/Sp/SerStreamU's pending14_err0 / pending14_pend_cell /
    pending14_bits_cell (an ASan text may not Require SerStreamU: its closure reaches DUImg) *)
Lemma pending14_err0 : forall ds prc pend bits, deflatePending14_m ds = (prc, pend, bits) -> prc = Z_STREAM_ERROR ->
  pend = 0 /\ bits = 0.
Proof.
  intros ds prc pend bits E HE. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m in E.
  repeat (match type of E with context [if ?c then _ else _] => destruct c end);
    injection E as <- <- <-; [split; reflexivity| |];
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK in HE; discriminate HE.
Qed.

Lemma pending14_pend_cell : forall ds prc pend bits, deflatePending14_m ds = (prc, pend, bits) ->
  (if prc =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 pend) = (Z_to_bv 64 pend : bv 64).
Proof.
  intros ds prc pend bits E. destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [HE|HN]; [| reflexivity].
  destruct (pending14_err0 ds prc pend bits E HE) as [-> _]. reflexivity.
Qed.

Lemma pending14_bits_cell : forall ds prc pend bits, deflatePending14_m ds = (prc, pend, bits) ->
  (if prc =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 bits) = (Z_to_bv 64 bits : bv 64).
Proof.
  intros ds prc pend bits E. destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [HE|HN]; [| reflexivity].
  destruct (pending14_err0 ds prc pend bits E HE) as [_ ->]. reflexivity.
Qed.

(** rc's sign word, as [sra a1,s6,31] computes it from the returned int *)
Lemma kdt_u32_sign64 : forall x, -2^63 <= x < 2^63 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 31) = DslState.ser_u32 (x / 2^31).
Proof.
  intros x H. f_equal. rewrite Z.shiftr_div_pow2 by lia. f_equal.
  unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (Z.of_N 64) with 64. change (Z.of_N (64 - 1)) with 63.
  Z.div_mod_to_equations. lia.
Qed.

(** a change that misses a set keeps it (LibRepA.keepsA from munch and wmono) *)
Lemma kdt_keeps : forall (W : list (Z * Z)) (m m' : mem) (P : Z -> Prop),
  munch W m m' -> wmono psegs m m' -> (forall a, 0 <= a < 2^64 -> P a -> outside W a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.keepsA m m' P.
Proof.
  intros W m m' P MU WM H a Ha HP. split.
  - apply MU. rewrite Mem.wa_unsigned by lia. exact (H a Ha HP).
  - intros HW. apply WM. exact HW.
Qed.

(** a slice lies in LowMem or HighMem (Callee6a.asan_win's first conjunct) *)
Lemma kdt_slice_amem : forall RNG (m : mem) P n, slice_okA RNG m P n -> 0 < n -> amem_rng P n.
Proof.
  intros RNG m P n H N. destruct (H P n ltac:(lia) ltac:(lia) N) as (_ & (AR & _) & _). unfold amem_rng in *. lia.
Qed.

(** a slice's facts across a munch that misses the shadow band (A_serWinA.slice_okA_munchA; an empty slice is trivial) *)
Lemma kdt_slice_munch : forall RNG (m m' : mem) W A k, slice_okA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> slice_okA RNG m' A k.
Proof.
  intros RNG m m' W A k H MU WM BAND. destruct (Z_lt_le_dec 0 k) as [K|K].
  - pose proof (kdt_slice_amem RNG m A k H K) as AM. unfold amem_rng, SHB, HIGHMEM_LO in AM.
    eapply A_serWinA.slice_okA_munchA; [exact H| exact MU| exact WM| exact BAND| lia| lia].
  - intros P n H1 H2 H3. lia.
Qed.

(** the stream's bytes lie off the free stack (stk_apartA per address) *)
Lemma kdt_strm_stk : forall (L : N -> option ablk3) pv ds lo sp a, 0 <= sp < 2^64 ->
  stk_apartA L pv ds lo (wz sp) -> fp_strmA pv a \/ fp_blksA L (def_blksA ds) a -> a < lo \/ sp <= a.
Proof.
  intros L pv ds lo sp a SP SAP HA.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA in SAP.
  rewrite unsigned_lit in SAP by lia.
  rewrite Forall_cons_iff in SAP. destruct SAP as [H1 H2]. cbn [fst snd] in H1.
  destruct HA as [HS|(b & blk & Hb & HL & Hr)].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.fp_strmA in HS. lia.
  - rewrite Forall_forall in H2.
    assert (IN : In (snd (fst blk), snd (fst blk) + snd blk)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L (def_blksA ds))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA. apply in_flat_map.
      exists b. split; [exact Hb|]. cbv beta. rewrite HL. left. reflexivity. }
    specialize (H2 _ IN). cbn [fst snd] in H2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ab3_addr,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ab3_size in Hr. lia.
Qed.

(** the stream's bytes lie below 2^47 (zd_fpA's slices) *)
Lemma kdt_fp_amem : forall RNG (m : mem) (L : N -> option ablk3) pv ds sp STK a,
  zd_fpA RNG m L pv ds sp STK -> fp_strmA pv a \/ fp_blksA L (def_blksA ds) a -> 0 <= a < 2^47.
Proof.
  intros RNG m L pv ds sp STK a FP HA. destruct FP as (_ & _ & _ & F4 & F5).
  destruct HA as [HS|(b & blk & Hb & HL & Hr)].
  - pose proof (kdt_slice_amem RNG m pv 112 F4 ltac:(lia)) as AM.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.fp_strmA in HS. unfold amem_rng, SHB, HIGHMEM_LO in AM. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ab3_addr,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.ab3_size in Hr.
    pose proof (kdt_slice_amem RNG m _ _ (F5 b blk Hb HL) ltac:(lia)) as AM. unfold amem_rng, SHB, HIGHMEM_LO in AM. lia.
Qed.

Section SerKDefTailA.
  Context {rc : runConstT}.

  (** KD_TAIL's pure frame lines (the statement's lines on S, the locals' frame, the slots, the free stack; internal) *)
  Definition kdt_geoA (S QS L0 SPF sp lo : Z) : Prop :=
    S mod 8 = 0 /\ HIGHMEM_LO <= S /\ S + 20 <= 2^47 /\ QS = Z.shiftr S 3 + SHB /\ QS + 3 <= S
    /\ 0 < L0 /\ L0 mod 32 = 0 /\ L0 + 68 <= 2^47 /\ (L0 + 68 <= S \/ S + 20 <= L0 + 32)
    /\ ((ATOP + 4096 <= L0 /\ L0 + 96 <= SPF)
        \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk L0
             (L0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1))
    /\ SPF mod 16 = 0 /\ 0 < SPF /\ SPF + 32 <= 2^47
    /\ (SPF + 32 <= S \/ S + 20 <= SPF + 16) /\ (SPF + 32 <= L0 + 32 \/ L0 + 68 <= SPF + 16)
    /\ sp mod 16 = 0 /\ HIGHMEM_LO <= lo /\ AddrA.img_hi <= lo /\ lo + GETDICT_STACK_A <= sp /\ sp <= SPF + 16
    /\ (S + 20 <= lo \/ sp <= S) /\ (L0 + 68 <= lo \/ sp <= L0 + 32).

  (** THE LEAD'S CHECK: the locals' frame lies above the image (fake: ablk's AIMG_HI floor; real: ATOP_lo), and out of
      the shadow band *)
  Lemma kdt_l0_band : forall S QS L0 SPF sp lo, kdt_geoA S QS L0 SPF sp lo ->
    AddrA.img_hi <= L0 /\ (L0 + 128 <= SHB \/ HIGHMEM_LO <= L0).
  Proof.
    intros S QS L0 SPF sp lo G. destruct G as (_ & _ & _ & _ & _ & L0P & _ & L0H & _ & L0B & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in L0B.
    change (2 ^ (6 + 1)) with 128 in L0B.
    unfold SHB, HIGHMEM_LO. clear - L0B L0P L0H AL AH. lia.
  Qed.

  (** the facts KD_TAIL's calls read and none of its writes before deflateGetDictionary touches (internal) *)
  Definition kdt_stA (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (t : DslZlib.zt)
      (z : zstrm) (ds : deflate_state) (QS L0 SPF Zp sp : Z) (jw : list (bv 8)) (m : mem) : Prop :=
    rt_cellsA m /\ stk_shz0 psegs m sp GETDICT_STACK_A /\ shbase_ok psegs m
    /\ bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3)
    /\ rw_cells psegs m (shadow_of L0 + 4) [C1 (Z_to_bv 8 4)] /\ rw_cells psegs m (shadow_of L0 + 6) [C1 (Z_to_bv 8 4)]
    /\ rw_cells psegs m (shadow_of L0 + 8) [C1 (Z_to_bv 8 4)]
    /\ rw_cells psegs m (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))]
    /\ rw_cells psegs m (L0 + 64) [C4 (wz 0)]
    /\ rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 32768) jw]
    /\ slice_okA RNG m (L0 + 32) 4 /\ slice_okA RNG m (L0 + 48) 4 /\ slice_okA RNG m (L0 + 64) 4
    /\ slice_okA RNG m AddrA.d_ser_win 32768
    /\ srep_defA m L HA Zp z ds /\ zd_fpA RNG m L Zp ds (wz sp) GETDICT_STACK_A
    /\ trepA m t LA HA /\ (forall blk, In blk LA -> slice_okA RNG m (snd (fst blk)) (snd blk)).

  (** the bundle across the writes before deflateGetDictionary: the free stack, S, the pending and bits cells *)
  Lemma kdt_st_munch : forall RNG L HA LA t z ds S QS L0 SPF Zp sp lo jw (m m' : mem),
    kdt_geoA S QS L0 SPF sp lo -> stk_apartA L Zp ds lo (wz sp) ->
    (forall a, fp_strmA Zp a \/ fp_blksA L (def_blksA ds) a ->
       ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (AddrA.d_ser_win <= a < AddrA.d_ser_win + 32768)) ->
    (forall a, tfpA t LA HA a -> ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (lo <= a < sp)) ->
    kdt_stA RNG L HA LA t z ds QS L0 SPF Zp sp jw m ->
    munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 36); (L0 + 48, L0 + 52)] m m' -> wmono psegs m m' ->
    kdt_stA RNG L HA LA t z ds QS L0 SPF Zp sp jw m'.
  Proof.
    intros until m'. intros G SAP FPA TFA ST MU WM.
    pose proof (kdt_l0_band _ _ _ _ _ _ G) as (L0I & L0BAND).
    destruct G as (S8 & SH & S47 & EQS & QS3 & L0P & L32 & L0H & APS & L0B & SF16 & SFP & SFH & APSS & APSL
                   & SP16 & LOH & LOI & LOSP & SPS & APSK & APLK).
    destruct ST as (RT & SZ & SHB0 & SZS & H4 & H6 & H8 & FS & CL & CW & SL32 & SL48 & SL64 & SLW & SD & FP & TR & LAS).
    unfold GETDICT_STACK_A in *.
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    assert (LSB : SHB <= shadow_of L0 /\ shadow_of L0 + 9 <= HIGHMEM_LO).
    { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in *.
    assert (BAND : forall x, 2147450880 <= x < 17594333495296 ->
                   outside [(lo, sp); (S, S + 20); (L0 + 32, L0 + 36); (L0 + 48, L0 + 52)] x).
    { intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    split.
    { eapply A_dkitF.rt_cellsA_hiW; [exact RT| exact MU| exact WM|]. repeat constructor; cbn [fst]; lia. }
    split.
    { unfold stk_shz0, ZdStmt2A.GETDICT_STACK_A in *. eapply A_u32.shz0_munch; [| | | exact BAND| exact SZ| exact MU]; lia. }
    split.
    { destruct SHB0 as [GOT SHV]. unfold shbase_ok, A_SHGOT, A_SHVAR in *.
      split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|];
              cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia). }
    split.
    { eapply ShadowKitA.bytes_at_munch; [exact SZS| exact MU|].
      intros j Hj; rewrite repeat_length in Hj. apply BAND. lia. }
    do 3 (split; [eapply ShadowKitA.rw_cells_munch; [eassumption| exact MU|];
                  intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; apply BAND; lia|]).
    split.
    { eapply ShadowKitA.rw_cells_munch; [exact FS| exact MU|].
      intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. cbn [outside].
      repeat split; try exact I; lia. }
    split.
    { eapply ShadowKitA.rw_cells_munch; [exact CL| exact MU|].
      intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. cbn [outside].
      repeat split; try exact I; lia. }
    split.
    { eapply ShadowKitA.rw_cells_munch; [exact CW| exact MU|].
      intros x Hx; cbn [cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia. cbn [outside].
      repeat split; try exact I; lia. }
    split; [eapply kdt_slice_munch; [exact SL32| exact MU| exact WM| exact BAND]|].
    split; [eapply kdt_slice_munch; [exact SL48| exact MU| exact WM| exact BAND]|].
    split; [eapply kdt_slice_munch; [exact SL64| exact MU| exact WM| exact BAND]|].
    split; [eapply kdt_slice_munch; [exact SLW| exact MU| exact WM| exact BAND]|].
    split.
    { eapply (ZdRepLawsA.srep_defA_frame m m' L HA Zp z ds SD). eapply kdt_keeps; [exact MU| exact WM|].
      intros a Ha [HF|(a' & HF & ->)].
      - destruct (FPA a HF) as (N1 & N2 & N3). pose proof (kdt_strm_stk L Zp ds lo sp a ltac:(lia) SAP HF) as NS.
        cbn [outside]. repeat split; try exact I; lia.
      - apply BAND. pose proof (kdt_fp_amem _ _ _ _ _ _ _ a' FP HF) as AM.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { destruct FP as (F1 & F2 & F3 & F4 & F5). split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
      split; [eapply kdt_slice_munch; [exact F4| exact MU| exact WM| exact BAND]|].
      intros b blk Hb HL. eapply kdt_slice_munch; [exact (F5 b blk Hb HL)| exact MU| exact WM| exact BAND]. }
    split.
    { eapply (ZtRepLawsA.trepA_frame m m' t LA HA TR). eapply kdt_keeps; [exact MU| exact WM|].
      intros a Ha HT. destruct (TFA a HT) as (N1 & N2 & N3). cbn [outside]. repeat split; try exact I; lia. }
    intros blk Hb. eapply kdt_slice_munch; [exact (LAS blk Hb)| exact MU| exact WM| exact BAND].
  Qed.

  Hypothesis ZP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis ZB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA.
  Hypothesis ZG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2GDA.deflateGetDictionary_stmtA2.

  (* back from a call: the return pc *)
  Local Ltac kdt_ret :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?r)) _ _ _ _) =>
      let E := fresh "E" in
      assert (E : ret_pc (Z_to_bv 64 r) = Z_to_bv 64 r) by (apply ret_pc_even; [lia| reflexivity]);
      rewrite E; clear E end.

  (* a call of dsl_ser_u32(S, v) at its jal, with the bundle at the current memory (from m0 over the running footprint
     MU0 / WM0); afterwards the footprint and the facts move on *)
  Local Ltac kdt_u32 G SAP FPA TFA ST0 :=
    lazymatch goal with
    | MU0 : munch ?R ?m0 ?mk, WM0 : wmono psegs ?m0 ?mk, MI : mem_inv psegs ?mk, STK : stk psegs ?mk ?lo ?sp,
      SC : A_serU32A.scellsA ?mk ?S _, EQS : ?QS = Z.shiftr ?S 3 + SHB |- _ =>
        let STk := fresh "STk" in
        pose proof (kdt_st_munch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G SAP FPA TFA ST0 MU0 WM0) as STk;
        let SHB0 := fresh "SHB0" in let SZS := fresh "SZS" in let FP := fresh "FP" in
        destruct STk as (_ & _ & SHB0 & SZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FP & _ & _);
        let RSP := fresh "RSP" in
        pose proof FP as (_ & _ & RSP & _); rewrite unsigned_lit in RSP by lia;
        eapply (A_serU32A.ser_u32A _ _ S QS _ sp lo); try eassumption; try lia;
        lazymatch goal with
        | |- bv_unsigned _ mod 2 = 0 => rewrite unsigned_lit by lia; reflexivity
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
            eapply ExecF.rng_sub; [exact RSP| unfold GETDICT_STACK_A; lia| lia]
        | |- forall _, _ => idtac
        end;
        clear SHB0 SZS FP RSP;
        let m1 := fresh "m" in let MU1 := fresh "MU" in let WM1 := fresh "WM" in
        let MI1 := fresh "MI" in let ST1 := fresh "STK" in let SC1 := fresh "SC" in
        intros m1 ?y5 ?y6 ?y7 ?y10 ?y11 ?y12 ?y13 ?y14 ?y15 ?y16 ?y17 ?y28 MU1 WM1 MI1 ST1 SC1;
        kdt_ret;
        repeat lazymatch goal with
          | H : rw_cells psegs mk ?A ?cs |- _ =>
              let H' := fresh "CC" in
              assert (H' : rw_cells psegs m1 A cs)
                by (eapply rw_cells_transport; [exact H| exact MU1| exact WM1|];
                    cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                    repeat split; try exact I; lia);
              clear H
          end;
        let MU2 := fresh "MU" in let WM2 := fresh "WM" in
        assert (MU2 : munch R m0 m1)
          by (eapply munch_trans; [exact MU0| eapply munch_weaken; [| exact MU1]];
              unfold sub_fp; cbn [outside]; intros ?x HX; decompose [and] HX; repeat split; try exact I; lia);
        pose proof (wmono_trans _ _ _ _ WM0 WM1) as WM2;
        clear MU0 WM0 MU1 WM1 MI STK SC; rename MU2 into MU0; rename WM2 into WM0;
        rename MI1 into MI; rename ST1 into STK; rename SC1 into SC
    end.

  (** + 0x64c .. + 0x6a0: deflatePending(z, L0 + 32, L0 + 48), then dsl_ser_u32 of rc, rc >> 31, [L0 + 32], [L0 + 48],
      [L0 + 48] >> 31 (internal step) *)
  Lemma kdt_pendA : forall (Q : machine_state -> Prop) (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z)
      (LA : list ablk3) (t : DslZlib.zt) (z : zstrm) (ds : deflate_state) (S QS L0 SPF Zp sp lo : Z) (s : list Z)
      (jw : list (bv 8)) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x28 x29 x30 x31 : word),
    kdt_geoA S QS L0 SPF sp lo -> stk_apartA L Zp ds lo (wz sp) ->
    (forall a, fp_strmA Zp a \/ fp_blksA L (def_blksA ds) a ->
       ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (AddrA.d_ser_win <= a < AddrA.d_ser_win + 32768)) ->
    (forall a, tfpA t LA HA a -> ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (lo <= a < sp)) ->
    kdt_stA RNG L HA LA t z ds QS L0 SPF Zp sp jw m ->
    mem_inv psegs m -> stk psegs m lo sp -> frm0 fc -> A_serU32A.scellsA m S s ->
    rw_cells psegs m (L0 + 32) [C4 (wz 0)] -> rw_cells psegs m (L0 + 48) [C4 (wz 0)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (fc' : bv 32) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
       munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 36); (L0 + 48, L0 + 52)] m m' -> wmono psegs m m' ->
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serU32A.scellsA m' S (s ++ ZSerPub.ser_pending (deflatePending14_m ds)) ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 (wz SPF) y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz S) (wz Zp)
                                 (wz (S + 8)) y22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                                 y28 y29 y30 y31)
                            F (wz A_KD_BND) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz SPF) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp)
                              (wz (S + 8)) x22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                              x28 x29 x30 x31)
                         F (wz A_KD_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros G SAP FPA TFA ST0 MI STK FRM SC CP CB RS RQS RIMG K.
    pose proof (kdt_l0_band _ _ _ _ _ _ G) as (L0I & L0BAND).
    pose proof G as (S8 & SH & S47 & EQS & QS3 & L0P & L32 & L0H & APS & L0B & SF16 & SFP & SFH & APSS & APSL
                     & SP16 & LOH & LOI & LOSP & SPS & APSK & APLK).
    pose proof ST0 as (RT & SZ & _ & _ & _ & _ & _ & _ & _ & _ & SL32 & SL48 & _ & _ & SD & FP & _ & _).
    unfold A_KD_TAIL, A_KD_BND in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    unfold ZdStmt2A.GETDICT_STACK_A in LOSP.
    destruct (SL32 (L0 + 32) 4 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RL32 & _).
    destruct (SL48 (L0 + 48) 4 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RL48 & _).
    destruct (deflatePending14_m ds) as ((prc, pend), bits) eqn:EP.
    (* mv a0,s4 ; mv a1,s9 ; mv a2,s8 ; jal deflatePending *)
    zstep. zstep. zstep. zstep.
    eapply ExecF.evtF_cut.
    { eapply (ZP RNG L HA m F fc) with (lo := lo) (pv := Zp) (pendc := L0 + 32) (bitsc := L0 + 48) (z := z) (ds := ds)
        (jp := wz 0) (jb := wz 0).
      - exact SD.
      - unfold ZdStmtA.zd_preA, ZdStmt2A.PENDING_STACK_A. rewrite (unsigned_lit sp) by lia.
        split; [exact MI|]. split; [exact RT|]. split; [exact STK|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [lia|]. split; [lia|].
        split; [unfold stk_shz0 in *;
                eapply (ShadowKitA.shz0_sub psegs m (sp - GETDICT_STACK_A) GETDICT_STACK_A); [| | | | | exact SZ];
                unfold ZdStmt2A.GETDICT_STACK_A; lia|].
        split; [rewrite unsigned_lit by (cbn; lia); reflexivity| exact FRM].
      - exact SAP.
      - destruct FP as (F1 & F2 & F3 & F4 & F5). unfold ZdStmtA.zd_fpA.
        rewrite (unsigned_lit sp) in F3 |- * by lia.
        split; [exact F1|]. split; [exact F2|].
        split; [eapply ExecF.rng_sub; [exact F3| |]; unfold ZdStmt2A.GETDICT_STACK_A, ZdStmt2A.PENDING_STACK_A; lia|].
        split; [exact F4| exact F5].
      - exact CP.
      - exact CB.
      - clear - L32. Z.div_mod_to_equations. lia.
      - clear - L32. Z.div_mod_to_equations. lia.
      - lia.
      - lia.
      - rewrite (unsigned_lit sp) by lia. lia.
      - rewrite (unsigned_lit sp) by lia. lia.
      - lia.
      - intros a Ha. split; intros HF;
          [destruct (FPA a (or_introl HF)) as (_ & N2 & _)| destruct (FPA a (or_intror HF)) as (_ & N2 & _)]; lia.
      - exact SL32.
      - exact SL48. }
    intros ms1 PO1. cbv beta in PO1. rewrite EP in PO1. cbv beta iota in PO1.
    destruct PO1 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & fc1 & m1 & -> & FRM1 & RCR
                     & MU1 & WM1 & MI1 & RT1 & STK1 & SZ1 & SD1 & PR & BR & CP1 & CB1).
    rewrite (unsigned_lit sp) in MU1, STK1 by lia. cbn [app] in MU1.
    rewrite (pending14_pend_cell ds prc pend bits EP) in CP1. rewrite (pending14_bits_cell ds prc pend bits EP) in CB1.
    kdt_ret.
    assert (SC1 : A_serU32A.scellsA m1 S s).
    { unfold A_serU32A.scellsA in SC |- *. eapply rw_cells_transport; [exact SC| exact MU1| exact WM1|].
      cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia. }
    assert (MU0 : munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 36); (L0 + 48, L0 + 52)] m m1).
    { eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]. intros x HX; decompose [and] HX.
      repeat split; try exact I; lia. }
    clear MI STK SC CP CB SZ1 RT1 SD1 RT SZ SD FP SL32 SL48 MU1.
    rename WM1 into WM0. rename MI1 into MI. rename STK1 into STK. rename SC1 into SC.
    (* rc: mv s6,a0 ; mv a0,s3 ; mv a1,s6 ; jal *)
    zstep. zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    (* sra a1,s6,31 ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    (* pending: lw a1,0(s9) ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    (* bits: lw s6,0(s8) ; mv a0,s3 ; mv a1,s6 ; jal *)
    zstep. zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    (* sra a1,s6,31 ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    eapply K; [exact MU0| exact WM0| exact FRM1| exact MI| exact STK|].
    rewrite (kdt_u32_sign64 prc), !A_serZsA.zs_u32_swrapu, (A_serZsA.zs_u32_sign bits) in SC by lia.
    unfold ZSerPub.ser_pending. cbv beta iota. rewrite (A_serZsA.zs_i64 prc), (A_serZsA.zs_i64 bits) by lia.
    repeat rewrite <- app_assoc in SC. repeat rewrite <- app_assoc. exact SC.
  Qed.

  (** + 0x6a0 .. + 0x6c8: deflateBound(z, 0), then dsl_ser_u32 of its low word and its high word (internal step) *)
  Lemma kdt_boundA : forall (Q : machine_state -> Prop) (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z)
      (LA : list ablk3) (t : DslZlib.zt) (z : zstrm) (ds : deflate_state) (S QS L0 SPF Zp sp lo : Z) (s : list Z)
      (jw : list (bv 8)) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x28 x29 x30 x31 : word),
    kdt_geoA S QS L0 SPF sp lo -> stk_apartA L Zp ds lo (wz sp) ->
    (forall a, fp_strmA Zp a \/ fp_blksA L (def_blksA ds) a ->
       ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (AddrA.d_ser_win <= a < AddrA.d_ser_win + 32768)) ->
    (forall a, tfpA t LA HA a -> ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (lo <= a < sp)) ->
    kdt_stA RNG L HA LA t z ds QS L0 SPF Zp sp jw m ->
    mem_inv psegs m -> stk psegs m lo sp -> frm0 fc -> A_serU32A.scellsA m S s ->
    (ds_gzhead ds <> 0 ->
       In (ds_gzhead ds) (map fst (DslZlib.zt_heads t))
       /\ (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    (forall blk, In blk LA -> snd (fst blk) + snd blk <= lo \/ sp <= snd (fst blk)) ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (fc' : bv 32) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 : word),
       munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 36); (L0 + 48, L0 + 52)] m m' -> wmono psegs m m' ->
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serU32A.scellsA m' S (s ++ DslState.ser_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0)) ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 (wz SPF) y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz S) (wz Zp)
                                 (wz (S + 8)) y22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                                 y28 y29 y30 y31)
                            F (wz A_KD_GD) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz SPF) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp)
                              (wz (S + 8)) x22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                              x28 x29 x30 x31)
                         F (wz A_KD_BND) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros G SAP FPA TFA ST0 MI STK FRM SC GZN LAP RS RQS RIMG K.
    pose proof (kdt_l0_band _ _ _ _ _ _ G) as (L0I & L0BAND).
    pose proof G as (S8 & SH & S47 & EQS & QS3 & L0P & L32 & L0H & APS & L0B & SF16 & SFP & SFH & APSS & APSL
                     & SP16 & LOH & LOI & LOSP & SPS & APSK & APLK).
    pose proof ST0 as (RT & SZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SD & FP & TR & LAS).
    unfold A_KD_BND, A_KD_GD in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    unfold ZdStmt2A.GETDICT_STACK_A in LOSP.
    (* mv a0,s4 ; li a1,0 ; jal deflateBound *)
    zstep. zstep. zstep.
    eapply ExecF.evtF_cut.
    { eapply (ZB RNG L HA LA t m F fc) with (lo := lo) (pv := Zp) (slen := 0) (z := z) (ds := ds).
      - exact SD.
      - exact TR.
      - exact GZN.
      - unfold ZdStmtA.zd_preA, A_dbStmt.BOUND_STACK_A. rewrite (unsigned_lit sp) by lia.
        split; [exact MI|]. split; [exact RT|]. split; [exact STK|]. split; [lia|]. split; [lia|].
        split; [lia|]. split; [lia|]. split; [lia|].
        split; [unfold stk_shz0 in *;
                eapply (ShadowKitA.shz0_sub psegs m (sp - GETDICT_STACK_A) GETDICT_STACK_A); [| | | | | exact SZ];
                unfold ZdStmt2A.GETDICT_STACK_A; lia|].
        split; [rewrite unsigned_lit by (cbn; lia); reflexivity| exact FRM].
      - exact SAP.
      - destruct FP as (F1 & F2 & F3 & F4 & F5). unfold ZdStmtA.zd_fpA.
        rewrite (unsigned_lit sp) in F3 |- * by lia.
        split; [exact F1|]. split; [exact F2|].
        split; [eapply ExecF.rng_sub; [exact F3| |]; unfold ZdStmt2A.GETDICT_STACK_A, A_dbStmt.BOUND_STACK_A; lia|].
        split; [exact F4| exact F5].
      - exact LAS.
      - intros blk Hb. rewrite (unsigned_lit sp) by lia. exact (LAP blk Hb).
      - lia. }
    intros ms1 PO1.
    destruct PO1 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & fc1 & m1 & -> & FRM1 & BND
                     & MU1 & WM1 & MI1 & RT1 & STK1 & SZ1).
    rewrite (unsigned_lit sp) in MU1, STK1 by lia.
    kdt_ret.
    assert (SC1 : A_serU32A.scellsA m1 S s).
    { unfold A_serU32A.scellsA in SC |- *. eapply rw_cells_transport; [exact SC| exact MU1| exact WM1|].
      cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia. }
    assert (MU0 : munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 36); (L0 + 48, L0 + 52)] m m1).
    { eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]. intros x HX; decompose [and] HX.
      repeat split; try exact I; lia. }
    clear MI STK SC SZ1 RT1 RT SZ SD FP TR LAS MU1.
    rename WM1 into WM0. rename MI1 into MI. rename STK1 into STK. rename SC1 into SC.
    (* mv s6,a0 ; sext.w a1,a0 ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    (* sra a1,s6,32 ; mv a0,s3 ; jal *)
    zstep. zstep. zstep. kdt_u32 G SAP FPA TFA ST0.
    eapply K; [exact MU0| exact WM0| exact FRM1| exact MI| exact STK|].
    unfold A_dbStmt.dboundA in *.
    rewrite ?A_serZsA.zs_u32_swrap, ?A_serZsA.zs_u32_swrapu, (A_serZsA.zs_u32_hi _ BND) in SC.
    rewrite (A_serZsA.zs_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0)).
    repeat rewrite <- app_assoc in SC. repeat rewrite <- app_assoc. exact SC.
  Qed.

  (** + 0x6c8 .. + 0x7cc: dp := ser_win, lp := [SPF + 24] = L0 + 64, deflateGetDictionary(z, dp, lp), A_serWinA.ser_winDA,
      a0 := 0 and the three shadow bytes := 0xf8 (internal step) *)
  Lemma kdt_winA : forall (Q : machine_state -> Prop) (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z)
      (LA : list ablk3) (t : DslZlib.zt) (z : zstrm) (ds : deflate_state) (S QS L0 SPF Zp sp lo : Z) (s : list Z)
      (jw : list (bv 8)) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x28 x29 x30 x31 : word),
    kdt_geoA S QS L0 SPF sp lo -> stk_apartA L Zp ds lo (wz sp) ->
    (forall a, fp_strmA Zp a \/ fp_blksA L (def_blksA ds) a ->
       ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (AddrA.d_ser_win <= a < AddrA.d_ser_win + 32768)) ->
    kdt_stA RNG L HA LA t z ds QS L0 SPF Zp sp jw m ->
    mem_inv psegs m -> stk psegs m lo sp -> frm0 fc -> A_serU32A.scellsA m S s ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (shadow_of L0 + 4) 5 -> rng RNG (SPF + 16) 16 ->
    rng RNG (shadow_of AddrA.d_ser_win) 4096 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (m' : mem) (fc' : bv 32) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y22 y28 y29 y30 y31 : word),
       munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9);
              (AddrA.d_ser_win, AddrA.d_ser_win + 32768)] m m' -> wmono psegs m m' ->
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serU32A.scellsA m' S (s ++ DslZlib.ser_window (deflateGetDictionary_m ds)) ->
       rw_cells psegs m' (shadow_of L0 + 4) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (shadow_of L0 + 6) [C1 (Z_to_bv 8 (-8))] ->
       rw_cells psegs m' (shadow_of L0 + 8) [C1 (Z_to_bv 8 (-8))] ->
       rw_cells psegs m' (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 (wz SPF) (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 (wz S) y20
                                 (wz (S + 8)) y22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                                 y28 y29 y30 y31)
                            F (wz A_serRelA.A_SER_REL) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz SPF) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp)
                              (wz (S + 8)) x22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                              x28 x29 x30 x31)
                         F (wz A_KD_GD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros G SAP FPA ST0 MI STK FRM SC HW RS RQS RH RF RSW RIMG K.
    pose proof (kdt_l0_band _ _ _ _ _ _ G) as (L0I & L0BAND).
    pose proof G as (S8 & SH & S47 & EQS & QS3 & L0P & L32 & L0H & APS & L0B & SF16 & SFP & SFH & APSS & APSL
                     & SP16 & LOH & LOI & LOSP & SPS & APSK & APLK).
    pose proof ST0 as (RT & SZ & SHB0 & SZS & H4 & H6 & H8 & FS & CL & CW & _ & _ & SL64 & SLW & SD & FP & _ & _).
    unfold A_KD_GD, A_serRelA.A_SER_REL in *.
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    assert (LSB : SHB <= shadow_of L0 /\ shadow_of L0 + 9 <= HIGHMEM_LO).
    { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in QSB, LSB, L0BAND.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    unfold ZdStmt2A.GETDICT_STACK_A in LOSP.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DslcBandA.ser_win_in_dslcA as BANDW.
    destruct (SL64 (L0 + 64) 4 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RL64 & _).
    destruct (deflateGetDictionary_m ds) as (rcv, d) eqn:EG.
    (* auipc a0 ; add s6,a0,ser_win ; mv a0,s4 ; mv a1,s6 ; ld s4,24(s1) ; mv a2,s4 ; jal deflateGetDictionary *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply ExecF.evtF_cut.
    { eapply (ZG RNG L HA m F fc) with (lo := lo) (pv := Zp) (dp := AddrA.d_ser_win) (lp := L0 + 64) (dcap := 32768)
        (z := z) (ds := ds) (junk := jw) (jl := wz 0).
      - exact SD.
      - unfold ZdStmtA.zd_preA. rewrite (unsigned_lit sp) by lia.
        split; [exact MI|]. split; [exact RT|]. split; [exact STK|]. split; [unfold ZdStmt2A.GETDICT_STACK_A; lia|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact SZ|].
        split; [rewrite unsigned_lit by (cbn; lia); reflexivity| exact FRM].
      - exact SAP.
      - exact FP.
      - exact CW.
      - lia.
      - lia.
      - exact CL.
      - clear - L32. Z.div_mod_to_equations. lia.
      - right. lia.
      - left. lia.
      - left. lia.
      - rewrite (unsigned_lit sp) by lia. lia.
      - intros a Ha. split; intros HF;
          [destruct (FPA a (or_introl HF)) as (_ & N2 & N3)| destruct (FPA a (or_intror HF)) as (_ & N2 & N3)]; lia.
      - right. lia.
      - exact SLW.
      - exact SL64.
      - exact HW. }
    intros ms1 PO1. cbv beta in PO1. rewrite EG in PO1. cbv beta iota in PO1.
    destruct PO1 as (q0 & q1 & q2 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & fc1 & m1 & -> & FRM1 & RCR
                     & MU1 & WM1 & MI1 & RT1 & STK1 & SZ1 & SD1 & LP1 & DL & DB & junk' & DP1).
    (* the post's zlength is ZIface's twin of Prelim's (both Z.of_nat (length _)); win_preA reads Prelim's *)
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength d) with (zlength d) in *.
    rewrite (unsigned_lit sp) in MU1, STK1 by lia. cbn [app] in MU1.
    kdt_ret.
    assert (BAND1 : forall x, 2147450880 <= x < 17594333495296 ->
                    outside [(AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 64, L0 + 64 + 4); (lo, sp)] x)
      by (intros x Hx; cbn [outside]; repeat split; try exact I; lia).
    (* what the window block reads, at m1 *)
    assert (SHB1 : shbase_ok psegs m1).
    { destruct SHB0 as [GOT SHV]. unfold shbase_ok, A_SHGOT, A_SHVAR in *.
      split; (eapply rw_cells_transport; [eassumption| exact MU1| exact WM1|];
              cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia). }
    assert (SZS1 : bytes_at psegs m1 QS (repeat (Z_to_bv 8 0) 3)).
    { eapply ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|]. intros j Hj; rewrite repeat_length in Hj. apply BAND1. lia. }
    assert (SC1 : A_serU32A.scellsA m1 S s).
    { unfold A_serU32A.scellsA in SC |- *. eapply rw_cells_transport; [exact SC| exact MU1| exact WM1|].
      cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia. }
    assert (SLW1 : slice_okA RNG m1 AddrA.d_ser_win 32768)
      by (eapply kdt_slice_munch; [exact SLW| exact MU1| exact WM1| exact BAND1]).
    assert (FS1 : rw_cells psegs m1 (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))]).
    { eapply rw_cells_transport; [exact FS| exact MU1| exact WM1|].
      cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia. }
    assert (BY1 : bytes_at psegs m1 AddrA.d_ser_win (Stdio.to_bytes d)).
    { apply (proj1 (Startup_kit.rw_cells_app psegs m1 AddrA.d_ser_win [CB (length d) (Stdio.to_bytes d)] _)) in DP1.
      destruct DP1 as ([[_ BYa] _] & _). cbn [cells_bytes cbytes] in BYa. rewrite ?app_nil_r in BYa. exact BYa. }
    assert (SLT1 : rw_cells psegs m1 (SPF + 16) [C8 (wz (QS + 1))]).
    { apply (proj1 (Startup_kit.rw_cells_app psegs m1 (SPF + 16) [C8 (wz (QS + 1))] [C8 (wz (L0 + 64))])) in FS1.
      exact (proj1 FS1). }
    (* the window block: + 0x6e4 .. + 0x7b8 *)
    eapply (A_serWinA.ser_winDA _ RNG S QS sp lo AddrA.d_ser_win (L0 + 64) rcv SPF d (wz 0) s m1).
    - unfold A_serWinA.win_preA.
      split; [exact S8|]. split; [exact SH|]. split; [exact S47|]. split; [exact EQS|]. split; [exact QS3|].
      split; [exact SP16|]. split; [exact LOH|]. split; [lia|]. split; [lia|]. split; [exact APSK|].
      split; [exact MI1|]. split; [exact STK1|]. split; [exact SHB1|]. split; [exact SZS1|]. split; [exact SC1|].
      split; [lia|]. split; [lia|]. split; [exact DB|]. split; [exact LP1|]. split; [exact BY1|].
      split; [lia|]. split; [lia|].
      split; [intros DPOS; destruct (SLW1 AddrA.d_ser_win (zlength d) ltac:(lia) ltac:(lia) DPOS) as (SZd & _); exact SZd|].
      split; [exact RS|]. split; [exact RQS|].
      split; [destruct FP as (_ & _ & F3 & _); rewrite (unsigned_lit sp) in F3 by lia;
              eapply ExecF.rng_sub; [exact F3| unfold ZdStmt2A.GETDICT_STACK_A; lia| lia]|].
      split; [exact RIMG|]. split; [exact RL64|].
      intros DPOS. eapply ExecF.rng_sub; [exact RSW| unfold shadow_of; lia|].
      unfold nshz, shadow_of. rewrite Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - lia.
    - lia.
    - lia.
    - exact SLT1.
    - eapply ExecF.rng_sub; [exact RF| lia| lia].
    - intros m2 z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z20 z22 z28 MU2 WM2 MI2 STK2 SC2 SL2.
      (* + 0x7b8: li a0,0 ; li a1,-8 ; sb a1,4(s10) ; sb a1,6(s10) ; sb a1,8(s10) *)
      assert (MUF : munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9);
                           (AddrA.d_ser_win, AddrA.d_ser_win + 32768)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]].
        - unfold sub_fp; intros x HX; cbn [outside] in HX |- *; clear - HX; decompose [and] HX.
          repeat split; try exact I; lia.
        - unfold sub_fp; intros x HX; cbn [outside] in HX |- *; clear - HX LOSP; decompose [and] HX.
          repeat split; try exact I; lia. }
      pose proof (wmono_trans _ _ _ _ WM1 WM2) as WMF.
      assert (BAND2 : forall x, 2147450880 <= x < 17594333495296 -> outside [(sp - 16, sp); (S, S + 20)] x)
        by (intros x Hx; cbn [outside]; repeat split; try exact I; lia).
      assert (TR12 : forall A cs, rw_cells psegs m A cs ->
                     (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 2147450880 <= x < 17594333495296) ->
                     rw_cells psegs m2 A cs).
      { intros A cs HC HB. eapply ShadowKitA.rw_cells_munch; [| exact MU2| intros x Hx; apply BAND2; apply HB; exact Hx].
        eapply ShadowKitA.rw_cells_munch; [exact HC| exact MU1| intros x Hx; apply BAND1; apply HB; exact Hx]. }
      pose proof (TR12 _ _ H4 ltac:(intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
                                    lia)) as H4'.
      pose proof (TR12 _ _ H6 ltac:(intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
                                    lia)) as H6'.
      pose proof (TR12 _ _ H8 ltac:(intros x Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
                                    lia)) as H8'.
      clear TR12.
      assert (FS2 : rw_cells psegs m2 (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))]).
      { eapply rw_cells_transport; [exact FS1| exact MU2| exact WM2|].
        cbn [cells_size csize Nat.add disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia. }
      unfold A_serU32A.scellsA in SC2.
      clear MU1 MU2 WM1 WM2 SL2 H4 H6 H8 FS FS1 SLT1 SC SC1 MI MI1 STK STK1.
      zstep. zstep.
      zstep; rewrite ShadowKitA.le1_Z; mem_after_store.
      zstep; rewrite ShadowKitA.le1_Z; mem_after_store.
      zstep; rewrite ShadowKitA.le1_Z; mem_after_store.
      eapply K; [exact MUF| exact WMF| exact FRM1| exact MI2| exact STK2| | exact H4'| exact H6'| exact H8'| exact FS2].
      unfold A_serU32A.scellsA. exact SC2.
  Qed.

  (** KD_TAIL: from ZS_D's exit (+ 0x64c) to the shared epilogue A_serRelA.A_SER_REL (+ 0x7cc) *)
  Lemma ser_kdtailA : forall (Q : machine_state -> Prop) (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z)
      (LA : list ablk3) (t : DslZlib.zt) (z : zstrm) (ds : deflate_state) (S QS L0 SPF Zp sp lo : Z) (s : list Z)
      (jw : list (bv 8)) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x28 x29 x30 x31 : word),
    (* S, as KD_HEAD and A_serU32A.ser_u32A *)
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    (* the locals' frame, as KD_HEAD (the placement line is A_serEntA.ser_setupA's premise, word for word) *)
    0 < L0 -> L0 mod 32 = 0 -> L0 + 68 <= 2^47 -> (L0 + 68 <= S \/ S + 20 <= L0 + 32) ->
    ((ATOP + 4096 <= L0 /\ L0 + 96 <= SPF)
     \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk L0
          (L0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)) ->
    (* the aligned frame's two slots (16(s1) = QS + 1, 24(s1) = L0 + 64), as KD_HEAD *)
    SPF mod 16 = 0 -> 0 < SPF -> SPF + 32 <= 2^47 ->
    (SPF + 32 <= S \/ S + 20 <= SPF + 16) -> (SPF + 32 <= L0 + 32 \/ L0 + 68 <= SPF + 16) ->
    (* the free stack [lo, sp) of the calls (deflateGetDictionary's GETDICT_STACK_A = 4128 is the deepest) *)
    sp mod 16 = 0 -> HIGHMEM_LO <= lo -> AddrA.img_hi <= lo -> lo + GETDICT_STACK_A <= sp -> sp <= SPF + 16 ->
    (S + 20 <= lo \/ sp <= S) -> (L0 + 68 <= lo \/ sp <= L0 + 32) ->
    (* the machine *)
    mem_inv psegs m -> rt_cellsA m -> stk psegs m lo sp -> stk_shz0 psegs m sp GETDICT_STACK_A ->
    frm0 fc -> shbase_ok psegs m ->
    (* S's cells and their zero shadow; KD_HEAD's post (carried through ZS_D): the cells, their shadow bytes, the slots *)
    bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) -> A_serU32A.scellsA m S s ->
    rw_cells psegs m (L0 + 32) [C4 (wz 0)] -> rw_cells psegs m (L0 + 48) [C4 (wz 0)] -> rw_cells psegs m (L0 + 64) [C4 (wz 0)] ->
    rw_cells psegs m (shadow_of L0 + 4) [C1 (Z_to_bv 8 4)] -> rw_cells psegs m (shadow_of L0 + 6) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m (shadow_of L0 + 8) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))] ->
    (* ser_win (a dsl.c static; inside the GETD band by DslcBandA.ser_win_in_dslcA) and the three cells, as slices *)
    rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 32768) jw] ->
    slice_okA RNG m (L0 + 32) 4 -> slice_okA RNG m (L0 + 48) 4 -> slice_okA RNG m (L0 + 64) 4 ->
    slice_okA RNG m AddrA.d_ser_win 32768 ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (shadow_of L0 + 4) 5 -> rng RNG (SPF + 16) 16 ->
    rng RNG (shadow_of AddrA.d_ser_win) 4096 -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (* the stream: ZdStmt2A's preamble at sp; the stream lies apart from S, the cells and ser_win *)
    srep_defA m L HA Zp z ds -> stk_apartA L Zp ds lo (wz sp) -> zd_fpA RNG m L Zp ds (wz sp) GETDICT_STACK_A ->
    (forall a, fp_strmA Zp a \/ fp_blksA L (def_blksA ds) a ->
       ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (AddrA.d_ser_win <= a < AddrA.d_ser_win + 32768)) ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    (* the tables (deflateBound's header): A_dbStmt's premises; the tables lie apart from S, the cells, the free stack *)
    trepA m t LA HA ->
    (ds_gzhead ds <> 0 ->
       In (ds_gzhead ds) (map fst (DslZlib.zt_heads t))
       /\ (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    (forall blk, In blk LA -> slice_okA RNG m (snd (fst blk)) (snd blk)) ->
    (forall blk, In blk LA -> snd (fst blk) + snd blk <= lo \/ sp <= snd (fst blk)) ->
    (forall a, tfpA t LA HA a -> ~ (S <= a < S + 20) /\ ~ (L0 + 32 <= a < L0 + 68) /\ ~ (lo <= a < sp)) ->
    (* at + 0x7cc *)
    (forall (m' : mem) (fc' : bv 32) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y22 y28 y29 y30 y31 : word),
       munch [(lo, sp); (S, S + 20); (L0 + 32, L0 + 68); (shadow_of L0 + 4, shadow_of L0 + 9);
              (AddrA.d_ser_win, AddrA.d_ser_win + 32768)] m m' -> wmono psegs m m' ->
       frm0 fc' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serU32A.scellsA m' S (s ++ ZSerPub.ser_pending (deflatePending14_m ds)
                                ++ DslState.ser_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0)
                                ++ DslZlib.ser_window (deflateGetDictionary_m ds)) ->
       rw_cells psegs m' (shadow_of L0 + 4) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegs m' (shadow_of L0 + 6) [C1 (Z_to_bv 8 (-8))] ->
       rw_cells psegs m' (shadow_of L0 + 8) [C1 (Z_to_bv 8 (-8))] ->
       rw_cells psegs m' (SPF + 16) [C8 (wz (QS + 1)); C8 (wz (L0 + 64))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 (wz SPF) (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 (wz S) y20
                                 (wz (S + 8)) y22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                                 y28 y29 y30 y31)
                            F (wz A_serRelA.A_SER_REL) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz SPF) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp)
                              (wz (S + 8)) x22 (wz SHB) (wz (L0 + 48)) (wz (L0 + 32)) (wz (shadow_of L0)) (wz L0)
                              x28 x29 x30 x31)
                         F (wz A_KD_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros S8 SH S47 EQS QS3 L0P L32 L0H APS L0B SF16 SFP SFH APSS APSL SP16 LOH LOI LOSP SPS APSK APLK
           MI RT STK SZ FRM SHB0 SZS SC CP CB CL H4 H6 H8 FS CW SL32 SL48 SL64 SLW RS RQS RH RF RSW RIMG
           SD SAP FP FPA HW TR GZN LAS LAP TFA K.
    assert (G : kdt_geoA S QS L0 SPF sp lo)
      by (unfold kdt_geoA; repeat (split; [assumption|]); assumption).
    assert (ST0 : kdt_stA RNG L HA LA t z ds QS L0 SPF Zp sp jw m)
      by (unfold kdt_stA; repeat (split; [assumption|]); assumption).
    eapply (kdt_pendA Q RNG L HA LA t z ds S QS L0 SPF Zp sp lo s jw m F fc); try eassumption.
    intros m1 fc1 v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v22 v28 v29 v30 v31 MU1 WM1 FRM1 MI1 STK1 SC1.
    pose proof (kdt_st_munch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G SAP FPA TFA ST0 MU1 WM1) as ST1.
    eapply (kdt_boundA Q RNG L HA LA t z ds S QS L0 SPF Zp sp lo _ jw m1 F fc1); try eassumption.
    intros m2 fc2 w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w22 w28 w29 w30 w31 MU2 WM2 FRM2 MI2 STK2 SC2.
    pose proof (kdt_st_munch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G SAP FPA TFA ST1 MU2 WM2) as ST2.
    eapply (kdt_winA Q RNG L HA LA t z ds S QS L0 SPF Zp sp lo _ jw m2 F fc2); try eassumption.
    intros m3 fc3 u1 u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u20 u22 u28 u29 u30 u31 MU3 WM3 FRM3 MI3 STK3 SC3 E4 E6 E8 FS3.
    eapply K; [| | exact FRM3| exact MI3| exact STK3| | exact E4| exact E6| exact E8| exact FS3].
    - pose proof (munch_trans _ _ _ _ MU1 MU2) as MU12.
      eapply munch_trans; [eapply munch_weaken; [| exact MU12]| exact MU3].
      unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia.
    - eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3].
    - rewrite <- !app_assoc in SC3. exact SC3.
  Qed.
End SerKDefTailA.