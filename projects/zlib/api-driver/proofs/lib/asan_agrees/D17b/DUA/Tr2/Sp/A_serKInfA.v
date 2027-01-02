(*           (               ; claim                     ,            's hand-off       ,                  ),             the
   K_INF arm of the r2 ASan dsl_serialize (          cut,            's                    rows KI_HEAD / KI_TAIL), walked by
   symbol + offset on the r2 ASan listing (                           ). New name on purpose: A_serKiA is the GONE 11-15 kit.
   - ser_kiheadA (KI_HEAD): A_serEntA.A_SER_K4 (+ 0x138) .. + 0x180, the tag + 0x2e0 .. + 0x318, to + 0x31c (           's
     A_serZsA.zs_pcA false): s8 := L0 + 80 (the length cell) := 0, its shadow byte (L0's 10) := 4, s5 := S + 8,
     s9 := shadow (S + 8); the tag 'I' (73) hashed into S, or S + 16 := 1 at the 4 MiB cap.
   - ser_kitailA (KI_TAIL): + 0x408 .. + 0x520 (cap path + 0x89c .. + 0x8b8 inside A_serWinA): inflateMark, its i64 by two
     dsl_ser_u32, inflateGetDictionary (dp = ser_win, lp = L0 + 80), the window (A_serWinA.ser_winIA), the join (shadow
     byte 10 := 0xf8), to A_serRelA.A_SER_REL with a0 = 0.
   Statements first (   ): to           , copy            , before the walks. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serWinA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_serRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt A_igdwStmt A_igdwStmtGD ZiPureStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serkit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** + 0x31c: the z_stream head ZS_I (           's A_serZsA.zs_pcA false, the same value) *)
Definition A_KI_ZS : Z := (addr! (AddrA.f_dsl_serialize + 0x31c)).
(** + 0x408: K_INF's tail (A_serZsA.zs_endA false) *)
Definition A_KI_TAIL : Z := (addr! (AddrA.f_dsl_serialize + 0x408)).

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** KI_TAIL's facts at + 0x408 (ZS_I's post over KI_HEAD's cells):
    - S, S's shadow and the stack as dsl_ser_u32 and the two zlib calls take them (GetDictionary's window, 4160 bytes, is
      the deepest);
    - the inflate stream: inflateMark_stmtA / inflateGetDictionary_stmtA2's representation, CAR and footprint; its
      intervals apart from S, from L0's 96-byte locals and from ser_win;
    - L0 (the locals' frame) on either branch: above the image and below the shadow band (the fake frame: ablk's AIMG_HI
      floor), or in HighMem (the real stack: ATOP's); its length cell (KI_HEAD's 0) and that cell's shadow byte
      (KI_HEAD's 4), with GetDictionary's slice facts for the cell;
    - ser_win (GetDictionary's dp, 32768 bytes; a dsl.c static, inside GetDictionary's band) with its slice facts *)
Definition kit_preA (RNG : footprint) (S QS sp lo L0 pv : Z) (L : N -> option ablk3) (HA : Z -> option Z)
    (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zstrm)
    (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (wj : list byte) (s : list Z)
    (m : mem) : Prop :=
  S mod 8 = 0 /\ HIGHMEM_LO <= S /\ S + 20 <= 2^47 /\ QS = Z.shiftr S 3 + SHB /\ QS + 3 <= S
  /\ sp mod 16 = 0 /\ AddrA.img_hi <= lo /\ HIGHMEM_LO <= lo
  /\ lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A <= sp /\ sp <= 2^47
  /\ (S + 20 <= lo \/ sp <= S)
  /\ mem_inv psegs m /\ RtCellsA.rt_cellsA m /\ stk psegs m lo sp
  /\ stk_shz0 psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A
  /\ bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) /\ A_serU32A.scellsA m S s
  (* the stream *)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m L HA pv z ist
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA L pv ist lo (wz sp)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m L pv ist
  /\ Forall (fun iv => (snd iv <= S \/ S + 20 <= fst iv) /\ (snd iv <= L0 \/ L0 + 96 <= fst iv)
                       /\ (snd iv <= AddrA.d_ser_win \/ AddrA.d_ser_win + 32768 <= fst iv))
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L pv ist)
  (* L0: the branch disjunction, the length cell and its shadow byte *)
  /\ L0 mod 32 = 0
  /\ ((AddrA.img_hi <= L0 /\ L0 + 96 <= SHB) \/ (HIGHMEM_LO <= L0 /\ L0 + 96 <= 2^47))
  /\ (L0 + 84 <= lo \/ sp <= L0 + 80) /\ (L0 + 84 <= S \/ S + 20 <= L0 + 80)
  /\ rw_cells psegs m (L0 + 80) [C4 (wz 0)] /\ rw_cells psegs m (shadow_of L0 + 10) [C1 (Z_to_bv 8 4)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m (L0 + 80) 4
  (* ser_win *)
  /\ rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 32768) wj]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m AddrA.d_ser_win 32768
  (* the footprint *)
  /\ rng RNG S 20 /\ rng RNG QS 3
  /\ rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A)
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A
  /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
  /\ rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)
  /\ rng RNG (shadow_of L0 + 10) 1.

Section SerKInfA.
  Context {rc : runConstT}.

  (* a zero shadow byte of S at offset [k] of its shadow [B], read at address [a] (A_serBytesA's srd) *)
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  (** KI_HEAD: from the dispatch's kind-4 exit (A_serEntA.ser_dispA: a0 = 4, a1 = 2, s5 = 4, s3 = S, s4 = the stream Zp,
      s6 = n, s7 = SHB, s10 = shadow L0, s11 = L0) to the z_stream head with S's stream extended by the tag 73 (DslState's
      ser_tag 73 = [73]; at the cap the bytes stay and the flag goes to 1, as scellsA says). Writes a0 .. a2, s5, s8, s9;
      memory: the length cell, its shadow byte, S *)
  Lemma ser_kiheadA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS L0 Zp n : Z) (s : list Z)
      (jw : word) (b10 : byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x24 x25 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < L0 -> L0 mod 32 = 0 -> L0 + 84 <= 2^47 -> (L0 + 84 <= S \/ S + 20 <= L0 + 80) ->
    (shadow_of L0 + 11 <= QS \/ QS + 3 <= shadow_of L0 + 10) -> (L0 + 84 <= QS \/ QS + 3 <= L0 + 80) ->
    (L0 + 84 <= shadow_of L0 + 10 \/ shadow_of L0 + 11 <= L0 + 80) ->
    mem_inv psegs m -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) -> A_serU32A.scellsA m S s ->
    rw_cells psegs m (L0 + 80) [C4 jw] -> rw_cells psegs m (shadow_of L0 + 10) [C1 b10] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG (L0 + 80) 4 -> rng RNG (shadow_of L0 + 10) 1 ->
    (forall (m' : mem) (y10 y11 y12 : word),
       munch [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> A_serU32A.scellsA m' S (s ++ [73]) ->
       rw_cells psegs m' (L0 + 80) [C4 (wz 0)] -> rw_cells psegs m' (shadow_of L0 + 10) [C1 (Z_to_bv 8 4)] ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp) (wz (S + 8))
                                 (wz n) (wz SHB) (wz (L0 + 80)) (wz (QS + 1)) (wz (shadow_of L0)) (wz L0) x28 x29 x30 x31)
                            F (wz A_KI_ZS) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) (wz 2) x12 x13 x14 x15 x16 x17 x18 (wz S) (wz Zp) (wz 4)
                              (wz n) (wz SHB) x24 x25 (wz (shadow_of L0)) (wz L0) x28 x29 x30 x31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serEntA.A_SER_K4) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros S8 SH S47 EQS QS3 L0P L32 L84 LSA LSHA LQA LSD MI SZS SC LC SC10 RS RQS RL RSH K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_serEntA.A_SER_K4, A_KI_ZS in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in QSB.
    assert (SHL : SHB <= shadow_of L0 /\ shadow_of L0 + 11 <= HIGHMEM_LO).
    { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in SHL.
    pose proof (munch_refl [(L0 + 80, L0 + 84); (shadow_of L0 + 10, shadow_of L0 + 11); (S, S + 20)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold A_serU32A.scellsA in SC.
    (* the cap as an abstract K (never computed: 4194304 in unary is the stepping tactics' trap) *)
    remember (Z.to_nat 4194304) as KC eqn:EK.
    assert (EKZ : Z.of_nat KC = 4194304) by (rewrite EK; apply Z2Nat.id; lia).
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    (* addi s8,s11,80 ; sb a0,10(s10) (the length cell's shadow := 4) ; addi s5,s3,8 ; sw zero,0(s8) *)
    zstep. zstep. try rewrite le1_Z; try mem_after_store. zstep. zstep.
    (* srli s9,s5,3 ; add s9,s9,s7 : S + 8's shadow *)
    zstep. zstep.
    rewrite (A_serBytesA.shr_off S 8 1) by lia. rewrite <- EQS.
    lazymatch goal with M : munch _ _ ?mf |- _ =>
      assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
        by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
            [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                   repeat split; try exact I; lia]) end.
    srd SZS1 1 (wa (QS + 1)).
    (* lbu a0,0(s9) ; bnez not taken ; ld a0,0(s5) = c ; srli a1,a0,22 ; beqz a1 *)
    zstep. zstep. if_false.
    zstep. zstep. zstep.
    set (c := zlength (firstn KC s)) in *.
    assert (CL : 0 <= c <= 4194304) by (subst c; unfold zlength; rewrite length_firstn; lia).
    replace (Z.land c 18446744073709551615) with c
      by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    destruct (Z.eq_dec c 4194304) as [CAP|ROOM].
    - (* the cap: beqz not taken ; addi a0,s3,16 ; srli a1,a0,3 ; add a1,a1,s7 ; lb a1 = shadow (S + 16) ; bnez not taken ;
         li a1,1 ; sw a1,0(a0) ; j + 0x31c *)
      abstract (rewrite CAP; brF_f Br; clear Br;
      zstep; zstep; zstep;
      rewrite (A_serBytesA.shr_off S 16 2) by lia; rewrite <- EQS;
      srd SZS1 2 (wa (QS + 2));
      zstep; zstep; if_false;
      zstep; zstep; zstep;
      eapply K; [exact MU| exact WM| exact MI|
        (assert (LS : (KC <= length s)%nat) by (subst c; unfold zlength in CAP; rewrite length_firstn in CAP; lia);
         unfold A_serU32A.scellsA; rewrite <- EK;
         rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) LS); cbn [firstn]; rewrite app_nil_r; fold c;
         replace (zlength (s ++ [73]) <=? 4194304) with false
           by (symmetry; apply Z.leb_gt; unfold zlength in *; rewrite length_app; cbn [length]; lia);
         assumption) | assumption| assumption]).
    - (* room: beqz taken to the tag + 0x2e0 *)
      brF_t_by Br ltac:(rewrite ?Z.shiftr_div_pow2 in Br by lia; change 18446744073709551615 with (Z.ones 64) in Br;
                        rewrite ?Z.land_ones in Br by lia; Z.div_mod_to_equations; lia).
      clear Br.
      (* srli a1,s3,3 ; add a1,a1,s7 ; lbu a1 = shadow (S) ; bnez not taken *)
      zstep. zstep. rewrite <- EQS.
      srd SZS1 0 (wa QS).
      zstep. zstep. if_false.
      (* ld a1,0(s3) = the hash ; li a2,1 ; slli a2,a2,40 ; xori a1,a1,73 ; addi a2,a2,435 ; mul a1,a1,a2 *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      (* the rest in its own constant: one proof term of the whole branch overflows the kernel's stack at Qed *)
      abstract (assert (LS : (length s < KC)%nat)
        by (subst c; unfold zlength in ROOM, CL; rewrite length_firstn in ROOM, CL; lia);
      assert (FS : firstn KC s = s) by (apply firstn_all2; lia);
      pose proof (H_serbytes.fnv64_range (firstn KC s)) as Rh;
      replace (Z.land (fnv64 (firstn KC s)) 18446744073709551615) with (fnv64 (firstn KC s))
        by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia);
      replace (wz (Z.lxor (fnv64 (firstn KC s)) 73 * 1099511628211)) with (wz (fnv64 (s ++ [73])))
        by (rewrite FS, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
            change 18446744073709551615 with (Z.ones 64);
            rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity);
      (* sd a1,0(s3) : the hash *)
      zstep;
      (* lbu a1,0(s9) = shadow (S + 8) ; bnez not taken ; addi a0,a0,1 ; sd a0,0(s5) : the count *)
      lazymatch goal with M : munch _ _ ?mf |- _ =>
        assert (SZS2 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
          by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
              [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                     repeat split; try exact I; lia]) end;
      srd SZS2 1 (wa (QS + 1));
      zstep; zstep; if_false;
      zstep; zstep;
      (eapply K; [exact MU| exact WM| exact MI|
        (unfold A_serU32A.scellsA; rewrite <- EK;
         assert (CS : c = zlength s) by (subst c; rewrite FS; reflexivity);
         rewrite (firstn_all2 (s ++ [73])) by (rewrite length_app; cbn [length]; lia);
         replace (zlength (s ++ [73])) with (c + 1) by (rewrite CS; unfold zlength; rewrite length_app; cbn [length]; lia);
         replace (c + 1 <=? 4194304) with true by (symmetry; apply Z.leb_le; lia);
         lazymatch goal with H : rw_cells psegs _ S (C8 _ :: _) |- _ =>
           rewrite ?FS in H;
           replace (zlength s <=? 4194304) with true in H by (symmetry; apply Z.leb_le; lia);
           exact H end) | assumption| assumption])).
  Qed.

  (* ===================================================================== *)
  (** ** KI_TAIL: + 0x408 .. + 0x520 to A_serRelA.A_SER_REL                *)
  (* ===================================================================== *)
  (** 11-15 A_serKtA.v l.89 (    copy, same name; the AU twin A_serinfW.kw_i64w_words is the same text): a long's two
      words, dsl_ser_u32 of sext.w and then of sra 32 *)
  Lemma i64w_words : forall t, -2^63 <= t < 2^63 ->
    DslState.ser_u32 (bv_swrap 32 (Z.land t 18446744073709551615 + 0))
    ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 t)) 32)
    = DslState.ser_i64 t.
  Proof.
    intros t Ht.
    assert (E : Z_to_bv 64 t = Z_to_bv 64 (t mod 2^64)) by (apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity).
    rewrite E. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    pose proof (H_serkit.u64_words (t mod 2^64) ltac:(apply Z.mod_pos_bound; lia)) as U.
    replace (t mod 2 ^ 64 mod 18446744073709551616) with (t mod 2^64) in U
      by (change 18446744073709551616 with (2^64); rewrite Z.mod_mod by lia; reflexivity).
    rewrite U.
    unfold DslState.ser_i64, DslState.ser_u64, m64, ones64.
    change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones by lia. reflexivity.
  Qed.

  (** the runtime's cells lie in the image (A_hclearA.rt_cellsA_munch's side condition) *)
  Lemma kit_rt_img : forall x, A_hclearA.A_rt_pages x -> AddrA.img_lo <= x < AddrA.img_hi.
  Proof. intros x H. unfold A_hclearA.A_rt_pages in H. lia. Qed.

  (** a stream address and its interval (A_irwStmt.strm_ivlsIA) *)
  Lemma kit_fp_ivl : forall (L : N -> option ablk3) pv ist a,
    LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a ->
    exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L pv ist)
               /\ fst iv <= a < snd iv.
  Proof.
    intros L pv ist a [H|(b & blk & IB & LB & R)].
    - exists (pv, pv + 112). split; [left; reflexivity| unfold LibRepA.fp_strmA in H; cbn [fst snd]; lia].
    - eexists. split.
      + right. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA. apply in_flat_map.
        exists b. split; [exact IB|]. rewrite LB. left. reflexivity.
      + cbn [fst snd]. exact R.
  Qed.

  (** a stream address lies in LowMem or HighMem (its slice's asan_win) *)
  Lemma kit_fp_amem : forall RNG (m : mem) (L : N -> option ablk3) pv ist a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m L pv ist ->
    LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a -> amem_rng a 9.
  Proof.
    intros RNG m L pv ist a (FS & FB) [H|(b & blk & IB & LB & R)].
    - unfold LibRepA.fp_strmA in H.
      destruct (FS a 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & (AR & _) & _). exact AR.
    - destruct (FB b blk IB LB a 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & (AR & _) & _). exact AR.
  Qed.

  (** the stream's addresses and their shadow bytes miss the stack below sp, S and the length cell's shadow byte *)
  Lemma kit_fp_out : forall RNG (m : mem) (L : N -> option ablk3) pv ist (S lo sp L0 : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m L pv ist ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA L pv ist lo (wz sp) -> 0 <= sp < 2^64 ->
    Forall (fun iv => (snd iv <= S \/ S + 20 <= fst iv) /\ (snd iv <= L0 \/ L0 + 96 <= fst iv)
                      /\ (snd iv <= AddrA.d_ser_win \/ AddrA.d_ser_win + 32768 <= fst iv))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L pv ist) ->
    HIGHMEM_LO <= lo -> HIGHMEM_LO <= S -> L0 mod 32 = 0 -> 0 <= L0 -> L0 + 96 <= 2^47 ->
    forall a, LibRepA.with_shadowA (fun a => LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a) a ->
      (a < lo \/ sp <= a) /\ (a < S \/ S + 20 <= a) /\ (a < shadow_of L0 + 10 \/ shadow_of L0 + 11 <= a).
  Proof.
    intros RNG m L pv ist S lo sp L0 FP AP SPR IV LOH SH L32 L0P L0H a [H|(a' & H & ->)].
    - pose proof (kit_fp_amem RNG m L pv ist a FP H) as AM.
      destruct (kit_fp_ivl L pv ist a H) as (iv & IN & R).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA in AP.
      rewrite Forall_forall in AP, IV. specialize (AP iv IN). specialize (IV iv IN). rewrite unsigned_lit in AP by lia.
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      Z.div_mod_to_equations. lia.
    - pose proof (kit_fp_amem RNG m L pv ist a' FP H) as AM.
      destruct (kit_fp_ivl L pv ist a' H) as (iv & IN & R).
      rewrite Forall_forall in IV. specialize (IV iv IN).
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      Z.div_mod_to_equations. lia.
  Qed.

  (** srep_infA over a munch that misses the stream and its shadow (ZiRepLawsA.srep_infA_frame) *)
  Lemma kit_srep_munch : forall (m m' : mem) W (L : N -> option ablk3) HA pv z ist,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m L HA pv z ist -> munch W m m' ->
    wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 ->
       LibRepA.with_shadowA (fun a => LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA L (LibRepA.inf_blksA ist) a) a ->
       outside W a) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m' L HA pv z ist.
  Proof.
    intros m m' W L HA pv z ist SR MU WM OUT.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepLawsA.srep_infA_frame m m' L HA pv z ist SR).
    intros a Ha PA. split; [| apply WM].
    apply MU. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa_unsigned a Ha). apply OUT; assumption.
  Qed.

  (** a slice's facts over a munch that misses the shadow band, the bounds from the slice itself (A_serWinA's helper) *)
  Lemma kit_slice_munch : forall RNG (m m' : mem) W A k,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m A k -> munch W m m' ->
    wmono psegs m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m' A k.
  Proof.
    intros RNG m m' W A k H MU WM BAND.
    destruct (Z_lt_le_dec 0 k) as [KP|KN].
    - destruct (H A k ltac:(lia) ltac:(lia) KP) as (_ & (AR & _) & _). unfold amem_rng, SHB, HIGHMEM_LO in AR.
      eapply A_serWinA.slice_okIA_munchA; [exact H| exact MU| exact WM| exact BAND| lia| lia].
    - intros P n H1 H2 H3. lia.
  Qed.

  Lemma kit_strm_fp_munch : forall RNG (m m' : mem) W (L : N -> option ablk3) pv ist,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m L pv ist -> munch W m m' ->
    wmono psegs m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m' L pv ist.
  Proof.
    intros RNG m m' W L pv ist (F1 & F2) MU WM BAND. split.
    - eapply kit_slice_munch; eassumption.
    - intros b blk IB LB. eapply kit_slice_munch; [exact (F2 b blk IB LB)| exact MU| exact WM| exact BAND].
  Qed.

  Lemma kit_stkz_munch : forall (m m' : mem) W sp k, stk_shz0 psegs m sp k -> munch W m m' ->
    0 <= sp - k -> sp <= 2^47 -> 0 < k -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> stk_shz0 psegs m' sp k.
  Proof.
    intros m m' W sp k H MU H1 H2 H3 BAND. unfold stk_shz0 in *.
    eapply A_u32.shz0_munch; [lia| lia| lia| exact BAND| exact H| exact MU].
  Qed.

  (* a cell / byte fact carried over a munch whose windows miss it (in place) *)
  Local Ltac kcell H mn MU :=
    lazymatch type of H with rw_cells psegs ?mo ?A ?cs =>
      let T := fresh "RC" in
      assert (T : rw_cells psegs mn A cs)
        by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch psegs);
            [exact H| exact MU| intros ?x ?Hx;
             cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.csize] in Hx;
             rewrite ?Nat.add_0_r in Hx; rewrite ?Z2Nat.id in Hx by lia;
             cbn [Z.of_nat Pos.of_succ_nat Pos.succ Nat.add] in Hx;
             cbn [outside]; repeat split; try exact I; lia]);
      clear H; rename T into H
    end.
  Local Ltac kbytes H mn MU :=
    lazymatch type of H with bytes_at psegs ?mo ?A ?bs =>
      let T := fresh "RB" in
      assert (T : bytes_at psegs mn A bs)
        by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch psegs);
            [exact H| exact MU| intros ?i ?Hi; rewrite ?repeat_length in Hi; cbn [outside]; repeat split; try exact I; lia]);
      clear H; rename T into H
    end.
  Local Ltac kslice H mn MU WM :=
    lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA ?R ?mo ?A ?k =>
      let T := fresh "RS" in
      assert (T : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA R mn A k)
        by (eapply kit_slice_munch; [exact H| exact MU| exact WM| intros ?x ?Hx; unfold SHB, HIGHMEM_LO in Hx;
                                                                   cbn [outside]; repeat split; try exact I; lia]);
      clear H; rename T into H
    end.

  (** the two zlib calls, as their placed contracts (                 ): inflateMark (ZiPureStmtA) and the GETD-band
      edition of inflateGetDictionary (A_igdwStmtGD,         ) *)
  Hypothesis IMARK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.inflateMark_stmtA.
  Hypothesis IGDW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmtGD.inflateGetDictionary_stmtA2.

  (** KI_TAIL: mv a0,s4 ; jal inflateMark ; its long by two dsl_ser_u32 (sext.w, then sra 32) ; s6 := ser_win ;
      inflateGetDictionary (s4, ser_win, s8 = L0 + 80) ; the window (A_serWinA.ser_winIA, + 0x444 .. + 0x514) ;
      li a0,0 ; li a1,-8 ; sb a1,10(s10) (the length cell's shadow byte back to 0xf8) ; j + 0x7cc.
      S's stream grows by ser_i64 (inflateMark_m ist) ++ ser_window (inflateGetDictionary_m ist); the stream is read only.
      Writes ra, the a / t registers, s4, s6; memory: the stack below sp, S, ser_win, the length cell, its shadow byte *)
  Lemma ser_kitailA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS sp lo L0 pv : Z)
      (L : N -> option ablk3) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zstrm)
      (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (wj : list byte) (s : list Z)
      (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x28 x29 x30 x31 : word),
    kit_preA RNG S QS sp lo L0 pv L HA z ist wj s m -> frm0 fc ->
    (forall (m' : mem) (fc' : bv 32) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y22 y28 y29 y30 y31 : word),
       frm0 fc' ->
       munch [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
              (shadow_of L0 + 10, shadow_of L0 + 11)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo sp ->
       stk_shz0 psegs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m' L HA pv z ist ->
       A_serU32A.scellsA m' S
         (s ++ DslState.ser_i64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m ist)
            ++ DslZlib.ser_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateGetDictionary_m ist)) ->
       rw_cells psegs m' (shadow_of L0 + 10) [C1 (Z_to_bv 8 248)] ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17 x18 (wz S) y20
                                 (wz (S + 8)) y22 (wz SHB) (wz (L0 + 80)) (wz (QS + 1)) (wz (shadow_of L0)) (wz L0)
                                 y28 y29 y30 y31)
                            F (wz A_serRelA.A_SER_REL) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz pv)
                              (wz (S + 8)) x22 (wz SHB) (wz (L0 + 80)) (wz (QS + 1)) (wz (shadow_of L0)) (wz L0)
                              x28 x29 x30 x31)
                         F (wz A_KI_TAIL) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE FC0 K.
    destruct PRE as (S8 & SH & S47 & EQS & QS3 & SP16 & LOI & LOH & LOS & SP47 & SAP & MI & RT & ST & SZ0 & SZS & SC
                     & SR & CAR & ZAP & ZFP & IVA & L32 & L0D & LPS & LPSS & LPC & SBC & LSL & WIN & WSL
                     & RS & RQS & RSTK & RIMG & RSIMG & RSB).
    unfold A_KI_TAIL in *.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A with 4160 in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (L0R : 0 <= L0 /\ L0 + 96 <= 2^47) by (unfold SHB, HIGHMEM_LO in L0D; lia).
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in QSB.
    assert (SHL : SHB <= shadow_of L0 /\ shadow_of L0 + 12 <= HIGHMEM_LO).
    { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in SHL.
    set (mk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m ist) in *.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateGetDictionary_m ist) as [rcv d] eqn:GD.
    (* mv a0,s4 ; jal inflateMark *)
    zstep. zstep.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut psegs RNG).
    { eapply (IMARK RNG m L HA F fc); [exact SR| | exact ZAP| ].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_preA,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A.
        rewrite USP. split; [exact MI|]. split; [exact RT|]. split; [exact ST|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [| split; [vm_compute; reflexivity| exact FC0]].
        unfold stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (sp - 4160) 4160);
          [lia| lia| lia| lia| lia| exact SZ0].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_fpA,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A.
        rewrite USP. split; [exact RIMG|]. split; [exact RSIMG|]. split; [| exact ZFP].
        eapply rng_sub; [exact RSTK| lia| lia]. }
    intros ms1 (RMK & ZR).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.zi_retLA in ZR.
    destruct ZR as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc1 & m1
                    & EQ1 & FC1 & MU1 & WM1 & MI1 & RT1 & ST1 & SZ1 & SR1).
    subst ms1. rewrite USP in MU1, ST1, SZ1. cbn [app] in MU1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* the facts at m1 (inflateMark's window: the stack below sp) *)
    pose proof ZFP as ZFP0.
    unfold A_serU32A.scellsA in SC.
    kbytes SZS m1 MU1. kcell SC m1 MU1. kcell LPC m1 MU1. kcell SBC m1 MU1. kcell WIN m1 MU1.
    kslice LSL m1 MU1 WM1. kslice WSL m1 MU1 WM1.
    assert (ZFP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m1 L pv ist)
      by (eapply kit_strm_fp_munch; [exact ZFP| exact MU1| exact WM1|
                                     intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (SZ01 : stk_shz0 psegs m1 sp 4160)
      by (eapply kit_stkz_munch; [exact SZ0| exact MU1| lia| lia| lia|
                                  intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (MUa : munch [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
                         (shadow_of L0 + 10, shadow_of L0 + 11)] m m1)
      by (eapply munch_weaken; [| exact MU1]; intros ?x ?Hx; cbn [outside] in Hx |- *; exact (conj (proj1 Hx) I)).
    rename WM1 into WMa. clear ZFP SZ0 SZ1 MU1 MI RT ST SR.
    assert (SHB1 : shbase_ok psegs m1) by (destruct RT1 as (SB & _); exact SB).
    assert (RSP : rng RNG (sp - 16) 16) by (eapply rng_sub; [exact RSTK| lia| lia]).
    change (A_serU32A.scellsA m1 S s) in SC.
    (* mv s6,a0 ; sext.w a1,a0 ; mv a0,s3 ; jal dsl_ser_u32 (S, the mark's low word) *)
    zstep. zstep. zstep. zstep.
    eapply (A_serU32A.ser_u32A Q RNG S QS _ sp lo s m1); try eassumption; try reflexivity; try lia.
    intros m2 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU2 WM2 MI2 ST2 SC2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* the facts at m2 (dsl_ser_u32's window: its 16 bytes below sp and S) *)
    kbytes SZS m2 MU2. kcell LPC m2 MU2. kcell SBC m2 MU2. kcell WIN m2 MU2.
    kslice LSL m2 MU2 WM2. kslice WSL m2 MU2 WM2.
    assert (ZFP2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m2 L pv ist)
      by (eapply kit_strm_fp_munch; [exact ZFP1| exact MU2| exact WM2|
                                     intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (SZ02 : stk_shz0 psegs m2 sp 4160)
      by (eapply kit_stkz_munch; [exact SZ01| exact MU2| lia| lia| lia|
                                  intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (RT2 : RtCellsA.rt_cellsA m2)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT1| exact MU2| exact WM2|
                                             intros ?x ?Hx; apply kit_rt_img in Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (SR2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m2 L HA pv z ist)
      by (eapply kit_srep_munch; [exact SR1| exact MU2| exact WM2|
            intros a0 Ha0 PA0;
            pose proof (kit_fp_out RNG m L pv ist S lo sp L0 ZFP0 ZAP ltac:(lia) IVA LOH SH L32 (proj1 L0R) (proj2 L0R) a0 PA0) as OA;
            cbn [outside]; repeat split; try exact I; lia]).
    assert (MUa2 : munch [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
                          (shadow_of L0 + 10, shadow_of L0 + 11)] m m2)
      by (eapply munch_trans; [exact MUa| eapply munch_weaken; [| exact MU2]];
          intros ?x ?Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); split; [lia| split; [exact H2| exact I]]).
    assert (WMa2 : wmono psegs m m2) by (eapply wmono_trans; [exact WMa| exact WM2]).
    clear ZFP1 SZ01 RT1 SR1 MUa WMa MU2 WM2 MI1 ST1 SHB1.
    assert (SHB2 : shbase_ok psegs m2) by (destruct RT2 as (SB & _); exact SB).
    (* sra a1,s6,32 ; mv a0,s3 ; jal dsl_ser_u32 (S, the mark's high word) *)
    zstep. zstep. zstep.
    eapply (A_serU32A.ser_u32A Q RNG S QS _ sp lo _ m2); try eassumption; try reflexivity; try lia.
    intros m3 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 MU3 WM3 MI3 ST3 SC3.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite <- app_assoc, (i64w_words _ RMK) in SC3.
    (* the facts at m3 *)
    kbytes SZS m3 MU3. kcell LPC m3 MU3. kcell SBC m3 MU3. kcell WIN m3 MU3.
    kslice LSL m3 MU3 WM3. kslice WSL m3 MU3 WM3.
    assert (ZFP3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m3 L pv ist)
      by (eapply kit_strm_fp_munch; [exact ZFP2| exact MU3| exact WM3|
                                     intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (SZ03 : stk_shz0 psegs m3 sp 4160)
      by (eapply kit_stkz_munch; [exact SZ02| exact MU3| lia| lia| lia|
                                  intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (RT3 : RtCellsA.rt_cellsA m3)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT2| exact MU3| exact WM3|
                                             intros ?x ?Hx; apply kit_rt_img in Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (SR3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m3 L HA pv z ist)
      by (eapply kit_srep_munch; [exact SR2| exact MU3| exact WM3|
            intros a0 Ha0 PA0;
            pose proof (kit_fp_out RNG m L pv ist S lo sp L0 ZFP0 ZAP ltac:(lia) IVA LOH SH L32 (proj1 L0R) (proj2 L0R) a0 PA0) as OA;
            cbn [outside]; repeat split; try exact I; lia]).
    assert (MUa3 : munch [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
                          (shadow_of L0 + 10, shadow_of L0 + 11)] m m3)
      by (eapply munch_trans; [exact MUa2| eapply munch_weaken; [| exact MU3]];
          intros ?x ?Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); split; [lia| split; [exact H2| exact I]]).
    assert (WMa3 : wmono psegs m m3) by (eapply wmono_trans; [exact WMa2| exact WM3]).
    clear ZFP2 SZ02 RT2 SR2 MUa2 WMa2 MU3 WM3 MI2 ST2 SHB2 SC2.
    (* auipc a0 ; add s6,a0,ser_win ; mv a0,s4 ; mv a1,s6 ; mv a2,s8 ; jal inflateGetDictionary *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof L0D as L0Du. unfold SHB, HIGHMEM_LO in L0Du.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut psegs RNG).
    { eapply (IGDW RNG m3 L HA F fc1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   lo pv AddrA.d_ser_win (L0 + 80) 32768 z ist wj (wz 0)).
      - exact SR3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_preA.
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A with 4160.
        rewrite USP. split; [exact MI3|]. split; [exact RT3|]. split; [exact ST3|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact SZ03| split; [vm_compute; reflexivity| exact FC1]].
      - exact ZAP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_fpA.
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A with 4160.
        rewrite USP. split; [exact RIMG|]. split; [exact RSIMG|]. split; [exact RSTK| exact ZFP3].
      - exact CAR.
      - exact WIN.
      - lia.
      - lia.
      - exact LPC.
      - right. lia.
      - left. lia.
      - left. lia.
      - rewrite USP. lia.
      - intros a0 Ha0. pose proof IVA as IV'. rewrite Forall_forall in IV'.
        split; intros PA0;
          [destruct (kit_fp_ivl L pv ist a0 (or_introl PA0)) as (iv & IN & R)
          |destruct (kit_fp_ivl L pv ist a0 (or_intror PA0)) as (iv & IN & R)];
          specialize (IV' iv IN); clear - Ha0 IV' R; lia.
      - right. lia.
      - exact WSL.
      - exact LSL. }
    intros ms4 HP. rewrite GD in HP. cbv beta iota in HP.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_retA in HP.
    destruct HP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc4 & m4
                    & EQ4 & FC4 & RCR & MU4 & WM4 & MI4 & RT4 & ST4 & SZ04 & SR4 & LPC4 & DL & DB & wj' & WC4).
    subst ms4. rewrite USP in MU4, ST4, SZ04. cbn [app] in MU4.
    (* GetDictionary's post counts with ZIface.zlength, the window with Prelim.zlength: the same length *)
    assert (DLn : Z.of_nat (length d) <= 32768) by exact DL.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A with 4160 in SZ04.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    (* the facts at m4 (GetDictionary's window: ser_win, the length cell, the stack below sp) *)
    unfold A_serU32A.scellsA in SC3.
    kbytes SZS m4 MU4. kcell SC3 m4 MU4. kcell SBC m4 MU4.
    kslice LSL m4 MU4 WM4. kslice WSL m4 MU4 WM4.
    change (A_serU32A.scellsA m4 S (s ++ DslState.ser_i64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m ist))) in SC3.
    assert (MUa4 : munch [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
                          (shadow_of L0 + 10, shadow_of L0 + 11)] m m4)
      by (eapply munch_trans; [exact MUa3| eapply munch_weaken; [| exact MU4]];
          intros ?x ?Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & H4 & _);
          split; [exact H3| split; [lia| split; [exact H1| exact I]]]).
    assert (WMa4 : wmono psegs m m4) by (eapply wmono_trans; [exact WMa3| exact WM4]).
    clear ZFP3 SZ03 RT3 SR3 MUa3 WMa3 MU4 WM4 MI3 ST3 LPC WIN.
    (* the window's facts (A_serWinA.win_preA) *)
    assert (DBY : bytes_at psegs m4 AddrA.d_ser_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Stdio.to_bytes d)).
    { pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m4 AddrA.d_ser_win
                                 [CB (length d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Stdio.to_bytes d)] _) WC4)) as WB1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ WB1) as WBy.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cbytes] in WBy.
      rewrite app_nil_r in WBy. exact WBy. }
    assert (SHB4 : shbase_ok psegs m4) by (destruct RT4 as (SB & _); exact SB).
    eapply (A_serWinA.ser_winIA Q RNG S QS sp lo AddrA.d_ser_win (L0 + 80) rcv d (wz 0)
              (s ++ DslState.ser_i64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m ist)) m4).
    { unfold A_serWinA.win_preA.
      split; [exact S8|]. split; [exact SH|]. split; [exact S47|]. split; [exact EQS|]. split; [exact QS3|].
      split; [exact SP16|]. split; [exact LOH|]. split; [lia|]. split; [exact SP47|]. split; [exact SAP|].
      split; [exact MI4|]. split; [exact ST4|]. split; [exact SHB4|]. split; [exact SZS|]. split; [exact SC3|].
      split; [lia|]. split; [exact DL|]. split; [exact DB|]. split; [exact LPC4|]. split; [exact DBY|].
      split; [lia|]. split; [unfold zlength; lia|].
      split; [intros DP; destruct (WSL AddrA.d_ser_win (zlength d) ltac:(lia) ltac:(unfold zlength; lia) DP) as (SZd & _);
              exact SZd|].
      split; [exact RS|]. split; [exact RQS|]. split; [exact RSP|]. split; [exact RIMG|].
      split; [destruct (LSL (L0 + 80) 4 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RL & _); exact RL|].
      intros DP. unfold zlength in DP. eapply rng_sub; [exact RSIMG| |]; unfold nshz, shadow_of, SHB, zlength;
        rewrite ?Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia);
        rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia. }
    intros m5 w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w20 w22 w28 MU5 WM5 MI5 ST5 SC5.
    (* the facts at m5 (the window's dsl_ser_u32: its 16 bytes below sp and S) *)
    kcell SBC m5 MU5.
    assert (SZ05 : stk_shz0 psegs m5 sp 4160)
      by (eapply kit_stkz_munch; [exact SZ04| exact MU5| lia| lia| lia|
                                  intros ?x ?Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (RT5 : RtCellsA.rt_cellsA m5)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT4| exact MU5| exact WM5|
                                             intros ?x ?Hx; apply kit_rt_img in Hx; cbn [outside]; repeat split; try exact I; lia]).
    assert (SR5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m5 L HA pv z ist)
      by (eapply kit_srep_munch; [exact SR4| exact MU5| exact WM5|
            intros a0 Ha0 PA0;
            pose proof (kit_fp_out RNG m L pv ist S lo sp L0 ZFP0 ZAP ltac:(lia) IVA LOH SH L32 (proj1 L0R) (proj2 L0R) a0 PA0) as OA;
            cbn [outside]; repeat split; try exact I; lia]).
    assert (MUa5 : munch [(lo, sp); (S, S + 20); (AddrA.d_ser_win, AddrA.d_ser_win + 32768); (L0 + 80, L0 + 84);
                          (shadow_of L0 + 10, shadow_of L0 + 11)] m m5)
      by (eapply munch_trans; [exact MUa4| eapply munch_weaken; [| exact MU5]];
          intros ?x ?Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); split; [lia| split; [exact H2| exact I]]).
    assert (WMa5 : wmono psegs m m5) by (eapply wmono_trans; [exact WMa4| exact WM5]).
    clear SZ04 RT4 SR4 MUa4 WMa4 MU5 WM5 MI4 ST4 SC3 SZS LPC4 DBY WC4 SHB4.
    (* the join: li a0,0 ; li a1,-8 ; sb a1,10(s10) (the length cell's shadow byte back to 0xf8) ; j + 0x7cc *)
    unfold A_serWinA.A_WIN_JOIN_I.
    pose proof (munch_refl [(shadow_of L0 + 10, shadow_of L0 + 11)] m5) as MUs.
    pose proof (wmono_refl psegs m5) as WMs.
    zstep. zstep. zstep.
    (* the stored word is -8, which the store rule's literal test does not take: its unsigned spelling *)
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply bv_eq; reflexivity).
    mem_after_store_opt.
    zstep.
    (* S's cells at the last memory (the store hit only the shadow byte) *)
    unfold A_serU32A.scellsA in SC5.
    lazymatch type of MUs with munch _ _ ?m6 => kcell SC5 m6 MUs end.
    eapply K; [exact FC4| exact MUa5| exact WMa5| exact MI5| | | | | | ].
    - eapply A_hclearA.rt_cellsA_munch; [exact RT5| exact MUs| exact WMs|
        intros ?x ?Hx; apply kit_rt_img in Hx; cbn [outside]; repeat split; try exact I; lia].
    - (* the store rule carried stk *) exact ST5.
    - unfold stk_shz0, shz0, u8ro in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch psegs); [exact SZ05| exact MUs|].
      intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [| exact I].
      clear - Hi LPS LOS L32 SP16 L0R LOH SP47.
      unfold nshz, shadow_of in *. apply Nat2Z.inj_lt in Hi.
      rewrite Z2Nat.id in Hi by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2^3) with 8 in *. unfold HIGHMEM_LO in LOH.
      Z.div_mod_to_equations. lia.
    - eapply kit_srep_munch; [exact SR5| exact MUs| exact WMs|
        intros a0 Ha0 PA0;
        pose proof (kit_fp_out RNG m L pv ist S lo sp L0 ZFP0 ZAP ltac:(lia) IVA LOH SH L32 (proj1 L0R) (proj2 L0R) a0 PA0) as OA;
        cbn [outside]; repeat split; try exact I; lia].
    - rewrite ?GD, app_assoc. exact SC5.
    - replace (Z_to_bv 8 248) with (Z_to_bv 8 18446744073709551608) by (apply bv_eq; reflexivity). exact SBC.
  Qed.
End SerKInfA.
