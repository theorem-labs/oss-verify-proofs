(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcOperation
  GzRdOpsM GzReadM GzRdSFuel GzErrorS GzReadFuel StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCutsA GzUngetcWalkA GzUngetcCellsA
  GzRdOpsNrLeafPfA GzUngetcWalkMainA GzUngetcWalkRoomA GzUngetcWalkEmptyA GzUngetcWalkInsA
  GzUngetcWalkRetcA GzUngetcWalkSeekA GzipUngetcReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzRepsCA GzRdOpsKSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcHandleA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Push.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (spz lo p c : Z) (g : gzst) (m : mem).
  Variables (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte).
  Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp : word) (low : list byte).
  Variables (F : bvmap 5 word) (fc : bv 32).
  #[local] Abbreviation frame := (gzua_frame0 low ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  #[local] Abbreviation handle h := (gz_cells h pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).

  Definition destination := oa + (if gz_have g =? 0 then 2*gz_size g else gz_next g) - 1.

  Definition returned (result : Z * gzst) (ms : machine_state) : Prop :=
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms = MS (mkR ra (wz spz) gp tp t0 t1 t2 s0 s1 (wz (fst result)) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (ret_pc ra) fc None m' (seg_rom psegsAS)
      /\ munch [(p,p+4); (p+8,p+24); (destination,destination+1); (p+92,p+96)] m m'
      /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo spz
      /\ rw_cells psegsAS m' p (handle (snd result))
      /\ rw_cells psegsAS m' destination [C1 (Z_to_bv 8 c)].

  Hypotheses (stack_bound : 0 <= spz < 2^64) (nonnull : 0 < p)
    (valid : mem_inv psegsAS m) (stack : stk psegsAS m lo (spz + -192))
    (saved : rw_cells psegsAS m (spz + -192) frame)
    (geometry : nrl_geoA 192 spz lo) (stack_footprint : nrl_fpA RNG 192 spz)
    (handle_stack : p+248 <= spz-192 \/ spz <= p)
    (block : gz_blkA m p) (handle_footprint : gz_fpA RNG p)
    (cells : rw_cells psegsAS m p (handle g))
    (dest_client : amem_rng destination 1) (dest_handle : destination+1 <= p \/ p+248 <= destination)
    (dest_stack : destination+1 <= spz-192 \/ spz <= destination).
  Variables (old : byte) (k : Z).
  Hypotheses (dest_cell : rw_cells psegsAS m destination [C1 old]) (dest_footprint : rng RNG destination 1)
    (dest_shadow : u8ro psegsAS m (shadow_of destination) [Z_to_bv 8 k])
    (dest_ok : addr_ok destination k) (shadow_footprint : rng RNG (shadow_of destination) 1).

  Local Lemma finish m1 intermediate out xra t0 t1 t2 u0 u1 a1 a2 a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    handle out = handle (gz_set_past 0 intermediate) ->
    munch [(p,p+4); (p+8,p+24); (destination,destination+1)] m m1 ->
    wmono psegsAS m m1 -> mem_inv psegsAS m1 -> stk psegsAS m1 lo (spz + -192) ->
    rw_cells psegsAS m1 (spz + -192) [CB 192 (cells_bytes frame)] ->
    rw_cells psegsAS m1 p (handle intermediate) -> rw_cells psegsAS m1 destination [C1 (Z_to_bv 8 c)] ->
    evtF psegsAS RNG (returned (c,out))
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 u1 (wz (p+92)) a1 a2 a3 a4 a5 a6 a7
                u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
              F (wz GZUA_RETC) fc None m1 (seg_rom psegsAS)).
  Proof.
    intros fields writes1 writable1 valid1 stack1 saved1 fields1 byte1.
    assert (block1 : gz_blkA m1 p).
    { eapply gz_blkA_munch; [lia| |exact block|exact writes1].
      pose proof (proj2 (proj2 block)) as client.
      unfold amem_rng in client, dest_client. intros a shadow.
      cbn [outside fst snd]. destruct client, dest_client; repeat split; lia. }
    eapply gzua_retc; [exact stack_bound|exact nonnull|exact valid1|exact stack1|exact saved1|exact geometry|
      exact stack_footprint|exact handle_stack|exact block1|exact handle_footprint|exact fields1|].
    intros m2 writes2 writable2 valid2 stack2 saved2 fields2.
    eapply epilogue; [exact stack_bound|exact valid2|exact stack2|exact geometry|exact stack_footprint| |].
    - eapply gzua_cells_rebytes; [exact saved2|exact (proj1 (proj1 saved))|].
      cbn [cells_bytes cbytes]. now rewrite app_nil_r.
    - intros released. apply evtF_done. unfold returned. do 15 eexists. split; [reflexivity|].
      split.
      + intros x hx. cbn [outside fst snd] in hx. destruct hx as (h1 & h2 & h3 & h4 & _).
        rewrite (writes2 x (conj h4 I)). exact (writes1 x (conj h1 (conj h2 (conj h3 I)))).
      + split; [eapply wmono_trans; eassumption|]. split; [exact valid2|]. split; [exact released|]. split.
        * cbn [snd]. now rewrite fields.
        * eapply DrvAgree.rw_cells_magree; [apply DrvAgree.magree_of_munch; [exact writes2|exact writable2]|exact byte1|].
          cbn [cells_size csize outside fst snd]. intros; split; [lia|exact I].
  Qed.

  Hypotheses (ready : GzipBufferedUngetc.initialized g) (ranges : gz_ranges g)
    (size_bound : gz_size g < 2^30) (character : 0 <= c < 2^31).
  Local Ltac word_write space branch eqdest state_eq :=
    eapply branch with (g:=g) (spz:=spz) (lo:=lo); [exact (proj1 space)|lia|exact character|exact stack_bound|exact nonnull|exact valid|
      exact stack|exact (gzua_cells_flat _ _ _ _ saved)|exact geometry|exact stack_footprint|exact handle_stack|
      exact block|exact handle_footprint|exact cells|rewrite <- eqdest; exact dest_client|
      rewrite <- eqdest; exact dest_handle|rewrite <- eqdest; exact dest_stack|rewrite <- eqdest; exact dest_cell|
      rewrite <- eqdest; exact dest_footprint|rewrite <- eqdest; exact dest_shadow|
      rewrite <- eqdest; exact dest_ok|rewrite <- eqdest; exact shadow_footprint|];
    intros m1 r1 r2 writes writable v st fr state byte; rewrite <- eqdest in writes, byte;
    eapply finish; [apply state_eq; exact ranges|exact writes|exact writable|exact v|exact st|exact fr|exact state|exact byte].

  Lemma empty_with_space (space:GzipUngetcTail.space g) xra t0 t1 t2 u0 a0 a1 a3 a4 a5 a6 a7 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    gz_have g = 0 ->
    evtF psegsAS RNG (returned (GzipBufferedUngetc.result c g))
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 (wz (Z.shiftr p 3 + SHB)) a3
              a4 a5 a6 a7 (wz SHB) u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GZUA_EMPTY) fc None m (seg_rom psegsAS)).
  Proof.
    intros none. pose proof space as (_ & sz & _).
    assert (dst : destination = oa + 2*gz_size g - 1) by (unfold destination; now rewrite none).
    unfold GzipBufferedUngetc.result, GzipBufferedUngetc.pushed.
    rewrite (proj2 (Z.ltb_ge c 0) (proj1 character)), none, Z.eqb_refl.
    word_write space gzua_empty dst GzUngetcRepP.ungetc_cells_push_empty.
  Qed.
  Definition empty := empty_with_space (GzipUngetcTail.space_at_entry g ready).


  Lemma insert_with_space (space:GzipUngetcTail.space g) xra t0 t1 t2 u0 a1 a4 a5 a6 a7 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    0 < gz_have g -> gz_next g <> 0 ->
    evtF psegsAS RNG (returned (GzipBufferedUngetc.result c g))
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 (wz p) (wz (p+8)) a1 (wz (Z.shiftr p 3 + SHB))
              (wz (Z.shiftr p 3 + SHB+1)) a4 a5 a6 a7 (wz SHB) u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GZUA_INS) fc None m (seg_rom psegsAS)).
  Proof.
    intros count offset. pose proof space as (_ & _ & room).
    assert (nonempty : (gz_have g =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (dst : destination = oa + gz_next g - 1) by (unfold destination; now rewrite nonempty).
    unfold GzipBufferedUngetc.result, GzipBufferedUngetc.pushed.
    rewrite (proj2 (Z.ltb_ge c 0) (proj1 character)), nonempty, (proj2 (Z.eqb_neq _ _) offset).
    word_write space gzua_ins dst GzUngetcRepP.ungetc_cells_push.
  Qed.
  Definition insert := insert_with_space (GzipUngetcTail.space_at_entry g ready).


  Lemma buffered_with_space (space:GzipUngetcTail.space g) xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    (0 < gz_have g -> 0 < gz_next g <= 2*gz_size g) ->
    0 < oa -> oa + 2*gz_size g <= 2^47 ->
    rw_cells psegsAS m p [C4 (wz (gz_have g))] ->
    rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] ->
    rw_cells psegsAS m (spz + -112) [C8 (wz (p+120))] ->
    evtF psegsAS RNG (returned (GzipBufferedUngetc.result c g))
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
                (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros next out_low out_high count size spill. pose proof space as (mode & allocated & room).
    eapply gzua_main with (hv:=gz_have g) (sz:=gz_size g) (lo:=lo);
      [exact stack_bound|exact nonnull|lia|lia|exact valid|exact geometry|exact stack_footprint|exact block|
       exact handle_footprint|exact count|exact size|exact spill| | |].
    - intros none v0. apply empty_with_space; assumption.
    - intros present available v0 v1. assert (positive : 0 < gz_have g) by lia. specialize (next positive).
      eapply gzua_room with (g:=g) (oa:=oa);
        [exact mode|lia|lia|lia|exact nonnull|exact out_low|exact out_high|exact valid|exact (proj1 stack_footprint)|
         exact block|exact handle_footprint|exact cells| |].
      + intros offset b1 b4 b7 bt. apply insert_with_space;try exact space; assumption.
      + intros zero. lia.
    - intros present full. lia.
  Qed.
  Definition buffered := buffered_with_space (GzipUngetcTail.space_at_entry g ready).


  Theorem implements resv sf f d st xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    (0 < gz_have g -> 0 < gz_next g <= 2*gz_size g) ->
    0 < oa -> oa + 2*gz_size g <= 2^47 ->
    rw_cells psegsAS m p [C4 (wz (gz_have g))] ->
    rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] ->
    rw_cells psegsAS m (spz + -112) [C8 (wz (p+120))] ->
    ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f c g) d) st
      (fun r st' footprint ms => snd r = d /\ st' = st /\ footprint = RNG /\ returned (fst r) ms)
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
                (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros next out_low out_high count size spill.
    unfold ImplA.implMDA. rewrite GzipUngetcOperation.lifted by exact ready.
    apply ITreeAU2.implF_ret_ok. eapply evtF_mono; [apply buffered; assumption|].
    intros ms post. exact (conj eq_refl (conj eq_refl (conj eq_refl post))).
  Qed.

  Lemma represented_with_space (space:GzipUngetcTail.space g) L bid data ms :
    (0 < gz_have g -> 0 < gz_next g) ->
    GzStateA.gzrestA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g pa ma ia oa ->
    gz_apartA L g p -> GzRdOpsKSA.rdo_hpreKA g -> blk_isA L (gz_self g) p 248 ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (oa+2*gz_size g <= p \/ p+248 <= oa) ->
    gz_wr_apartA L (gz_ownedA (gz_set_out None g)) destination 1 ->
    (forall b chunk, In b (gz_ownedA g) -> L b = Some chunk ->
       0 <= ab3_addr chunk < 2^47 /\ 0 <= ab3_size chunk /\ ab3_addr chunk + ab3_size chunk <= 2^47) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    returned (GzipBufferedUngetc.result c g) ms ->
    let res:=GzipBufferedUngetc.result c g in
    GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p res m L (ms_mem ms) L /\
    (gz_size (snd res)=0 -> gz_how (snd res)=LOOK /\ gz_again (snd res)=0).
  Proof.
    intros next rest apart pre self data_at width out_apart other bounds pd1 pd2 zr1len zr2len run.
    unfold GzipBufferedUngetc.result in *. rewrite (proj2 (Z.ltb_ge c 0) (proj1 character)) in *.
    destruct run as (tt0 & tt1 & tt2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & tt3 & tt4 & tt5 & tt6 & m' &
                     -> & updates & writable & _ & _ & newcells & byte). cbn [ms_mem MS snd].
    assert (dst : oa + ((if gz_have g =? 0 then 2*gz_size g else gz_next g)-1) = destination)
      by (unfold destination; lia).
    eapply GzipUngetcHandleA.public_handle_with_space with (pa:=pa) (ma:=ma) (ia:=ia) (oa:=oa) (bid:=bid) (data:=data);
      [exact rest|exact apart|exact block|exact writable|rewrite dst; exact updates|
       rewrite dst; exact dest_client|rewrite dst; exact dest_handle|rewrite dst; exact other|
       exact bounds|exact space|exact character|exact next|
       exact data_at|exact width|exact out_apart|exact self|exact ranges|exact pre|
       exact pd1|exact pd2|exact zr1len|exact zr2len|exact newcells|rewrite dst; exact byte].
  Qed.
  Definition represented := represented_with_space (GzipUngetcTail.space_at_entry g ready).


  Theorem public_tail (space:GzipUngetcTail.space g) L bid data xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    (0 < gz_have g -> 0 < gz_next g <= 2*gz_size g) ->
    0 < oa -> oa + 2*gz_size g <= 2^47 ->
    rw_cells psegsAS m p [C4 (wz (gz_have g))] ->
    rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] ->
    rw_cells psegsAS m (spz + -112) [C8 (wz (p+120))] ->
    GzStateA.gzrestA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g pa ma ia oa ->
    gz_apartA L g p -> GzRdOpsKSA.rdo_hpreKA g -> blk_isA L (gz_self g) p 248 ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (oa+2*gz_size g <= p \/ p+248 <= oa) ->
    gz_wr_apartA L (gz_ownedA (gz_set_out None g)) destination 1 ->
    (forall b chunk, In b (gz_ownedA g) -> L b = Some chunk ->
       0 <= ab3_addr chunk < 2^47 /\ 0 <= ab3_size chunk /\ ab3_addr chunk + ab3_size chunk <= 2^47) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    evtF psegsAS RNG (fun ms=>returned (GzipBufferedUngetc.result c g) ms /\
      GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p (GzipBufferedUngetc.result c g) m L (ms_mem ms) L /\
      (gz_size (snd (GzipBufferedUngetc.result c g))=0 -> gz_how (snd (GzipBufferedUngetc.result c g))=LOOK /\ gz_again (snd (GzipBufferedUngetc.result c g))=0))
    (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
                (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros next out_low out_high count size spill rest apart pre self data_at width out_apart
           other bounds pad1_length pad2_length zr1_length zr2_length.
    eapply evtF_mono;[apply buffered_with_space;assumption|].
    intros ms run. split;[exact run|]. eapply represented_with_space;try eassumption. intro positive;exact (proj1 (next positive)).
  Qed.

  Theorem public resv sf f d st L bid data xra t0 t1 t2 u0 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 :
    (0 < gz_have g -> 0 < gz_next g <= 2*gz_size g) ->
    0 < oa -> oa + 2*gz_size g <= 2^47 ->
    rw_cells psegsAS m p [C4 (wz (gz_have g))] ->
    rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] ->
    rw_cells psegsAS m (spz + -112) [C8 (wz (p+120))] ->
    GzStateA.gzrestA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g pa ma ia oa ->
    gz_apartA L g p -> GzRdOpsKSA.rdo_hpreKA g -> blk_isA L (gz_self g) p 248 ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (oa+2*gz_size g <= p \/ p+248 <= oa) ->
    gz_wr_apartA L (gz_ownedA (gz_set_out None g)) destination 1 ->
    (forall b chunk, In b (gz_ownedA g) -> L b = Some chunk ->
       0 <= ab3_addr chunk < 2^47 /\ 0 <= ab3_size chunk /\ ab3_addr chunk + ab3_size chunk <= 2^47) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f c g) d) st
      (fun r st' footprint ms => let '(res,d') := r in
        d' = d /\ st' = st /\ footprint = RNG /\ returned res ms /\
        GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p res m L (ms_mem ms) L /\
        (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0))
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 u0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
                (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 (wz c))
          F (wz GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros next out_low out_high count size spill rest apart pre self data_at width out_apart
           other bounds pad1_length pad2_length zr1_length zr2_length.
    unfold ImplA.implMDA. rewrite GzipUngetcOperation.lifted by exact ready.
    apply ITreeAU2.implF_ret_ok. eapply evtF_mono; [apply buffered; assumption|].
    intros ms run. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact run|].
    eapply represented;try eassumption. intro positive;exact (proj1 (next positive)).
  Qed.

  Theorem terse_dispatch resv d w d1 code d2 slot number st L bid data Q
      xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 :
    ArmKitM1SA.hgetDA DslZlibS.K_GZ d = (w,d1) -> ArmKitM1SA.boundedDA 257 d1 = (code,d2) ->
    GzRdArmsS.gz_of w = Some (slot,number,g) -> c = Z.of_N code-1 -> DState.d_terse d2 = true ->
    (0 < gz_have g -> 0 < gz_next g <= 2*gz_size g) ->
    0 < oa -> oa + 2*gz_size g <= 2^47 ->
    rw_cells psegsAS m p [C4 (wz (gz_have g))] ->
    rw_cells psegsAS m (p+40) [C4 (wz (gz_size g))] ->
    rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))] ->
    rw_cells psegsAS m (spz + -112) [C8 (wz (p+120))] ->
    GzStateA.gzrestA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m L p g pa ma ia oa ->
    gz_apartA L g p -> GzRdOpsKSA.rdo_hpreKA g -> blk_isA L (gz_self g) p 248 ->
    gz_out g = Some (bid,data) -> Z.of_nat (length data) = 2*gz_size g ->
    (oa+2*gz_size g <= p \/ p+248 <= oa) ->
    gz_wr_apartA L (gz_ownedA (gz_set_out None g)) destination 1 ->
    (forall b chunk, In b (gz_ownedA g) -> L b = Some chunk ->
       0 <= ab3_addr chunk < 2^47 /\ 0 <= ab3_size chunk /\ ab3_addr chunk + ab3_size chunk <= 2^47) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    let out := GzipBufferedUngetc.pushed c g in
    let final := A_nsiteS.vnote_dA true (DslPrimD.note_clip DslZlib.Lz (GzipUngetcOperation.line c c out))
                   (GzipUngetcOperation.filed d2 slot number out) in
    (forall ms, returned (c,out) ms ->
       GzRdOpsKSA.rdo_hpostWRKA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA snd p (c,out) m L (ms_mem ms) L ->
       (gz_size out = 0 -> gz_how out = LOOK /\ gz_again out = 0) ->
       evtF psegsAS RNG (Q (DslState.DSL_OK,final) st RNG) ms) ->
    ImplA.implMDA RNG (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 42%N d) st Q
      (MS (mkR xra (wz (spz + -192)) gp tp t0 t1 t2 (wz c) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
                (wz SHB) (wz (Z.shiftr p 3)) u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
          F (wz GZUA_SEEKT) fc None m (seg_rom psegsAS)).
  Proof.
    intros selection operand hit decode terse next out_low out_high count size skip spill rest apart pre self
           data_at width out_apart other bounds pad1_length pad2_length zr1_length zr2_length.
    cbv zeta. intro at_return.
    pose proof (GzipUngetcOperation.terse_return resv AddrAS.d_sc_io d st w d1 code d2 slot number g
      selection operand hit ready terse) as step.
    cbv zeta in step. rewrite <- decode in step. unfold GzipBufferedUngetc.result in step.
    rewrite (proj2 (Z.ltb_ge c 0) (proj1 character)) in step.
    unfold ImplA.implMDA. rewrite step. apply ITreeAU2.implF_ret_ok.
    pose proof ready as (_ & _ & zero & _). rewrite zero in skip.
    eapply gzua_seekt with (sk:=0); [exact nonnull|lia|exact valid|exact (proj1 stack_footprint)|exact block|
       exact handle_footprint|exact skip| |intros; contradiction].
    intros _. eapply gzua_noseek with (c:=c); [lia| |lia]. intros _.
    pose proof (public resv (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL d2 st L bid data xra
      t0 t1 t2 (wz c) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (p+112)) u5 u6 u7 u8
      (wz (Z.shiftr p 3 + SHB + 14)) u10 u11 t3 t4 t5
      next out_low out_high count size spill rest apart pre self data_at width out_apart
      other bounds pad1_length pad2_length zr1_length zr2_length) as returns.
    unfold ImplA.implMDA in returns. rewrite GzipUngetcOperation.lifted in returns by exact ready.
    unfold GzipBufferedUngetc.result in returns. rewrite (proj2 (Z.ltb_ge c 0) (proj1 character)) in returns.
    eapply evtF_cut; [exact returns|]. intros ms (_ & _ & _ & state & repr & stationary).
    exact (at_return ms state repr stationary).
  Qed.
End Push.
