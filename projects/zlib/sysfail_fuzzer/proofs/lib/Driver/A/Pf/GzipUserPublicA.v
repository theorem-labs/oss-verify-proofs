(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipInputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserStatement GzInflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipInflateLiftA GzipInflateReturnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Import -(notations) ZIface InflateState GzHeader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
#[local] Abbreviation psa_so := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation to_ablockS := GzCallA.to_ablockS.
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation inf_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks.

Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc.GzipUserStatement.
Module Lift := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateLiftA.
Module Returns := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipInflateReturnA.
Import GzInflCallSA.
Local Abbreviation AI := AInstanceFSA.AI_SA.
Local Abbreviation gz_infrep := GzRepsCA.gz_infrepCA.
Local Abbreviation sm_freeS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free.
Local Abbreviation ck_tabs_shz0S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0.

Section Decode.
Context {rc : runConstT}.
Variable RESV : list (Z * Z).

 
Theorem call_from_decoder : Native.inflate_zcA AI RESV -> forall (L : alayout) (RNG : footprint) (d : DSA) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (junk : list byte),

      gzi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo Native.INFZ_STACK_A ->
      bv_unsigned sp < 2^47 ->

      rw_cells psegsAS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_tmallocStmt.tm_errno [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))] ->

      4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
      bv_unsigned sp + 16 < al_top L ->
      In [AMALLOC_PC] (al_U L) ->
      (exists CT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain m (al_top L) AMALLOC_PC
                    (bv_unsigned sp) (bv_unsigned s0)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([AMALLOC_PC; GZI_UPW_MRA_SA; bv_unsigned ra] ++ CT) (al_U L)) ->
      bv_unsigned s0 <> bv_unsigned sp + 8 ->

      uar_on psegsAS m -> shbase_ok psegsAS m ->
      sm_freeS L (map to_ablockS (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (al_fake L) (al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) ->

      gz_infrep m (bmapA (DState.d_blocks d) LBL) pv z ist ->
      pv mod 8 = 0 -> gzi_in_blocksA (LB ++ LBL) pv 112 ->
      gzi_apartA (bmapA (DState.d_blocks d) LBL) pv ist lo sp ->
      gzi_strm_fpA RNG m (bmapA (DState.d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist -> is_head ist = 0 ->

      InflateInvCall.UI ist ->
      gzi_cursorsA m pv inp (zlength inb) outp out_cap ->

      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> 0 < zlength inb -> zlength inb + 4 < 2^31 ->
      AddrAS.img_hi <= inp - 4 ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ (pv <= a < pv + 112) /\ ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (inf_blksS ist) a) ->
      (0 < zlength inb -> amem_rng inp (zlength inb) /\ gzi_in_blocksA (LB ++ LBL) inp (zlength inb) /\ gzi_slice_okA RNG m inp (zlength inb)) ->

      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp ->
      GzipOutputLayoutA.location outp out_cap ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap -> amem_rng outp out_cap ->
      (0 < out_cap ->
         amem_rng outp out_cap
         /\ (gzi_in_blocksA (LB ++ LBL) outp out_cap \/ GzipDecompStaticOutputA.inside outp out_cap)
         /\ gzi_slice_okA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ (pv <= a < pv + 112) /\ ~ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (inf_blksS ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_tmallocStmt.tm_XA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blksS ist) /\ bmapA (DState.d_blocks d) LBL b = Some blk
                            /\ LibBlkMapA.ab3_addr blk < outp < LibBlkMapA.ab3_addr blk + LibBlkMapA.ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->

      shz0 psegsAS m AddrAS.d_inflate__fixedtables__lenfix 2048 ->
      shz0 psegsAS m AddrAS.d_inflate__fixedtables__distfix 128 ->
      shz psegsAS m AddrAS.d_inflate__order 38 -> ck_tabs_shz0S m ->
      shz psegsAS m AddrAS.d_inflate_table__lbase 62 -> shz psegsAS m AddrAS.d_inflate_table__lext 62 ->
      shz0 psegsAS m AddrAS.d_inflate_table__dbase 64 -> shz0 psegsAS m AddrAS.d_inflate_table__dext 64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (ZHooksS.zliftZC (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_zc ZHooksD.G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush gz_header_zero) d) s
        (gzi_postA AI gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv inp outp out_cap
           inb ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz AddrAS.f_inflate) fc None m (seg_rom psegsAS)).
Proof.
  intros decoder L R d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 FR fc lo pv flush inp outp cap bytes z ist junk pre sp47 err ra_code not_malloc below single chain different
    uar shbase free fakerange fakeblock rep aligned streamblock apart strmfp carrier head invariant cursors
    input valid positive size imghi apart_stack input_apart placement_in output capacity outpos outimg
    outstack range memrange placement output_apart empty flush_range lenfix distfix order checks lbase lext dbase dext.
  destruct rep as [HA representation].
  assert (call : InflateInvCall.zcall_ok (mkZCall bytes cap z)).
  { destruct representation as (s' & sq & S & W & h & stream & _).
    destruct stream as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & tin & tout & adler & dtype & _).
    unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
    split; [exact valid|]. split; [lia|]. split; [lia|]. exact (conj tin (conj tout (conj adler dtype))). }
  destruct pre as (heap & reserved & ci & related & cells & sched & tick & room & cfg & ids & unique & mi & rt & stack &
    base & high & depth & top & align & shadow & thread & even & frm & stackfp & shstackfp & imagefp & shimagefp).
  destruct (placement_in positive) as (inrange & inblock & inslice).
  assert (low : 4 <= inp) by (clear - imghi; assert (0 <= AddrAS.img_hi) by (vm_compute; congruence); lia).
  pose proof (GzipInputLayoutA.prepare L R _ (LB ++ LBL) FK m inp (zlength bytes)
    heap inblock positive low inrange) as (virtual & live).
  assert (hookpre : A_irwStmt.zi_hook_preA AI RESV L R d s LB LBL FK m ra sp tp fc lo Native.INFZ_STACK_A).
  { split; [exact heap|]. split; [exact reserved|]. split; [exact StreamInitStaticA.hook_clients|].
    split; [exact related|]. split; [exact cells|]. split; [exact sched|]. split; [exact tick|]. split; [exact room|].
    split; [exact cfg|]. split; [exact (conj ids unique)|]. split; [exact mi|]. split; [exact rt|]. split; [exact stack|].
    split; [exact base|]. split; [exact high|]. split; [exact depth|]. split; [exact top|]. split; [exact align|].
    split; [exact shadow|]. split; [exact thread|]. split; [exact even|]. split; [exact frm|]. split; [exact stackfp|].
    exact (conj shstackfp (conj imagefp shimagefp)). }
  assert (raw := decoder L R d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp cap bytes z ist junk
    hookpre sp47 _ err ra_code not_malloc below single chain different uar shbase free fakerange fakeblock representation aligned (or_introl streamblock)
    apart strmfp carrier head cursors input valid size imghi virtual live apart_stack inslice input_apart
    output capacity outpos outimg outstack range memrange
    (fun pos => conj (proj1 (placement pos)) (conj (match proj1 (proj2 (placement pos)) with or_introl block => or_introl block | or_intror fixed => or_intror (or_intror (conj GzipUserPlacement.concrete fixed)) end) (proj2 (proj2 (placement pos)))))
    output_apart empty flush_range lenfix distfix order checks lbase lext dbase dext).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply Lift.run; [exact call|cbn [zc_input]; lia|exact carrier|exact invariant|exact raw].
  - intros [v d'] st R' ms' (returned & E & native & new_ui & consumed). cbn [fst snd] in E, native, new_ui, consumed. subst d'.
    eapply Returns.post; [|exact native|exact new_ui|exact consumed].
    change (lo + 17152 <= bv_unsigned sp) in depth. change (17594333495296 <= lo) in high.
    change (17152 <= bv_unsigned sp < 2^47). clear - depth high sp47. lia.
Qed.
End Decode.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserDecoder.
Definition call {rc : runConstT} reservations :=
  @call_from_decoder rc reservations (GzipUserDecoder.complete reservations).
