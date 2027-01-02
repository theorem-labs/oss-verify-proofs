(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfInitOutcomeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfDirectInitA InfPlainInitA InfLeafA InfInitOutcomeA InitCallerFrames14A PendingStreamA ASpPresSAU AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2StmtS A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
Module P:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Section Init.
Context {rc:runConstT}.
Variables (resv:list (Z*Z))(F:actxA)(FB:Z)(R:footprint)(before d:DS)(s:PStateA)(m:mem)(c:vmc)
 (p:aptrA)(A:Z)(LA LBL:list(aptrA*Z*Z))(er:word)(HA:Z->option Z)(lo mid:list BvBase.byte)(sv:list word).
Variables (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation head:=((p,A,128)::LA).
#[local] Abbreviation fixed:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
Definition model wb:=ZHooksD.zliftD (T:=zt)(H:=zobj)(amallocD resv) afreeD ZHooksD.req_fa ZHooksD.G0
 (fun hk=>Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d.
Definition post wb r (s':PStateA)(R':footprint)(ms':machine_state):=
 let '((os,zr),raw):=r in
 P.fpk (ac_L F) R R' /\ exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' m',
 ms'=MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0' t1' t2' s0 s1 (wz(zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') fr' (MState.ret_pc ra) fc' None m' (seg_rom psegsAUS) /\
 frm0 fc' /\ -2^31<=zr_rc zr<2^31 /\ fpA F R' /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\
 presFA AI G (winArmSAU F FB) m m' /\ dinv raw /\ ArmKitPA.mfSA 1 d raw /\
 match os with
 | Some st=>zr_rc zr=Z_OK /\ exists nb NL,
   MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending (ZO_inf (zr_strm zr) st) q (wb+DslZlib.WB_BIAS) nb) HP AI G R' raw s' m' c head (NL++LBL) er
 | None=>zr_rc zr<>Z_OK /\ zs_msg (zr_strm zr)=MSG_NULL /\ rw_cells psegsAUS m' q I.fresh_zstreamA /\
   MemInvAo fixed HP AI G R' raw s' m' c head LBL er
 end.
Definition machine (plain:bool) (w:Z):=MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz q)
 (if plain then wz I.A_ZLIB_VERSION_A else wz w) (if plain then wz 112 else wz I.A_ZLIB_VERSION_A) (if plain then a3 else wz 112)
 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz(if plain then AddrAUS.f_inflateInit_ else AddrAUS.f_inflateInit2_))
 fc None m (seg_rom psegsAUS).
Lemma collect wb r s' R' ms' :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 MemInvAo fixed HP AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
 d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 dinv d -> d_alloc_n d+1<2^31 -> dframeA F FB lo mid sv m -> dfkA FB m ->
 I.i2w_postA AI ra (wz sp) (wz(ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_L F) R d s (ac_lb G++head)
  LBL (ac_fk G) HA (ac_lo F) q m r s' R' ms' ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.tleafA (model wb s) (Exc.Ok(r,s')) -> post wb r s' R' ms'.
Proof.
 intros ctx top fake len fp opened origin arena handles target blocks valid ticks frame fk native leaf.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof ctx as (_ & _ & depth & _). pose proof top as top';unfold ARM_STACK_A,SAU_DS_FRAME in depth,top'.
 destruct r as [[os zr] raw]. 
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfInitOutcomeAU.close G p A HA R s m before d c LA LBL er sp wb ra (wz(ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 os zr raw s' R' ms'
  ltac:(intros st ->;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.initialized;exact leaf) site opened origin arena handles target blocks ltac:(change (ac_lo F<=sp<=ac_sp F);lia) valid ticks native) as res.
 destruct native as (_ & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & nb & nl & -> & f0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vr & branch).
 destruct res as (grow & di' & mf & above & pr & ends);cbn [ms_mem MS] in *.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m m' c head LBL er lo mid sv fixed ctx top fake len opened above
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken AI G _ _ m m' pr ltac:(tauto)) frame fk) as (df' & fk' & kept).
 assert (closed:MemInvAc fixed HP AI G R d s m c) by (apply MemInvAc_iff;now exists head,LBL,er).
 assert (fp':fpA F R') by (change (fpA G R');eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grow|exact fp]).
 split;[exact grow|]. do 17 eexists;split;[reflexivity|].
 repeat first [split;[exact f0|]|split;[exact vr|]|split;[exact fp'|]|split;[exact df'|]|split;[exact fk'|]|split;[exact kept|]|split;[exact di'|]|split;[exact mf|]].
 destruct os as [st|];[exact ends|]. destruct ends as (bad & inv'). destruct branch as (_ & _ & _ & cells & msg).
 exact (conj bad (conj msg (conj cells inv'))).
Qed.
Lemma run (plain:bool) w :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAo fixed HP AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
 d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 dinv d -> d_alloc_n d+1<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc -> rw_cells psegsAUS m q I.fresh_zstreamA ->
 dframeA F FB lo mid sv m -> dfkA FB m -> -2^31<=w<2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok w ->
 implMDA R (model (if plain then 15 else w)) s (post (if plain then 15 else w)) (machine plain w).
Proof.
 intros ctx top fake len fp reserve opened origin arena handles target blocks di ticks even f0 fresh df fk wbr legal.
 eapply K.implMDA_mono;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.implMDA_leaves|].
 2:{ intros r s' R' ms' [native leaf];eapply collect;[exact ctx|exact top|exact fake|exact len|exact fp|exact opened|exact origin|exact arena|exact handles|exact target|exact blocks|exact di|exact ticks|exact df|exact fk|exact native|exact leaf]. }
 destruct plain;unfold machine;cbv iota beta.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfPlainInitA.run resv F FB R d s m c LA LBL p A HA er);[exact ctx|exact top|exact fp|exact reserve|exact (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) opened))|exact di|exact ticks|exact even|exact f0|exact fresh].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfDirectInitA.run resv F FB R d s m c LA LBL p A HA er);[exact ctx|exact top|exact fp|exact reserve|exact (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) opened))|exact di|exact ticks|exact even|exact f0|exact fresh|exact wbr|exact legal].
Qed.
End Init.
