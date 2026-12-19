(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require SetCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateDictionaryCloseAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A16_proof SAU_A16_sites SAU_A16_walk InflateResetOpenA InflateResetPreA InflateDictionaryAreaA InflateDictionaryCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfLeafA AFpZoneSAU LibRepA InitCallerFrames14A ArmHsetSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Module P:=SAU_A16_proof. Module W:=SAU_A16_walk.
Theorem call {rc:runConstT} resv:P.ISD16_stmt resv LR HP AI.
Proof.
 intros F FB R d0 d s m c sv idx hn z st pv dp dc t0 t1 t2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
 (ctx & frame & bk & len & reserved) (fp & closed & (lo & mid & df) & fk) di (room & gz & mf) f0 (pvpos & small & slot & ptr) cell dpp dlo dhi limit bounded data.
 set (G:=arm_ctxA F FB) in *. set (sp:=ac_s1 F) in *.
 destruct (proj1 (MemInvAc_iff LR HP AI G R d s m c) closed) as (la & lb & er & inv).
 pose proof inv as (_ & _ & wf & _ & _ & heap & [(ha & lib) buffer] & _).
 pose proof (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) inv)) as old.
 pose proof (actx_okA_site F ctx) as (_ & floor & depth & high & ceiling & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & traces).
 pose proof (actx_site_pushA F FB ctx bk) as site. pose proof (@ATOP_lo rc).
 pose proof site as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & single & _). assert (trace0:atraces_okA (ac_L F)) by exact (proj2 traces).
 pose proof room as ((_ & enough & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ mf) as used. unfold ARM_TICKS_MAX in enough.
 assert (len0:0<=zlength dc) by (unfold zlength;lia).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetOpenA.stream G R d s m c la lb ha idx z st hn pv (ac_lo F) (wz sp) heap lib ltac:(lia) small slot ptr) as (stream & cars & (owner & memb & low & up) & apart & acc).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateDictionaryAreaA.area G R d s m c la lb er ha idx z st hn pv dp (zlength dc) old lib small slot ptr cell dpp ltac:(lia)) as (db & sep & dacc).
 assert (us:bv_unsigned(wz sp)=sp) by (apply MState.unsigned_lit;unfold ARM_STACK_A,SAU_DS_FRAME in frame,depth;lia).
 unfold P.mISD16,arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.implMDA_leaves.
   eapply (SetCombined.set_dictionary AI resv (ac_L F) R d s (ac_lb G++la) lb (ac_fk G) ha m);
    first [exact single|exact stream|exact apart|exact acc|exact data|exact bounded|exact db|exact sep|exact dacc|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_car _ cars)|solve [lia]|solve [left;lia]|apply atraces_inA;[exact trace0|unfold ATRACES_A;repeat first [left;reflexivity|right]]|idtac].
   + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateResetPreA.prepare;[exact ctx|exact frame|exact fp|exact reserved|exact old|exact di|lia|vm_compute;reflexivity|exact f0|vm_compute;intuition congruence].
   + exists owner;split;[apply in_or_app;now left|exact (conj low up)].
   + change (zlength dc<2^31);lia.
   + left;change (dp+zlength dc<=ac_lo F);lia.
 - intros [[st' zr] raw] sy ry ms [post leaf].
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.zliftD_leafA _ _ _ _ _ _ _ _ _ leaf) as (gen & pure). cbn [fst] in pure.
   cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.isdw_postA] in post.
   destruct post as (inc & v0 & v1 & v2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & v3 & v4 & v5 & v6 & fy & fcy & my & nb & nl
    & machine & f1 & state & ticks & ni & nd & gr & heap' & out & ef & mi & rt & stk & _ & writes & range & layout & sr & car & head).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ inc) as grow.
   assert (cars':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.CARS st').
   { split;[apply car;exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_car _ cars)|]. split;[eapply ZtKeepQ.isetdict_carq;[exact pure|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carq _ cars)]|eapply ZtKeepQ.isetdict_carw;[exact pure|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cars_carw _ cars)]]. }
   set (count:=d_alloc_n raw) in *.
   rewrite us in stk,writes. rewrite <-app_assoc in heap',writes.
   rewrite state in ef.
   destruct (DriverAstrInflateDictionaryCloseAU.close G R ry d s sy m my c la lb er ha idx z (zr_strm zr) st st' hn pv sp nb nl count site
      ltac:(change (ac_lo F<=sp);unfold SAU_DS_FRAME,ARM_STACK_A in frame,depth;lia)
      ltac:(change (sp<=ac_sp F);unfold SAU_DS_FRAME in frame;lia)
      old di lib small slot ptr ltac:(lia) ni nd gr layout sr cars' (or_intror head) grow heap' out ef mi rt stk
      ltac:(intros a r client outside;apply writes;[exact r|exact client|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.isdX;tauto]) buffer) as (newinv & good & pres & stable).
   assert (saved:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m my).
   { intros b cells lowb hib c0;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact c0|];intros a within;apply stable;lia. }
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m my c la lb er lo mid sv LR ctx frame bk len inv saved pres df fk) as (dfy & fky & kept).
   assert (ryfp:fpA G ry) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grow|exact fp]).
   assert (holds:d_h raw=d_h d) by (rewrite state;destruct d;reflexivity).
   cbn [P.isd_post16]. split;[exact grow|]. exists fcy,my,c;split.
   + unfold P.ret16,arm_regsSAU. rewrite (MState.ret_pc_even W.SAU16_RET_ISD) in machine by (vm_compute;intuition congruence).
     do 16 eexists;exact machine.
   + split;[exact f1|]. split;[exact range|]. split.
     * unfold P.st16c,P.hst16. split;[exact ryfp|]. split;[rewrite holds,state;exact newinv|]. split;[eexists;eexists;exact dfy|exact fky].
     * split;[exact kept|]. split.
       -- split;[exact room|]. split;[exact gz|]. change (ArmKitPA.mfSA 23 d0 raw). rewrite state. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.mf_alloc16 21 d0 d _ count mf ltac:(lia) ltac:(lia)).
       -- split;[exact pvpos|]. split;[exact small|]. split;[unfold P.hst16;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.d_h_sd_hA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.nthN_setHS_same;[reflexivity|rewrite holds,(vw_h_len _ wf);lia]|exact ptr].
Qed.
