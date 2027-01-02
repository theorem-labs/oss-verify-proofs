(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderScopeAU HeaderHeapA HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderReadWalkAU HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition writes F hb := [(hb+24,hb+32);(hb+36,hb+40);(hb+40,hb+48);(hb+48,hb+52);
    (hb+56,hb+64);(hb+64,hb+68);(ac_s1 F+72,ac_s1 F+80)].
Definition filled {rc:runConstT} F FB R (d:DS) s (mx:mem) sv slot hn z st pv hb pe pn pc me mn mc :=
 exists (m:mem) ez nz cz,
 DriverAstrInflateHeaderScopeAU.pending F FB R d s m sv (wz pn) slot hn z st pv hb [(pe,ez);(pn,nz);(pc,cz)] /\
 me=max18A pe ez /\ mn=max18A pn nz /\ mc=max18A pc cz /\
 munch (writes F hb) m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\
 rw_cells psegsAUS mx (hb+24) [C8(wz pe)] /\ rw_cells psegsAUS mx (hb+36) [C4(wz me)] /\
 rw_cells psegsAUS mx (hb+40) [C8(wz pn)] /\ rw_cells psegsAUS mx (hb+48) [C4(wz mn)] /\
 rw_cells psegsAUS mx (hb+56) [C8(wz pc)] /\ rw_cells psegsAUS mx (hb+64) [C4(wz mc)] /\
 rw_cells psegsAUS mx (ac_s1 F+72) [C8(wz pe)] /\ rw_cells psegsAUS mx (ac_s1 F+80) [C8(wz pn)].
Section Store.
Context {rc:runConstT}.
Definition zeros n:=repeat (Z_to_bv 8 0) n.
Lemma unpack m hb : rw_cells psegsAUS m hb [CB 80 (zeros 80)] ->
 rw_cells psegsAUS m hb [CB 24 (zeros 24); C8 (wz 0); CB 4 (zeros 4); C4 (wz 0); C8 (wz 0); C4 (wz 0); CB 4 (zeros 4);
                         C8 (wz 0); C4 (wz 0); CB 12 (zeros 12)].
Proof.
 intros raw. eapply InitMem.rw_cells_recast;[exact raw| | |reflexivity].
 - cbn;repeat split;reflexivity.
 - reflexivity.
Qed.
Variable resv:list(Z*Z).
Local Notation ctx18 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv).
Local Notation G18 := DriverAstrInflateHeaderScopeAU.pending.
Local Notation H18 := filled.
Lemma store : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv hb pe pn pc ez nz cz : Z),
    ctx18 F FB sv -> G18 F FB RNG d s m sv (wz pn) slot hn z st pv hb [(pe, ez); (pn, nz); (pc, cz)] ->
    0 <= hb /\ hb + 80 <= 2^64 /\ hb mod 8 = 0 /\ mem_inv psegsAUS m
    /\ shz0 psegsAUS m hb 80 /\ 0 <= shadow_of hb /\ shadow_of hb + 10 <= 2^64
    /\ (shadow_of hb + 10 <= hb \/ hb + 80 <= shadow_of hb)
    /\ (shadow_of hb + 10 <= ac_s1 F \/ ac_s1 F + 120 <= shadow_of hb)
    /\ (hb + 80 <= ac_s1 F \/ ac_s1 F + 120 <= hb)
    /\ (exists j24 j36 j40 j48 j56 j64 w72 : word,
          rw_cells psegsAUS m (hb + 24) [C8 j24] /\ rw_cells psegsAUS m (hb + 36) [C4 j36]
          /\ rw_cells psegsAUS m (hb + 40) [C8 j40] /\ rw_cells psegsAUS m (hb + 48) [C4 j48]
          /\ rw_cells psegsAUS m (hb + 56) [C8 j56] /\ rw_cells psegsAUS m (hb + 64) [C4 j64]
          /\ rw_cells psegsAUS m (ac_s1 F + 72) [C8 w72] /\ rw_cells psegsAUS m (ac_s1 F + 80) [C8 (wz pn)])
    /\ rng RNG hb 80 /\ rng RNG (shadow_of hb) 10 /\ rng RNG (ac_s1 F + 72) 16
    /\ forall m' : mem,
         munch [(hb + 24, hb + 32); (hb + 36, hb + 40); (hb + 40, hb + 48); (hb + 48, hb + 52);
                (hb + 56, hb + 64); (hb + 64, hb + 68); (ac_s1 F + 72, ac_s1 F + 80)] m m' ->
         wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
         rw_cells psegsAUS m' (hb + 24) [C8 (wz pe)] -> rw_cells psegsAUS m' (hb + 36) [C4 (wz (max18A pe ez))] ->
         rw_cells psegsAUS m' (hb + 40) [C8 (wz pn)] -> rw_cells psegsAUS m' (hb + 48) [C4 (wz (max18A pn nz))] ->
         rw_cells psegsAUS m' (hb + 56) [C8 (wz pc)] -> rw_cells psegsAUS m' (hb + 64) [C4 (wz (max18A pc cz))] ->
         rw_cells psegsAUS m' (ac_s1 F + 72) [C8 (wz pe)] -> rw_cells psegsAUS m' (ac_s1 F + 80) [C8 (wz pn)] ->
         H18 F FB RNG d s m' sv slot hn z st pv hb pe pn pc (max18A pe ez) (max18A pn nz) (max18A pc cz)
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

Proof.
 intros F FB R d s m sv i hn z st pv hb pe pn pc ez nz cz (ctx & top & fk0 & len & _) start.
 pose proof start as (c & p & pre & tail & lb & er & w72 & before & track & zero & opened & origin & mapped & _ & _ & _ & source & fp & ((lo & mid & df) & a72 & a80 & hncell) & fk).
 set (G:=arm_ctxA F FB).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fk0)) as site.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.geometry G R s m p hb pre tail lb heap) as (positive & bound & align & zero_sh & shlo & shhi & apart & shtop & data & shdata).
 assert (raw:rw_cells psegsAUS m hb [CB 80 (zeros 80)]).
 { pose proof (zero p (hb-16) 96 ltac:(apply in_or_app;right;now left)) as raw.
   replace (hb-16+16) with hb in raw by lia;exact raw. }
 pose proof (unpack m hb raw) as fields. pose proof ctx as (_ & low & depth & upper & ceil & _ & _ & al_top & _). pose proof (@ATOP_hi rc).
 unfold SAU_DS_FRAME,ARM_STACK_A in *. pose proof fp as (sr & _). unfold ARM_STACK_A in sr.
 split;[lia|]. split;[lia|]. split;[exact align|]. split;[unfold MemInvAo in opened;tauto|].
 split;[exact zero_sh|]. split;[exact shlo|]. split;[exact shhi|]. split;[exact apart|].
 split;[left;lia|]. split;[left;lia|]. split.
 - exists (wz 0),(wz 0),(wz 0),(wz 0),(wz 0),(wz 0),w72.
   split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 1 1 fields)|].
   split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 3 1 fields)|].
   split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 4 1 fields)|].
   split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 5 1 fields)|].
   split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 7 1 fields)|].
   split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m hb _ 8 1 fields)|]. exact (conj a72 a80).
 - split;[exact data|]. split;[exact shdata|]. split;[eapply ExecF.rng_sub';[exact sr|];lia|].
   intros mx mu mono valid e1 e2 n1 n2 c1 c2 nw ew. split.
   + exists m,ez,nz,cz. exact (conj start (conj eq_refl (conj eq_refl (conj eq_refl (conj mu (conj mono (conj valid (conj e1 (conj e2 (conj n1 (conj n2 (conj c1 (conj c2 (conj nw ew)))))))))))))).
   + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.preservation G R s m p hb pre tail lb heap F FB mx eq_refl ctx site top);[|exact mono].
     eapply munch_weaken;[|exact mu]. intros a outside0;cbn [outside] in *;intuition lia.
Qed.
End Store.
