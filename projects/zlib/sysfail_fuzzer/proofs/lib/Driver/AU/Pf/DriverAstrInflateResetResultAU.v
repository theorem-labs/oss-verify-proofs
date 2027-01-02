(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateResetRunAU DriverAstrInputAU DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA InflateResetBaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetBaseAU DriverAstrInflateResetRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Import ListNotations. Local Open Scope Z_scope.
Section Reset.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Local Notation ctx15:=(InflateResetBaseAU.ctx15 resv).
Local Notation st15c:=(InflateResetBaseAU.st15c DriverAstrRepAU.rep HP AI).
Local Notation room15:=InflateResetBaseAU.room15.
Local Notation src15:=InflateResetBaseAU.src15.
Local Notation mIR15:=(InflateResetBaseAU.mIR15 resv).
Local Notation mIR2_15:=(InflateResetBaseAU.mIR2_15 resv).
Local Notation ir_post15:=(InflateResetBaseAU.ir_post15 DriverAstrRepAU.rep HP AI).
Local Notation ir2_post15:=(InflateResetBaseAU.ir2_post15 DriverAstrRepAU.rep HP AI).
Lemma reset : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx15 F FB sv -> st15c F FB RNG d s m c sv hw -> room15 d0 21 d -> frm0 fc ->
    src15 d c slot hnv z st pv hw ->
    implMDA RNG (mIR15 z st d) s
      (fun r s' RNG' ms' => ir_post15 F FB RNG d0 m sv slot hnv pv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) (wz SA15_RET_R0) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv)
             a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflateReset) fc None m (seg_rom psegsAUS)).
Proof.
 intros F FB R d0 d s m c sv hw slot hn z st pv  t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
 (ctx & top & bk & len & reserve) (fp & inv & ((lo & mid & df) & cell) & fk) (room & gz & mf & di) f0
 (bound & -> & small & number & at_slot & ptr).
 unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (DriverAstrInflateResetRunAU.run resv F FB R d0 d s m c slot z st hn pv sv lo mid (wz SA15_RET_R0) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc None);[exact ctx|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact di|exact mf|exact room|exact df|exact cell|exact fk|exact small|exact at_slot|exact ptr|vm_compute;reflexivity|exact f0|cbn;first [exact I|lia]].
 - intros [[[st' z'] v] raw] s' R' ms' (grow & u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & machine & f0' & range & fp' & inv' & df' & cell' & fk' & pres & mf' & di').
   split;[exact grow|]. exists fc',m',c. split.
   + unfold InflateResetBaseAU.ret15. rewrite (MState.ret_pc_even SA15_RET_R0) in machine by (vm_compute;intuition congruence). do 16 eexists;exact machine.
   + split;[exact f0'|]. split;[exact range|]. split.
     * exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk'))).
     * exact (conj pres (conj room (conj gz (conj mf' di')))).
Qed.
Lemma reset2 : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv nwb : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx15 F FB sv -> st15c F FB RNG d s m c sv hw -> room15 d0 21 d -> frm0 fc ->
    src15 d c slot hnv z st pv hw -> -15 <= nwb <= 47 ->
    implMDA RNG (mIR2_15 z st nwb d) s
      (fun r s' RNG' ms' => ir2_post15 F FB RNG d0 m sv slot hnv pv s6 s7 (wz nwb) s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 1) (wz SA15_RET_R2) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz nwb)
             a2 a3 a4 a5 a6 a7 s6 s7 (wz nwb) s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflateReset2) fc None m (seg_rom psegsAUS)).
Proof.
 intros F FB R d0 d s m c sv hw slot hn z st pv w t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 s11 t3 t4 t5 t6 fr fc
 (ctx & top & bk & len & reserve) (fp & inv & ((lo & mid & df) & cell) & fk) (room & gz & mf & di) f0
 (bound & -> & small & number & at_slot & ptr) window.
 unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (DriverAstrInflateResetRunAU.run resv F FB R d0 d s m c slot z st hn pv sv lo mid (wz SA15_RET_R2) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz w) a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz 1) s6 s7 (wz w) s9 s10 s11 t3 t4 t5 t6 fr fc (Some w));[exact ctx|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact di|exact mf|exact room|exact df|exact cell|exact fk|exact small|exact at_slot|exact ptr|vm_compute;reflexivity|exact f0|cbn;first [exact I|lia]].
 - intros [[[st' z'] v] raw] s' R' ms' (grow & u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fr' & fc' & m' & machine & f0' & range & fp' & inv' & df' & cell' & fk' & pres & mf' & di').
   split;[exact grow|]. exists fc',m',c. split.
   + unfold InflateResetBaseAU.ret15. rewrite (MState.ret_pc_even SA15_RET_R2) in machine by (vm_compute;intuition congruence). do 16 eexists;exact machine.
   + split;[exact f0'|]. split;[exact range|]. split.
     * exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk'))).
     * split;[exact ptr|]. exact (conj pres (conj room (conj gz (conj mf' di')))).
Qed.
End Reset.
