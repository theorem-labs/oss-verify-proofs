(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32AW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serbytesFW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerRawzSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanEmbed.
Section Calls.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable HSM : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Variable FREL : FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Variable FLAG : FrameFlagA.fake_flag_a AI.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (BL : list ABase.ablock)
  (R : footprint) (S sp lo W : Z).
Let pre := gz_scalar_preSAU AI L st BL R S (shadow_of S) sp lo W.
Variables (ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
 (F : bvmap 5 word) (fc : bv 32).
Let ret y1 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31 m :=
  MS (mkR y1 (wz sp) gp (wz RATP_A) y5 y6 y7 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
    F (ret_pc ra) fc None m (seg_rom psegsAUS).
Definition result (P : mem -> Prop) (ms : machine_state) :=
 exists y1 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31 m,
  ms = ret y1 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31 m /\ P m.
Local Opaque Z.to_nat.
Lemma dictionary s m bs : pre s m -> 0<=Prelim.zlength bs<=32768 -> Forall (fun b=>0<=b<256) bs ->
 bytes_at psegsAUS m AddrAUS.d_ser_win (Stdio.to_bytes bs) -> A_irwStmt.slice_okIA R m AddrAUS.d_ser_win 32768 ->
 evtF psegsAUS R (result (fun m'=> A_serU32A.scellsA m' S (s++bs) /\ munch [(S,S+20);(sp-16,sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'))
 (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz S) (wz AddrAUS.d_ser_win) (wz(Prelim.zlength bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_dsl_ser_bytes) fc None m (seg_rom psegsAUS)).
Proof.
 intros (S8 & SH & S47 & E & SS & SP32 & IMG & LA & ROOM & W0 & W32 & SPH & ST & MI & BASE & UA & UG & HA & BK & FK & TOP & SZ & FREE & ZS & SC & RST & RI & RFK & RS & RQS) LEN RANGE B SL.
 set (k:=Z.to_nat 4194304). assert(K:Z.of_nat k=4194304) by (unfold k;rewrite Z2Nat.id by lia;reflexivity).
 assert (BS:map bv_unsigned (Stdio.to_bytes bs)=bs) by (apply SerRawzSAU_proof.to_bytes_unsignedL6;exact RANGE).
 pose proof (@ATOP_lo rc).
 assert (ACCESS:0<Prelim.zlength bs -> shz psegsAUS m AddrAUS.d_ser_win (Prelim.zlength bs) /\ rng R AddrAUS.d_ser_win (Prelim.zlength bs) /\ rng R (shadow_of AddrAUS.d_ser_win) (Z.of_nat(nshz AddrAUS.d_ser_win (Prelim.zlength bs)))).
 { intro N. destruct (SL AddrAUS.d_ser_win (Prelim.zlength bs) ltac:(lia) ltac:(lia) N) as (SHZ & _ & RG & RSH);split;[exact SHZ|];split;[exact RG|].
   unfold CalleeF6a.win_shad_rng,AsanEmbed.shad,AsanEmbed.ASHOFF in RSH. rewrite ShzArithA.nshz_val by lia.
   eapply rng_sub;[exact RSH| |];rewrite ?ShzArithA.shadow_of_div;unfold SHB;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia. }
 eapply evtF_cut.
 { eapply (A_serbytesFW.dsl_ser_bytes_specA R sp S AddrAUS.d_ser_win (Prelim.zlength bs) (firstn k s) (if Prelim.zlength s<=?4194304 then 0 else 1) (Stdio.to_bytes bs) lo m); try eassumption.
   - unfold Prelim.zlength;rewrite length_firstn;lia.
   - unfold Prelim.zlength,Stdio.to_bytes;rewrite length_map;reflexivity.
   - left;unfold HIGHMEM_LO in SH;lia.
   - intros N;destruct (ACCESS N) as [Z _];split;[lia|];split;[lia|exact Z].
   - lia.
   - left;lia.
   - right;lia.
   - eapply rng_sub;[exact RST|lia|lia].
   - intro N;exact (proj2 (ACCESS N)). }
 intros ms (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m' & -> & MU & WM & MI' & SC' & _).
 apply evtF_done;do 17 eexists;split;[reflexivity|];split;[|auto]. rewrite BS in SC'. unfold A_serU32A.scellsA. fold k.
 destruct bs as [|b bs].
 - destruct SC' as [[_ RW]|(j & J & _)];[|change (0<=j<0) in J;lia]. cbn [Prelim.zlength length Z.of_nat] in RW.
   change (Prelim.zlength []) with 0 in RW;rewrite !app_nil_r in RW|-*. rewrite Z.add_0_r in RW;exact RW.
 - apply (A_serU32A.ser_cells_convA_K k m' S s (b::bs) (Prelim.zlength(b::bs)));[exact K|reflexivity|unfold Prelim.zlength;cbn;lia|exact SC'].
Qed.
End Calls.
