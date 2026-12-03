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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerScalarsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serStrA A_serStrAW A_serKeptA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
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
Lemma string s m p str pad : pre s m -> 8352<=W -> 0<=p<2^64 ->
  (p<>0 -> p+Z.of_nat (length str)+1+Z.of_nat(length pad) <= lo /\
    (p+Z.of_nat(length str)+1+Z.of_nat(length pad)<=SHB \/ HIGHMEM_LO<=p) /\
    A_serKeptA.ser_inblkA BL p (Z.of_nat(length str)+1) /\ bytes_at psegsAUS m p (str++[Z_to_bv 8 0])) ->
  (p<>0 -> A_serStrA.strlen_okA R m (sp-32) p str pad) ->
  evtF psegsAUS R
    (SerializerScalarsAU.result sp ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (fun m' => pre (s++DslState.ser_str (if p=?0 then None else Some (map bv_unsigned str))) m' /\
       munch (A_vnvA.vnv_entW L lo sp++[(S,S+20)]) m m' /\ wmono psegsAUS m m' /\ FrameA.fk_keep BL m m'))
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz S) (wz p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_dsl_ser_str) fc None m (seg_rom psegsAUS)).
Proof.
  intros PRE ROOM PTR STR SOK. unfold pre,gz_scalar_preSAU in PRE.
  do 29 (let H:=fresh in destruct PRE as [H PRE]).
  eapply (@A_serStrAW.ser_strA rc A_serKeptA.ser_keptA (fun LB W x => iff_refl _) A_serKeptA.ser_inblkA
    (@A_serbytesFW.dsl_ser_bytes_specA rc) A_serKeptA.ser_kept_bytes A_serKeptA.ser_inblk_subA
    (@A_serKeptA.ser_inblk_shzA rc) (@A_serKeptA.ser_inblk_keptA rc) AI HSM FREL FLAG
    _ R L st BL S (shadow_of S) p sp lo W s str pad m); try eassumption.
  - intros PN mf MU WM MI ST HA. exists pad. destruct (STR PN) as (PL & _).
    eapply (ser_gz_raw_SAU.gz_string_strlen_frameSAU AI L R st BL m mf sp lo p str pad);
      first [eassumption | apply SOK,PN | unfold Callee6a.AM_STK;lia].
  - intros. apply evtF_done. do 17 eexists. split; [reflexivity|].
    split; [unfold pre,gz_scalar_preSAU; repeat (split;[eassumption|]); eassumption|].
    repeat (split;[eassumption|]); eassumption.
Qed.
End Calls.
