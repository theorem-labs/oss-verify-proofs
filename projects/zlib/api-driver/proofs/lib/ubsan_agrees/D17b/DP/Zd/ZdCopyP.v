(* NOT THE ROW OWNER's EDITION; for        's /             's YES.        (                ),           , trial tree
   tfb: the owners' text 5817efc7 with: ONE Require added (PA_wviewP), a two-lemma block restated under marked names right
   after the `mem` abbreviation (le8_of_bytesKP_s7, rw_C8_of_wviewP_s7), and the TWO uses of
   `PA_keepC.rw_C8_of_wviewP` re-pointed to it: nothing else. WHY: the text named PA_keepC without Requiring it (it
   came in through ZdCopySrcP); PA_keepC has no product on the no-patch image. UNREAD. *)
(*         (zlib 1.4,           ): deflateCopy LAYER C on the set-16 PLAIN image, RE-CUT from             's 1.4
   DU/Zd/ZdCopyU (D5, feacb037) by        's             and                   (the P code: an 80-byte frame, s0 .. s7
   saved; s3 = 5968, s4 = the copy + 5888 and s5 = dest across the array zallocs, which return at + 0x104 / + 0x120 /
   + 0x13c / + 0x158; the frees of a refused array at + 0x25c .. + 0x2b8, the copy's at + 0x2b8 .. + 0x2c4, the failure
   return at + 0x2c8; my D35-twin ZdCopyRawP / ZdCopyRaw2P), then by hand. ZdStmt2DP's deflateCopy_stmtP at srep_def
   (ZdRepP). The U text's comment follows.
   (U) zlib 1.4 (                       ): RE-WALKED over Api14.deflateCopy14_m (D35 ZdCopyRawU's segments,
   ZdCopyRaw2P.dc_ok, the frees by dc_zf); the 1.3.1 failure model (dcF, deflateEnd's replay) is gone.
   unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER C, the assembly: ZdStmt2DP's deflateCopy_stmtP at
   srep_def (ZdRepU), in             's ZdInit2U shape. The model's run is ZdCopyModelP.dcopy_run (five schedule bits);
   its log is replayed while the machine runs: Layer A's segments (ZdCopyRawU / ZdCopyRaw2U) between the hook calls,
   ZdInitHookP.di_za at each zalloc; a refused array: deflateEnd(dest)'s frees (ZdCopyEndP.dend_replayK, which lets dest
   lie in a library block the frees keep; ZdInitFailU's bookkeeping); all granted: the copy's representation
   (ZdCopyRep2P.copy_srep_at over the source's twin, its DEQs by ZdDeqCopyU.DEQs_dcpy), and the source's own
   representation kept by ZdLawsU's frame and map laws. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader DeflateDeq.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkP ZiEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdInitModelP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdInitHookP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdInitLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdEndWalk1P ZdInitEndP ZdInitFailP ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdCopyRawP ZdCopyRaw2P ZdCopyModelP ZdCopyRepP ZdCopySrcP ZdCopyRep2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require PA_wviewP.   (*         the home of rw_cb_of_wviewP (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Api14 DeflPend.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.   (* image free: oZF, de_d, de_lb, de_slot (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require MallocTree.
(* the fleet's tuned lia (prunes the context to the goal's variables first; c34's profile: 83% of the time was zify
   scanning this proof's large context) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import LiaTuning.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqCopyU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiCopyKU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMalloc_iface.   (* the P heap (RHEAP) wins over any U one loaded on the way *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdCopyP () := KReplay.lz_vm "##zkI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V2DU2Zd6ZdDeqU4DEQsI47Corelib4Init5Logic3and!t/Y!u83:!u8&Deq4DREL!u']8ZdHzNewU4HZ14!u,82eq00!s@,7Numbers7BinNums1Z!uJi!w\0:ds_pendingK!tH?1!tHt>!tH,_outC56Stdlib6ZArith6BinInt1Z2le!tJxblock_start!t-t;ds_str!t'y<ds_lookahead!|Td6dcells!ttt=ds_high_water!tud7deq_gz!xyu9!wq$atus!t%xw_si!u+v<ds_hash!t+y>ds_lit_buf!t-x9ds_gz!z}[!t%@7ds_wrap!#6_19Datatypes4pro!#8ki4Prog3blk!t;<6option00!#<<s5cstrm00K!u^A!#7]tC!#7],buf_!y7|method!#4Fwlast_flush!~Rzbit!#3Uzmask!~Oxwindo!#4]y8ds_ins_h!#5_|!w9x!t++!w<x=!#7k'hif!#>ft?ds_match_lengt!wBuB!t/+availab!#C0yprev!u:{C!u:$x_chain!t3{A!t3&lazy!vP%!|pxlevel!t$t!#FJ%ategy!{ixgood!v4z=ds_nice!t,z!v9$ym_nex!}uu:!t'&end!t&xopt_len!w:xstatic!t,x:!#3{&e!#<Pxinse!#Nsu9ds_bi_buf!zDxbi_valid!{Iyelf_bl!#;Gx!#?]%!t,w;!#92&!t'{head!t'xB!#H31!t2w7!#7~$m!#\y8or!#\[u9MIN_MATCH!t%t>!#?r'!#Ykx=!yb'!#9@k6ZIface7arr!#6#w9!|k+!yQxprev!t#x!#Umw>!|_1!t-t?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/d!#H5xbl_count!|f{p!t#t8ds_dep!#MJh!#p{,5!sH$!#m&;3ad!#aquL_CODES!t#uD!t#z8B!u%'!#u\7not!#sn9x!#=sh>!t[&InvHash6hc_inv!xyr:prev!sM%!u]87f_equalK!#xX;1".
Module RPI := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.RMalloc_ifaceP.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require F_fmt_fp_lib.   (*         the two byte lemmas of the restated block (as PA_keepC l.18); Require only, by full path *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                 step 3,      text-local form *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
(** (      , NOT THE ROW OWNER's) PA_keepC's le8_of_bytesKP and rw_C8_of_wviewP RESTATED WORD FOR WORD under marked
    names, the second over PA_wviewP.rw_cb_of_wviewP: TO BE RE-POINTED when rw_C8_of_wviewP has a home that builds
    (PA_keepC, the keep closed form in the patched shape, has no product on the no-patch image) *)
Lemma le8_of_bytesKP_s7 : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.F_fmt_fp_lib.bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.F_fmt_fp_lib.Z_to_le_bytes_to_Z.
Qed.
Lemma rw_C8_of_wviewP_s7 : forall (m : mem) A, 0 <= A -> A + 8 <= 2^64 -> (A + 8 <= AddrP.img_lo \/ AddrP.img_hi <= A) ->
  (forall a, A <= a < A + 8 -> wview psegs m (wa a) <> None) -> exists w, rw_cells psegs m A [C8 w].
Proof.
  intros m A H0 H1 HR W. destruct (PA_wviewP.rw_cb_of_wviewP m A 8 H0 H1 HR W) as (bs & [[Hwf Hb] Hw]).
  exists (le_bytes_to_word bs). destruct Hwf as [HL _]. cbn in HL.
  split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb |- *. rewrite le8_of_bytesKP_s7 by exact HL. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** lia after the hook header and the zalloc request sizes are unfolded *)
Ltac hl := unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia.

(** the twin's core fields are the model state's (DeflateDeq.dcoreq) *)
Lemma deq_core : forall s t, ZdDeqU.DEQs s t ->
  ds_status t = ds_status s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s
  /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_gzhead t = ds_gzhead s /\ ds_wrap t = ds_wrap s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyP ()) [] "#2&Gp%1p%2p%3p'2g0000S10Q10g001Qf1f0O2g002WS11g0032S12f2f1O2Q!s7$4FS13!s7/5NS14g005hS15g006FS16f2O1g007bS17O3Q14Q!sB$8@S18f3O1Q17O3pB1000!sl%9`S19g00:<S1:!sd&;\S1;f2O!t9%Q19Q17g00=9S1<!s=+g00>WS1=f2O1!sL';!sg&?_S1>!sP%g00A>S1?!u0%!s$/!s[$!tn&BGS1@!sp%@f3O1O3!sD/CbS1A!sD%A!sD5E=S1B!sD%B!sD5F[S1C!sD%C!sD5H;S1D!sD%D!sD'!sA&IVS1E!sA%E!sA%!u1,f0Q12f4f3!u<&3f5f4!uH-Q16f5!w3&!s8'8f6!wE3!vR$:!sP%;f5!w60Q1<!s8-=!sK%!w+'!s3$>!sF'?!tL%!vz5g00JoS1FQ!s%~!s%J5Q15O2S1G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&lg00KOS1mO2S1ng00L\S1oQ1mO1O2S1pQ!s3-q!s3/r!s3/sg00M>S1tO2S1ug00NWS1vQ1sQ1tQ1vQ!sT,!s4$q!s40p!s40n!s40lQ1m!s/$k!xI$vQ!u7$!s/$i!s/'h!s/'g!s/'f!s/'e!s/'d!s/'c!s/'b!s/'a!s/'`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'Y!s/'X!s/'W!s/'V!s/'U!s/'T!s/'S!s/'R!s/'Q!s/'P!s/'O!s/'N!s/'M!s/'L!s/'K!s/'J!s/'I!s/'H!s/'G!s/'5!s%$@f5O1g00O7S1w!~B$4Q18!s/'6!s/'E!s/'D!s/%g00P\S1x!s4+R7S1y!sK'A!s=+SVS1z!s4+U1S1{!s4+VLS1|!s4+WlS1}!sg'B!s=+YFS1~!s4+ZdS20!s4+\BS21!sY':!s=+]aS22!s4+_BS23!sK';!s/'<!sF+`fS24!s4+bFS25!s4+ckS26!s4+eNS27!s4+fhS28!s4+hES29!s4+idS2!t^&Q1C!s=+kCS2;!s4+l`S2!tU,n<S2=!s4+oXS2>!s4'117S2?!s4+2SS2@!s4+3nS2!w5+15IS2!vZ&!#7Y&4g016fS2!tU+18CS2!x5+19bS2E!s4+;?S2F!s4+<\S2G!s4+>@S2H!t''!~6~!~6~!~6~!~6~!~6Y6O1Q1wf6!wv%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%O3Q11g01?YS2IQ19g01@3S2J!v%'2Q19Q2J!ul'2S2KO2!#DN&1ANS2Lf6O1Q2Lf7O1!#C^-2K!sM+BnS2M!sM%M!sM3!#E_+1DMS2N!s1%E`S2O!~3$2Q!s:$Q2O!tO%!#F:,Q!sT'G;S2P!sT1P!sT=HTS2Q!sT1Q!sT=ImS2R!sT1R!sT=KMS2S!sT1S!sT=LnS2T!sT1T!sT=NOS2U!sT1U!sT=P0S2V!sT1V!sT=QQS2W!sT1W!sT=S0S2X!sT1X!sT=TOS2Y!sT1Y!sT=UlS2Z!sT1Z!sT,!sQ0WES2[!sQ1[!sQ'!#J%0!#J3/g01X_S2\Q17!~|&!xo&Q!y,&4!z}$!sF%!|k$!z;&Q!zQ&!sF+!~D$g01Z4S2]!#LL'!~l%2!y>&Q!yT&!s[+!}\$Q2]!s0+;!sVA7g01ZQS2^!ya&Q!yw&!sG0[jS2_!x~&Q!y<&!sG0]CS2`!xC&Q!xY&4g01^]S2a!vv'7f!#N]&!uM$_6S2bQ15p-0!}f'!s2/!sI$PS2cf0!uE$;f8!sd%2S2dQ1A!s5$2Q!s,%P!sC%Bf8O1O6g01`jS2ef0Q!sQ-P!s,'7O1O5O2i203InspB0120O2!tF%!xC:!u9&!#9W&@!#3m$!s?-A!s?%A!s?4!xp%1B!s?4!we%1C!s?4D!s?%D!s?'!s<%E!s<%E!s<%!tk,f!s^%uQ1!#@'~!#@'~!#@'~!#@'~!#@'T7!#@'$7!|L%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'!{S&4Q2!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!se'!|A~!|A~!|A~!|A~!|AY8!|A%8!wv%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%!#:G$2I!#I,&2f9O!#I</!s5$S2f!#I<&Q2Lf9O1Q2Lf:!#I71f!sH'M!sH%M!sH3!#CC0Q2O!tR$!#I$,9!#Cl7!#>$%!#H{-!sO;Q!sO1Q!sO<R!sO1R!sO<S!sO1S!sO<T!sO1T!sO<U!sO1U!sO<V!sO1V!sO<W!sO1W!sO<X!sO1X!sO<Y!sO1Y!sO<Z!sO1Z!sO,!sL/[!sL1[!sL'!#B{6!#C#&!#H?'!yb$Q!s,'!z}%!#H?-!s?$O!s,'!sF08!s<%]!s0'16!tH%!x_&!xu'!#H:,!sV'!s0&;!sVA7Q!#H5$!sB$S!sB4_!xL&!xb'!sB/`!wn&!x+'4Q!#G~-!t{$7O3O1Q!#Gy?Q!#Gt,;O!#Gt&gQ1A!s5$2Q!s,%P!sC%Bf;O1O6Q!#Go$!sL,P!s,':!#Go$!#GhDg01bDS2hQ1uQ15!s+$F!#<i&5f0!s4$!#<n,5f1!s9$q!s95p!s95n!s95!#=&$!s4'!#=/$!s4'j!s40i!s40h!s40g!s40f!s40e!s40d!s40c!s40b!s40a!s40`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s405!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126Q1!#NK~!#NK~!#NK~!#NK~!#NKT9!#NK$9!#@&$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'!#A|$O4Q2!uN'29!s/'!t1'!#Cm$O4!#Co&4Q2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!se'!|A~!|A~!|A~!|A~!|AY:!|A%:!wv%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2if1O6!#MP%!#5%&!t<%3Q!#Kg~!#Kg~!#Kg~!#Kg~!#Kg~!#Kg~!#Kg~5f1f0!#JQ2!#K]~!#K]~!#K]~!#K]~!#K]~!#K]~!#K]~!#K]~!#K]&!s:63!s:64!s:r5!#KI%2iQ1!#B1~!#B1~!#B1~!#B1~!#B1T;!#B1$;!#>M$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2jf2!#B1+wf:!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3jQ1!#Ag~!#Ag~!#Ag~!#Ag~!#AgT<!#=#$<!#>'$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2kf3!#Ag+8f;O1!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE3kQ1!#AE~!#AE~!#AE~!#AE~!#AET=!#AE$=!#=a$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2lf4!#AE+6f<O1!wT'!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AEY!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3lQ1!#@{~!#@{~!#@{~!#@{~!#@{T>!#@{$>!#=?$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2mf5!#@{+Ef=O1!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3!#?g$!#@Y~!#@Y~!#@Y~!#@Y~!#@YQ?!#@Y$?!#<u$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2nf6!#@Y+Df>O1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@73nQ1!#@7~!#@7~!#@7~!#@7~!#@7T@!#@7$@!#<S$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2of7!#@7+xf?O1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3oQ1!#?m~!#?m~!#?m~!#?m~!#?mTA!#?m$A!#<1$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2pf8!#?m+yf@O1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3pQ1!#?K~!#?K~!#?K~!#?K~!#?KTB!#?K$B!#;g$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2qf9!#?K+AfAO1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3qQ1!#?%~!#?%~!#?%~!#?%~!#?%TC!#?%$C!#;E$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2rf:!#?%+zfBO1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3rQ1!#>_~!#>_~!#>_~!#>_~!#>_TD!#>_$D!#:{$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2sf;!#>_+{fCO1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3sQ1!#>=~!#>=~!#>=~!#>=~!#>=TE!#>=$E!#:Y$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2tf<!#>=+|fDO1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3!#=j$!#=s~!#=s~!#=s~!#=s~!#=sQF!#=s$F!#:7$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2uf=!#=s+}fEO1!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3!'CT~!'CT~!'CT~!'CT~!'CTWG!#=Q$G!#9m$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2vf>!#=Q+BfFO1!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3vQ1!#=/~!#=/~!#=/~!#=/~!#=/TH!#=/$H!#9K$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2wf?!#=/+~fGO1!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3wQ1!#<e~!#<e~!#<e~!#<e~!#<eTI!#<e$I!#9%$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2xf@!#<e'!#?x$!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3xQ1!#<C~!#<C~!#<C~!#<C~!#<CTJ!#<C$J!#8_$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2yfA!#<C+1fIO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3yQ1!#;y~!#;y~!#;y~!#;y~!#;yTK!#;y$K!#8=$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2zfB!#f}+:fJO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3zQ1!#;W~!#;W~!#;W~!#;W~!#;WTL!#;W$L!#7s$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2{fC!#PR+2fKO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53{Q1!#;5~!#;5~!#;5~!#;5~!#;5TM!#;5$M!#7Q$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2|fD!#;5+3fLO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E!#6w<!s:~!s:~!s:~!s:f!#:k~!#:k3|Q1!#:k~!#:k~!#:k~!#:k~!#:kTN!#:k$N!#7/$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2}fE!#cS+;fMO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3}Q1!#:I~!#:I~!#:I~!#:I~!#:ITO!#:I$O!#6e$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S2~fF!#:I+<fNO1!ub'!#:I~!#:I~!#:I~!#:Iqf0!#5#/0!#6[O!s:~!s:~!s:~!s:>!#:#~!#:#3~Q1!#:#~!#:#~!#:#~!#:#~!#:#TP!#:#$P!#6C$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S30fG!#a7+4fOO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]230Q1!#9]~!#9]~!#9]~!#9]~!#9]TQ!#9]$Q!#5y$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S31fH!#9]+5fPO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3!#8R$!#9;~!#9;~!#9;~!#9;~!#9;QR!#9;$R!#5W$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S32fI!#9;+6fQO1!uG'!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q32Q1!#8q~!#8q~!#8q~!#8q~!#8qTS!#8q$S!#55$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S33fJ!#8q+7fRO1!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s%$!#8O~!#8O33Q1!#8O~!#8O~!#8O~!#8O~!#8OTT!#8O$T!#4k$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S34fK!#8O+8fSO1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3!,ki~!,ki~!,ki~!,ki~!,kiWU!#8,$U!#4I$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S35fL!#8,+9fTO1!u+'!#8,~!#8,~!#8,y!#7w~!#7w~!#7w[!#7c~!#7c3!#3+$!#7c~!#7c~!#7c~!#7c~!#7cQV!#7c$V!#4#$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S36fM!#7c+:fUO1!t{'!#7c~!#7c~!#7ck!#7U~!#7U~!#7UG!#7A~!#7A3!->+~!->+~!->+~!->+~!->+WW!#7A$W!#3]$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S37fN!$\>+CfVO1!tr'!#7A~!#7A~!#7A]!#73~!#73~!#733!#6w~!#6w37!~@$!#6w~!#6w~!#6w~!#6w~!#6wQX!#6w$X!#3;$8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S38fO!#G:+;fWO1!ti'!#6w~!#6w~!#6wO!#6i~!#6i{!#6U~!#6U38!}v$!#6U~!#6U~!#6U~!#6U~!#6UQY!#6U$Y!~q%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S39fP!#6U+<fXO1!t`'!#6U~!#6U~!#6UA!#6G~!#6Gg!#63~!#6339!}T$!#63~!#63~!#63~!#63~!#63QZ!#63$Z!~O%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3:fQ!#63+=fYO1!tW'!#63~!#63~!#633!#5}~!#5}S!#5i~!#5i3:!}2$!#5i~!#5i~!#5i~!#5i~!#5iQ[!#5i$[!~,%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3;fR!#5i+>fZO1!tN'!#5i~!#5i~!#5[~!#5[B!#5G~!#5G3;!|h$!#5G~!#5G~!#5G~!#5G~!#5GQ\!#5G$\!}c%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3<fS!#5G+?f[O1!tE'!#5G~!#5Gs!#59~!#59'!#4}~!#4}3<!|F$!#4}~!#4}~!#4}~!#4}~!#4}Q]!#4}$]!}A%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3=fT!#4}+!#9e$!t<&!#4}~!#4}e!#4os!#4[~!#4[3=!{|$!#4[~!#4[~!#4[~!#4[~!#4[Q^!#4[$^!|w%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3>fU!#4[+Af]O1!t3'!#4[~!#4[W!#4M_!#49~!#493>!{Z$!#49~!#49~!#49~!#49~!#49Q_!#49$_!|U%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3?fV!#49+Bf^O1!t&'!#49~!#49I!#4'K!#3o~!#3o3?!{8$!#3o~!#3o~!#3o~!#3o~!#3oQ`!#3o$`!|3%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3@fW!$PG+>f_O1!sy'!#3o'm!#3o0m!#3o4m!#3o4m!#3o4m!#3o4m!#3o/m!#3a9!#3M~!#3M3@!zn$!#3M~!#3M~!#3M~!#3M~!#3MQa!#3M$a!{i%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3AfX!#3M%m!#48%!sp'!#3M'!|''!#3R-!s:%!#3W4!s>&!#3\3!s>0p!s>:n!s>5!#3]7!#3I{A!zj$!#3I~!#3I~!#3I~!#3I~!#3IQb!#3I$b!{e%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3BfY!#3I%!{j&!#40$!sl'!#3N~!#3N3!#36s!~z+B!zC$!~z~!~z~!~z~!~z~!~zVc!~z%c!{>%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3CfZ!~z2Efb!s,%c!~z{!~b`!~N+C!yo$!~N~!~N~!~N~!~N~!~NVd!~N%d!zj%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3Df[!~N2!~{$!sZ'!~N`!~6L!}z+D!yC$!}z~!}z~!}z~!}z~!}zVe!}z%e!z>%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%S3Ef\!}z2!~F$!sQ'!}z+t!}u1tf0!}X8!}D+E!xe$!}D~!}D~!}D~!}D~!}DVf!}D%f!y`%8!s/'6!s/'E!s/'D!s/'x!s/'y!s/'A!s/'z!s/'{!s/'|!s/'}!s/'B!s/'~!s/&20!s/'1!sA':!s8'2!s/'3!sA';!s/'<!sA'4!s/'5!s/'!u3'27!s/'!uN'29!s/'!t1'1C!s8'!t$'2!t$+=!s/'>!s/'?!s/'@!s/'!ur'2!uN+!sS+!t$+!vY'2!vk'2F!s/'G!s/'H!s/%f]!}A&t!}W&!s@'3!s<,f!s<%g!s<+!}m,g!s,%h!sA4Ffh!s,%i!sA4Efi!s,%j!sA4Dfj!s,%k!sA+mQ2CfkO1Q2Cfl!s<+5Q1>flO1Q1>fm!s<-2Bf!so$Bfn!s</AfnO1Q2Afo!s</@foO1Q2@fp!s</?fpO1Q2?fq!s</>fqO1Q2>fr!s</=frO1Q2=fs!s</<fsO1Q2<ft!s</;ftO1Q2;fu!u</CfuO1Q1Cfv!sR/:fvO1Q2:fw!s</9fwO1Q29fx!s</8fxO1Q28fy!s</7fyO1Q27fz!s</6fzO1Q26f{!s</5f{O1Q25f|!s</4f|O1Q24f}!t~/<f}O1Q1<f~!s</;f~O1Q1;p+01@!sk/3!s8&!s0&A!sB/2!s8&!s0&B!sw/:!s8&!s0&C!s^/1!s8&!s0&D!sB/0!s8&!s0&E!sz/~!s8&!s0&F!sB/B!s8&!s0&G!sB/}!s8&!s0&H!sB/|!s8&!s0&I!sB/{!s8&!s0&J!sB/z!s8&!s0&K!sB/A!s8&!s0&L!sB/y!s8&!s0&M!sB/x!s8&!s0&N!sB/D!s8&!s0&O!sB/E!s8&!s0&P!sB/6!s8&!s0&Q!sB/8!s8&!s0&R!sB/w!s8&!s0&S!sB/@!s8&!s0&TO1O3g01baS3F!sJ0T!sJ+!%l5$!1ED+A!sE+A!sE+S3G!sH-B!sH+B!sH-H!sH-C!sH+C!sH-I!sH-D!sH+D!sH-J!vV0T!vV+!sE&KO2S3LO2S3MO2S3NO2f0Q3FQ3GQ3Nf8!s1$HQ3Mf=!s1$IQ3LfM!s1$JQ3Kf5f4O!s$+pB0000!s+~!s+~!s+uf0O1i271HpB2127f0O1!s0~!s0~!s0~!s0~!s0ki282_HpB0128i291C!s1$9f1f0O2n2111000010!#I[$!xl%!sQ$:2DR!s2$:!sR'00!sR87i2;1t!s1$;i2<1!1S4$<o").
Qed.

(** a grant of the stream's block map lies in a heap block of the list *)
Lemma grant_blk : forall (d : DS) LB LBL b ptr n, ZRepP.grant_at (bmap (d_blocks d) LBL) b ptr n ->
  exists blk, In blk (LB ++ LBL) /\ blk_addr blk <= ptr /\ ptr + n <= blk_addr blk + blk_size blk.
Proof.
  intros d LB LBL b ptr n (blk & L & E & R). exists blk.
  split; [apply in_or_app; right; exact (bmap_In _ _ _ _ L)|]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in E. lia.
Qed.

Lemma sgrant_blk : forall (d : DS) LB LBL ob ptr n, ZdRepP.sgrant_at (bmap (d_blocks d) LBL) ob ptr n ->
  exists blk, In blk (LB ++ LBL) /\ blk_addr blk <= ptr /\ ptr + n <= blk_addr blk + blk_size blk.
Proof. intros d LB LBL ob ptr n (b & _ & G). exact (grant_blk d LB LBL b ptr n G). Qed.

(** frees of a prefix of the front entries keep every block behind them *)
Lemma front_keep : forall NB NL (T : list (N * (bptr * Z))) L F1 F2 b, lbl_rel NB NL -> map fst NB = F1 ++ F2 -> In b L ->
  In b (lrems F1 (NB ++ T) (NL ++ L)).
Proof.
  induction NB as [|[i [p k]] NB IH]; intros [|blk NL] T L F1 F2 b R E Hb; cbn in R; try contradiction.
  - destruct F1 as [|f F1]; cbn in E; [|discriminate]. cbn. exact Hb.
  - destruct R as (_ & _ & R). destruct F1 as [|f F1]; [cbn [lrems]; apply in_or_app; right; exact Hb|].
    cbn [map app] in E. injection E as Ef E. subst f.
    cbn [app lrems]. unfold brem. cbn [blk_lookup blk_remove lrem]. rewrite !N.eqb_refl.
    exact (IH NL T L F1 F2 b R E Hb).
Qed.

(** a table key the id bound covers *)
Lemma bmap_key_lt : forall (T : list (N * (bptr * Z))) L b blk n, ids_ok T n -> bmap T L b = Some blk -> Z.of_N b < n.
Proof.
  intros T L b blk n (FI & _). revert L. induction T as [|[k x] T IH]; intros [|y L] BM; cbn in BM; try discriminate.
  apply Forall_cons_iff in FI as [F0 FI]. cbn [fst] in F0.
  destruct (N.eqb_spec k b) as [<-|NE]; [exact F0| exact (IH FI L BM)].
Qed.

(** the source's blocks are old: their ids are below the counter *)
Lemma def_old : forall (L : list (N * (bptr * Z))) LBL dt S p n, ids_ok L n ->
  ZRepP.grant_at_hz 32 (bmap L LBL) (ds_self_blk dt) S 5968 ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_window_blk dt) (DSLayout.p_window p) (arr_len (ds_window dt)) ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_prev_blk dt) (DSLayout.p_prev p) (2 * arr_len (ds_prev dt)) ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_head_blk dt) (DSLayout.p_head p) (2 * arr_len (ds_head dt)) ->
  ZdRepP.sgrant_at_hz 32 (bmap L LBL) (ds_pending_buf_blk dt) (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf dt)) ->
  forall b, In b (def_blks dt) -> Z.of_N b < n.
Proof.
  intros L LBL dt S p n IDS (bs & Es & _) (w & Ew & (bw & Ebw & _)) (q & Eq & (bq & Ebq & _)) (h & Eh & (bh & Ebh & _))
    (u & Eu & (bu & Ebu & _)) b Hb.
  unfold def_blks in Hb. rewrite Ew, Eq, Eh, Eu in Hb. cbn [oblk app In] in Hb.
  destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; eapply bmap_key_lt; eassumption.
Qed.

Section Z4.
  Context {rc : runConstT}.
(** dest's z_stream: the four cells deflateEnd reads, from the walks' cell list *)
Lemma zs_zs4 : forall (m : mem) A z0 st za zf opq z1, rw_cells psegs m A (ZiCopyWalkP.zs_cells z0 st za zf opq z1) ->
  rw_cells psegs m (A + 56) (ZiEndWalkP.zs4_cells st za zf opq).
Proof using .
  intros m A z0 st za zf opq z1 H. apply zs_cells_split in H. destruct H as (_ & H56 & H64 & H72 & H80 & _).
  unfold ZiEndWalkP.zs4_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (A + 56 + 8) with (A + 64) by lia. replace (A + 64 + 8) with (A + 72) by lia.
  replace (A + 72 + 8) with (A + 80) by lia.
  exact (conj H56 (conj H64 (conj H72 H80))).
Qed.
End Z4.

(** the source keeps its representation: deflateCopy writes only dest's 112 bytes and hook_X among the old client
    addresses (rpres), dest misses the source's footprint, the source's blocks are heap blocks (never hook_X), and the
    grown block map names the source's ids as before *)
Section SK.
  Context {rc : runConstT}.
Lemma src_keep : forall st (m m' : mem) (d : DS) LB LBL HA pv z ds SP pd nb NL,
  ZdRepP.srep_def m (bmap (d_blocks d) LBL) HA pv z ds -> RHEAP st (LB ++ LBL) m ->
  rpres (LB ++ LBL) SP (ZdStmtDP.zdiX pd) m m' ->
  (forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a) ->
  (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) ->
  (forall b, In b (def_blks ds) -> bmap (nb ++ d_blocks d) (NL ++ LBL) b = bmap (d_blocks d) LBL b) ->
  ZdRepP.srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv z ds.
Proof using .
  intros st m m' d LB LBL HA pv z ds SP pd nb NL SR HP RP PDX PVB MAP.
  eapply ZdLawsP.srep_def_map_ok; [| intros b Hb; exact (MAP b Hb)].
  eapply ZdLawsP.srep_def_frame_ok; [exact SR|].
  assert (HEAP : forall a, in_block (LB ++ LBL) a -> ~ ZdStmtDP.zdiX pd a -> m' (wa a) = m (wa a)).
  { intros a IB NX. destruct IB as (b & Hb & B1 & B2).
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (RP a ltac:(lia) ltac:(right; right; exists b; split; [exact Hb| lia]) NX) as (E & _). exact E. }
  assert (NHX : forall a, in_block (LB ++ LBL) a -> ~ HookP.hook_X a).
  { intros a (b & Hb & B1 & B2) HX. apply ZdInitLibP.hook_X_img' in HX.
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
  intros a [FS|FB].
  - destruct PVB as (b & Hb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists b; split; [exact Hb|]; unfold fp_strm in FS; replace (Z.of_N SIZEOF_z_stream) with 112 in FS by reflexivity; lia).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (Y & _). exact (Y FS).
  - destruct FB as (b & blk & Hb & Lb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists blk; split; [apply in_or_app; right; exact (bmap_In _ _ _ _ Lb)| lia]).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (_ & Y). apply Y. exists b, blk. auto.
Qed.

(** dest misses a range inside the source's footprint *)
Lemma pd_apart_fp : forall pd pv L ids R k,
  (forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks L ids a) ->
  (forall x, R <= x < R + k -> fp_strm pv x \/ fp_blks L ids x) -> 0 < k -> pd + 112 <= R \/ R + k <= pd.
Proof using .
  intros pd pv L ids R k PDX IN K0.
  destruct (Z_le_gt_dec (pd + 112) R) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec (R + k) pd) as [L2|L2]; [right; exact L2| exfalso].
  set (x := Z.max pd R). destruct (PDX x ltac:(unfold x; lia)) as (N1 & N2).
  destruct (IN x ltac:(unfold x; lia)) as [F|F]; [exact (N1 F)| exact (N2 F)].
Qed.

(** a grant of one of the state's ids lies in its footprint *)
Lemma grant_fp : forall L b ptr n ids x, ZRepP.grant_at L b ptr n -> In b ids -> ptr <= x < ptr + n -> fp_blks L ids x.
Proof using . intros L b ptr n ids x G I X. exact (ZRepLawsP.grant_in L b ptr n x ids G I X). Qed.

Lemma sgrant_fp : forall L ob ptr n ids x, ZdRepP.sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b ids) ->
  ptr <= x < ptr + n -> fp_blks L ids x.
Proof using . intros L ob ptr n ids x G I X. exact (ZdLawsP.sgrant_in L ob ptr n x ids G I X). Qed.

(** the source's cells the walks read, as one fact carried across the call: its struct, z_stream and four arrays *)
Definition srcf (m : mem) (pv S : Z) (cs : ZdCopyRawP.dcs) (z0 z1 : list byte) (ws hs lb : Z)
    (wsrc psrc hsrc bsrc : list byte) : Prop :=
  rw_cells psegs m S (ZdCopyRawP.dc_cells cs)
  /\ rw_cells psegs m pv (ZiCopyWalkP.zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1)
  /\ rw_cells psegs m (ZdCopyRawP.c_win cs) [CB (Z.to_nat (2 * ws)) wsrc]
  /\ rw_cells psegs m (ZdCopyRawP.c_prv cs) [CB (Z.to_nat (2 * ws)) psrc]
  /\ rw_cells psegs m (ZdCopyRawP.c_hd cs) [CB (Z.to_nat (2 * hs)) hsrc]
  /\ rw_cells psegs m (ZdCopyRawP.c_pb cs) [CB (Z.to_nat (4 * lb)) bsrc].

(** the six ranges those cells occupy *)
Definition srcf_ivls (pv S : Z) (cs : ZdCopyRawP.dcs) (ws hs lb : Z) : list (Z * Z) :=
  [(S, 5968); (pv, 112); (ZdCopyRawP.c_win cs, 2 * ws); (ZdCopyRawP.c_prv cs, 2 * ws); (ZdCopyRawP.c_hd cs, 2 * hs);
   (ZdCopyRawP.c_pb cs, 4 * lb)].

Lemma srcf_rp : forall (m m' : mem) LB SP (X : Z -> Prop) pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcf m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> rpres LB SP X m m' -> 0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => rclient_range LB SP (fst iv) (snd iv) /\ forall a, fst iv <= a < fst iv + snd iv -> ~ X a)
         (srcf_ivls pv S cs ws hs lb) ->
  srcf m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof using .
  intros m m' LB SP X pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc (C1 & C2 & C3 & C4 & C5 & C6) RP W0 H0 L0 FA.
  unfold srcf_ivls in FA.
  repeat match type of FA with Forall _ (_ :: _) => let F := fresh "F" in apply Forall_cons_iff in FA; destruct FA as [F FA] end.
  cbn [fst snd] in *.
  split; [eapply rpres_rw_cells; [exact RP| exact C1| rewrite ZdCopyRepP.dc_cells_sizeZ; apply F| rewrite ZdCopyRepP.dc_cells_sizeZ; apply F]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C2| rewrite zs_cells_size; apply F0| rewrite zs_cells_size; apply F0]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C3| rewrite cb_size by lia; apply F1| rewrite cb_size by lia; apply F1]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C4| rewrite cb_size by lia; apply F2| rewrite cb_size by lia; apply F2]|].
  split; [eapply rpres_rw_cells; [exact RP| exact C5| rewrite cb_size by lia; apply F3| rewrite cb_size by lia; apply F3]|].
  eapply rpres_rw_cells; [exact RP| exact C6| rewrite cb_size by lia; apply F4| rewrite cb_size by lia; apply F4].
Qed.

Lemma srcf_tr : forall (m m' : mem) W pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcf m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> munch W m m' -> wmono psegs m m' -> 0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv)) (srcf_ivls pv S cs ws hs lb) ->
  srcf m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof using .
  intros m m' W pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc (C1 & C2 & C3 & C4 & C5 & C6) MU WM W0 H0 L0 FA.
  unfold srcf_ivls in FA.
  repeat match type of FA with Forall _ (_ :: _) => let F := fresh "F" in apply Forall_cons_iff in FA; destruct FA as [F FA] end.
  cbn [fst snd] in *.
  split; [eapply rw_cells_transport_n; [apply ZdCopyRepP.dc_cells_sizeZ| exact C1| exact MU| exact WM| exact F]|].
  split; [eapply rw_cells_transport_n; [apply zs_cells_size| exact C2| exact MU| exact WM| exact F0]|].
  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C3| exact MU| exact WM| exact F1]|].
  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C4| exact MU| exact WM| exact F2]|].
  split; [eapply rw_cells_transport_n; [apply cb_size; lia| exact C5| exact MU| exact WM| exact F3]|].
  eapply rw_cells_transport_n; [apply cb_size; lia| exact C6| exact MU| exact WM| exact F4].
Qed.

(** across a hook call: the six ranges lie in heap blocks of a sublist of the call's list, apart from hook_X *)
Lemma srcf_hk : forall (m m' : mem) L L0 SP pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcf m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> rpres L SP HookP.hook_X m m' -> (forall b, In b L0 -> In b L) ->
  0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => (exists b, In b L0 /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                    /\ forall a, fst iv <= a < fst iv + snd iv -> ~ HookP.hook_X a) (srcf_ivls pv S cs ws hs lb) ->
  srcf m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof using .
  intros m m' L L0 SP pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc SR RP INC W0 H0 L0' FA.
  eapply srcf_rp; [exact SR| exact RP| exact W0| exact H0| exact L0'|].
  eapply Forall_impl; [| exact FA]. intros [R k] ((b & Hb & B1 & B2) & NX). cbn [fst snd] in *.
  split; [right; right; exists b; split; [exact (INC b Hb)| lia]| exact NX].
Qed.

(** writes inside the blocks of a list's prefix miss ranges inside the blocks of its rest *)
Lemma src_disj : forall st P R (m : mem) W ivs, RHEAP st (P ++ R) m ->
  Forall (fun w : Z * Z => exists bn, In bn P /\ blk_addr bn <= fst w /\ snd w <= blk_addr bn + blk_size bn) W ->
  Forall (fun iv : Z * Z => exists b, In b R /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b) ivs ->
  Forall (fun iv : Z * Z => disjoint_from W (fst iv) (snd iv)) ivs.
Proof using .
  intros st P R m W ivs HP FW FI. pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  eapply Forall_impl; [| exact FI]. intros [x k] (b & Hb & B1 & B2). cbn [fst snd] in *.
  eapply MallocTree.Forall_disjoint_from; [exact FW|]. intros lo hi (bn & Hbn & N1 & N2). cbn [fst snd] in N1, N2.
  assert (NE : blk_id bn <> blk_id b).
  { intros E. apply (ZdInitLibP.nodup_app_disj _ _ (blk_id bn) ND (in_map _ _ _ Hbn)). rewrite E. apply in_map. exact Hb. }
  destruct (RPI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hbn))
              (in_or_app _ _ _ (or_intror Hb)) NE) as [D|D]; lia.
Qed.

(** writes inside the blocks of a list's prefix miss ranges inside the blocks of its rest or at or above ATOP *)
Lemma src_disj' : forall st P R (m : mem) W ivs, RHEAP st (P ++ R) m ->
  Forall (fun w : Z * Z => exists bn, In bn P /\ blk_addr bn <= fst w /\ snd w <= blk_addr bn + blk_size bn) W ->
  Forall (fun iv : Z * Z => (exists b, In b R /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                            \/ ATOP <= fst iv) ivs ->
  Forall (fun iv : Z * Z => disjoint_from W (fst iv) (snd iv)) ivs.
Proof using .
  intros st P R m W ivs HP FW FI. pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  eapply Forall_impl; [| exact FI]. intros [x k] H. cbn [fst snd] in *.
  eapply MallocTree.Forall_disjoint_from; [exact FW|]. intros lo hi (bn & Hbn & N1 & N2). cbn [fst snd] in N1, N2.
  pose proof (RPI.RHEAP_block_range_proof _ _ _ bn HP (in_or_app _ _ _ (or_introl Hbn))) as (R1 & R2 & R3 & R4 & R5).
  destruct H as [(b & Hb & B1 & B2)|HA]; [| lia].
  assert (NE : blk_id bn <> blk_id b).
  { intros E. apply (ZdInitLibP.nodup_app_disj _ _ (blk_id bn) ND (in_map _ _ _ Hbn)). rewrite E. apply in_map. exact Hb. }
  destruct (RPI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hbn))
              (in_or_app _ _ _ (or_intror Hb)) NE) as [D|D]; lia.
Qed.

Lemma apart_sym : forall a n b k, ZdCopyRaw2P.apart a n b k -> ZdCopyRaw2P.apart b k a n.
Proof using . unfold ZdCopyRaw2P.apart. intros. lia. Qed.

(** five ranges pairwise apart, as ten apart facts (kept folded: lia never splits them) *)
Lemma aa5 : forall a1 n1 a2 n2 a3 n3 a4 n4 a5 n5, ZdRepP.all_apart [(a1, n1); (a2, n2); (a3, n3); (a4, n4); (a5, n5)] ->
  ZdCopyRaw2P.apart a1 n1 a2 n2 /\ ZdCopyRaw2P.apart a1 n1 a3 n3 /\ ZdCopyRaw2P.apart a1 n1 a4 n4
  /\ ZdCopyRaw2P.apart a1 n1 a5 n5 /\ ZdCopyRaw2P.apart a2 n2 a3 n3 /\ ZdCopyRaw2P.apart a2 n2 a4 n4
  /\ ZdCopyRaw2P.apart a2 n2 a5 n5 /\ ZdCopyRaw2P.apart a3 n3 a4 n4 /\ ZdCopyRaw2P.apart a3 n3 a5 n5
  /\ ZdCopyRaw2P.apart a4 n4 a5 n5.
Proof using .
  intros a1 n1 a2 n2 a3 n3 a4 n4 a5 n5 H. cbn [ZdRepP.all_apart] in H. unfold ZdCopyRaw2P.apart.
  destruct H as (F1 & F2 & F3 & F4 & _).
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H as [? H] end.
  (*           (    , mirrors ZdCopyU aa5): each conjunct is one hypothesis word for word; tauto over the ten disjunctions took 22.8 s u *)
  cbn [fst snd] in *. first [ solve [ repeat split; assumption ] | tauto ].
Qed.

(** one range in a block of a list's prefix, one in a block of its rest: apart *)
Lemma new_old_apart : forall st P R (m : mem) bn b x k y j, RHEAP st (P ++ R) m -> In bn P -> In b R ->
  blk_addr bn <= x -> x + k <= blk_addr bn + blk_size bn -> blk_addr b <= y -> y + j <= blk_addr b + blk_size b ->
  ZdCopyRaw2P.apart x k y j.
Proof using .
  intros st P R m bn b x k y j HP Hbn Hb N1 N2 B1 B2. pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  unfold ZdCopyRaw2P.apart. rewrite map_app in ND.
  assert (NE : blk_id bn <> blk_id b).
  { intros E. apply (ZdInitLibP.nodup_app_disj _ _ (blk_id bn) ND (in_map _ _ _ Hbn)). rewrite E. apply in_map. exact Hb. }
  destruct (RPI.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hbn))
              (in_or_app _ _ _ (or_intror Hb)) NE) as [D|D]; lia.
Qed.

(** what deflateCopy leaves of the             z_stream and its blocks' bytes (dest's 112 bytes and hook_X are the only
    old client addresses written; neither meets them) *)
Lemma src_frame : forall st (m m' : mem) (d : DS) LB LBL SP pv ds pd,
  RHEAP st (LB ++ LBL) m -> rpres (LB ++ LBL) SP (ZdStmtDP.zdiX pd) m m' ->
  (forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a) ->
  (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + 112 <= blk_addr b + blk_size b) ->
  forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a -> m' (wa a) = m (wa a).
Proof using .
  intros st m m' d LB LBL SP pv ds pd HP RP PDX PVB.
  assert (HEAP : forall a, in_block (LB ++ LBL) a -> ~ ZdStmtDP.zdiX pd a -> m' (wa a) = m (wa a)).
  { intros a IB NX. destruct IB as (b & Hb & B1 & B2).
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (RP a ltac:(lia) ltac:(right; right; exists b; split; [exact Hb| lia]) NX) as (E & _). exact E. }
  assert (NHX : forall a, in_block (LB ++ LBL) a -> ~ HookP.hook_X a).
  { intros a (b & Hb & B1 & B2) HX. apply ZdInitLibP.hook_X_img' in HX.
    pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
  intros a [FS|FB].
  - destruct PVB as (b & Hb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists b; split; [exact Hb|]; unfold fp_strm in FS; replace (Z.of_N SIZEOF_z_stream) with 112 in FS by reflexivity; lia).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (Y & _). exact (Y FS).
  - destruct FB as (b & blk & Hb & Lb & B1 & B2).
    assert (IB : in_block (LB ++ LBL) a)
      by (exists blk; split; [apply in_or_app; right; exact (bmap_In _ _ _ _ Lb)| lia]).
    apply HEAP; [exact IB|]. intros [X|X]; [| exact (NHX a IB X)].
    destruct (PDX a ltac:(unfold ZdStmtDP.ZSTRM_SIZE in X; lia)) as (_ & Y). apply Y. exists b, blk. auto.
Qed.

(** the source's srep_at at the end, for the copy's representation (copy_srep_at reads it) *)
Lemma src_keep_at : forall (m m' : mem) L HA pv z dt S p gh,
  ZdRepP.srep_at m L HA pv z dt S p gh ->
  (forall a, fp_strm pv a \/ fp_blks L (def_blks dt) a -> m' (wa a) = m (wa a)) ->
  ZdRepP.srep_at m' L HA pv z dt S p gh.
Proof using .
  intros m m' L HA pv z dt S p gh SAt AG.
  pose proof SAt as SA0.
  destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (ZdLawsP.srep_at_frame_gen m m' L HA pv z dt S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. eapply ZRepLawsP.wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.
End SK.

(*             's note in ZdInit2U: the kernel unfolds dd_tick first; keep it expanded *)
Local Strategy expand [dd_tick].
(* ===================================================================== *)
(** ** zlib 1.4: one zfree hook call at the replay level (the model's ZF event: one raw_free, the block leaves the
    replay's table), the machine at the hook's entry with a1 = the block's pointer; the U twin of ZdEndWalkU's slots,
    without their code (D35's dc_free_* walk to each `jalr a2`) *)

Section ZF.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

  Lemma dc_zf : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab : Z) (errv : word) (b : N) (p : bptr) (A n : Z),
    RHEAP st LB m -> In (p, A, n) LB -> blk_lookup b (d_blocks d) = Some (p, n) ->
    rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    (forall (st' : PState) (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (lb_remove p LB) m' -> ps_so st' = ps_so st -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
       rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (sd_blocks d (blk_remove b (d_blocks d)))) st' Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZF b :: rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + HOOK_HDR)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrP.f_fa_zfree_hook) fc None m (seg_rom psegs)).
  Proof using ZFR.
    intros until n. intros HP INB LK ERR AUX MI ST ATL LOSP SPAB AB TP K.
    cbn [replayD]. apply implM_getD'. rewrite LK. cbn beta iota.
    apply implMD_bind_cps.
    eapply implMD_liftP.
    { eapply ZFR with (st := st) (LB := LB) (p := p) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
        [exact HP| exact INB| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP| exact SPAB| exact AB
        | exact TP]. }
    cbv beta. intros [] st2 ms2
      (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
       & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
    subst ms2. apply evt_done. apply implM_modify_seq.
    exact (K st2 m2 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a HP2 SO2 MI2 ST2 ERR2 AUX2 RP2).
  Qed.
End ZF.

(* ===================================================================== *)
(** ** zlib 1.4: the frees of a refused array allocation (+ 0x25c .. + 0x2c8), slot by slot: pending_buf, head, prev,
    window (each skipped when its pointer is NULL), then the copy itself; each through the SOURCE's zfree hook, each one
    ZF event of the replay. D35's dc_free_* walk to the `jalr a2`; dc_zf runs the hook. The cells the later slots and
    the failure return read ride along (dcu_carry), kept by each hook's rpres. *)

Definition dcu_carry (m : mem) (pv S za opq NS pd FRA : Z) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
    (dst : word) : Prop :=
  rw_cells psegs m pv (ZiCopyWalkP.zs_cells z0 S za AddrP.f_fa_zfree_hook opq z1)
  /\ rw_cells psegs m NS (ZdCopyRawP.dc_cells c) /\ rw_cells psegs m FRA FRc /\ rw_cells psegs m (pd + 56) [C8 dst].

Lemma dcu_carry_pres : forall (m m' : mem) LK SP pv S za opq NS pd FRA z0 z1 c FRc dst,
  dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst -> rpres LK SP (fun _ => False) m m' ->
  rclient_range LK SP pv 112 -> rclient_range LK SP NS 5968 -> rclient_range LK SP FRA (Z.of_nat (cells_size FRc)) ->
  rclient_range LK SP (pd + 56) 8 ->
  dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst.
Proof.
  intros m m' LK SP pv S za opq NS pd FRA z0 z1 c FRc dst (ZS & NC & FR & DC) RP RZ RN RF RD.
  refine (conj _ (conj _ (conj _ _))).
  - eapply rpres_rw_cells; [exact RP| exact ZS| exact RZ| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact NC| exact RN| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact FR| exact RF| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact DC| exact RD| intros a _ []].
Qed.

Lemma zfh_range : 0 <= AddrP.f_fa_zfree_hook < 2^64.
Proof. lia. Qed.

Section Slots.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

  (** the common frame of the four array slots and the state slot *)
  Local Ltac slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP retaddr :=
    apply evt_done;
    eapply (dc_zf ZFR); [exact HP| exact INB| exact LK0| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP
                         | exact SPAB| exact AB| exact TP| ];
    intros ?st' ?m' ?t0' ?t1' ?t2' ?a0' ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7' ?t3' ?t4' ?t5' ?t6' ?HP' ?SO' ?MI' ?ST' ?ERR'
      ?AUX' ?RP';
    rewrite (ret_pc_even retaddr) by lia.

  Lemma dcu_slot_b : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA B : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 <= B < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    ZdEndWalkU.de_slot d LB ob p A n B ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' ->
       stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv) s3 s4 s5
                  s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x26c))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 B) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x25c))) fc None m (seg_rom psegs)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ BR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & _ & _ & _).
    destruct ob as [b|]; cbn [ZdEndWalkU.de_slot ZdEndWalkU.oZF app ZdEndWalkU.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_b _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S za AddrP.f_fa_zfree_hook opq B z0 z1);
        [lia| lia| lia| lia| lia| exact ZV| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB;
         pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _);
         cbn [blk_addr blk_size fst snd] in RA1; lia| intros _].
      zstep. subst B.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymR2P.s_deflateCopy + 0x26c)%Z)).
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - subst B.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_b _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S za AddrP.f_fa_zfree_hook opq 0 z0 z1);
        [lia| lia| lia| lia| lia| exact ZV| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.
End Slots.

Section Slots2.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

  Local Ltac slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP retaddr :=
    apply evt_done;
    eapply (dc_zf ZFR); [exact HP| exact INB| exact LK0| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP
                         | exact SPAB| exact AB| exact TP| ];
    intros ?st' ?m' ?t0' ?t1' ?t2' ?a0' ?a1' ?a2' ?a3' ?a4' ?a5' ?a6' ?a7' ?t3' ?t4' ?t5' ?t6' ?HP' ?SO' ?MI' ?ST' ?ERR'
      ?AUX' ?RP';
    rewrite (ret_pc_even retaddr) by lia.

  Lemma dcu_slot_h : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 ->
    0 <= ZdCopyRawP.c_hd c < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    ZdEndWalkU.de_slot d LB ob p A n (ZdCopyRawP.c_hd c) ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' ->
       stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x26c))) fc None m (seg_rom psegs)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ N0 NH FR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & NC & _ & _).
    destruct ob as [b|]; cbn [ZdEndWalkU.de_slot ZdEndWalkU.oZF app ZdEndWalkU.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _).
      cbn [blk_addr blk_size fst snd] in RA1.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_h _ m F fc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB; lia| intros _].
      zstep. rewrite EB.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymR2P.s_deflateCopy + 0x284)%Z)).
      apply implM_prefix'. apply ZdCopyRawP.dc_free_h_ret. apply evt_done.
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_h _ m F fc ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.


  Lemma dcu_slot_p : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 ->
    0 <= ZdCopyRawP.c_prv c < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    ZdEndWalkU.de_slot d LB ob p A n (ZdCopyRawP.c_prv c) ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' ->
       stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x288))) fc None m (seg_rom psegs)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ N0 NH FR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & NC & _ & _).
    destruct ob as [b|]; cbn [ZdEndWalkU.de_slot ZdEndWalkU.oZF app ZdEndWalkU.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _).
      cbn [blk_addr blk_size fst snd] in RA1.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_p _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB; lia| intros _].
      zstep. rewrite EB.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymR2P.s_deflateCopy + 0x29c)%Z)).
      apply implM_prefix'. apply ZdCopyRawP.dc_free_p_ret. apply evt_done.
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_p _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.


  Lemma dcu_slot_w : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (lo ab pv S za opq NS pd FRA : Z) (errv : word) (z0 z1 : list byte) (c : ZdCopyRawP.dcs) (FRc : list cell)
      (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 -> 0 < NS -> NS + 2^13 <= 2^64 ->
    0 <= ZdCopyRawP.c_win c < 2^64 ->
    dcu_carry m pv S za opq NS pd FRA z0 z1 c FRc dst ->
    (forall b, In b LK -> In b (ZdEndWalkU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) pv 112 -> rclient_range LK (bv_unsigned sp) NS 5968 ->
    rclient_range LK (bv_unsigned sp) FRA (Z.of_nat (cells_size FRc)) -> rclient_range LK (bv_unsigned sp) (pd + 56) 8 ->
    ZdEndWalkU.de_slot d LB ob p A n (ZdCopyRawP.c_win c) ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' ->
       stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dcu_carry m' pv S za opq NS pd FRA z0 z1 c FRc dst ->
       rpres (ZdEndWalkU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 pv)
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 pv) s3 s4 s5
               s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2a0))) fc None m (seg_rom psegs)).
  Proof using ZFR.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ N0 NH FR CAR KEEP RZ RN RF RD SLOT K.
    pose proof zfh_range as ZFH. pose proof CAR as (ZV & NC & _ & _).
    destruct ob as [b|]; cbn [ZdEndWalkU.de_slot ZdEndWalkU.oZF app ZdEndWalkU.de_d ZdEndWalkU.de_lb] in *.
    - destruct SLOT as (LK0 & INB & EB).
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & _).
      cbn [blk_addr blk_size fst snd] in RA1.
      apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_w _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros E; exfalso; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in EB; lia| intros _].
      zstep. rewrite EB.
      slot_hook HP INB LK0 ERR AUX MI ST ATL LOSP SPAB AB TP (symaddr ((SymR2P.s_deflateCopy + 0x2b4)%Z)).
      apply implM_prefix'. apply ZdCopyRawP.dc_free_w_ret. apply evt_done.
      eapply K; try eassumption.
      eapply dcu_carry_pres; [exact CAR| eapply rpres_weaken; [exact RP'| apply Z.le_refl| exact KEEP| intros ? Hf; exact Hf]
                             | exact RZ| exact RN| exact RF| exact RD].
    - apply implM_prefix'.
      eapply (ZdCopyRawP.dc_free_w _ m F fc ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1 c);
        [lia| lia| lia| lia| lia| lia| lia| exact ZV| exact NC| intros _| intros E; exfalso; lia].
      apply evt_done. eapply K; [exact HP| reflexivity| exact MI| exact ST| exact ERR| exact AUX| exact CAR| apply rpres_refl].
  Qed.

End Slots2.

Section SlotS.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

  (** the copy itself (+ 0x2b8 .. + 0x2c4, zfree(opaque, ds)), then the failure return (+ 0x2c8: dest->state = NULL,
      Z_MEM_ERROR, the epilogue); [spc] is the caller's sp, the frame at spc - 80; P keeps dest in s5 (U: s3) *)
  Lemma dcu_slot_s : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev) (d : DS) (st : PState)
      (LB : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra spc gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
      (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word)
      (lo ab pv S za opq NS pd : Z) (errv : word) (z0 z1 j : list byte) (b0 : N) (pS : bptr) (AS nS : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned spc + -80) -> ATOP <= lo -> lo + HOOK_STACK_P + 80 <= bv_unsigned spc ->
    bv_unsigned spc <= ab -> ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    0 < pv -> pv + 2^8 <= 2^64 -> 0 <= opq < 2^64 ->
    0 < pd -> pd + 2^8 <= 2^64 -> pd mod 8 = 0 -> (pd + 112 <= lo \/ bv_unsigned spc <= pd) ->
    rw_cells psegs m pv (ZiCopyWalkP.zs_cells z0 S za AddrP.f_fa_zfree_hook opq z1) ->
    rw_cells psegs m (bv_unsigned spc + -80) (ZdCopyRawP.dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
    rw_cells psegs m (pd + 56) [C8 dst] ->
    rclient_range (lb_remove pS LB) (bv_unsigned spc + -80) (pd + 56) 8 ->
    blk_lookup b0 (d_blocks d) = Some (pS, nS) -> In (pS, AS, nS) LB -> NS = AS + HOOK_HDR ->
    (forall (st' : PState) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) ms',
       RHEAP st' (lb_remove pS LB) m' -> ps_so st' = ps_so st -> rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rpres (lb_remove pS LB) (bv_unsigned spc + -80) (fun _ => False) m m' ->
       ZdCopyRawP.dc_fail_post F fc fra spc gp tp t0' t1' t2' fs0 fs1 a1' a2' a3' a4' a5' a6' a7' fs2 fs3 fs4 fs5
         fs6 fs7 s8 s9 s10 s11 t3' t4' t5' t6' lo pd m' ms' ->
       implM psegs (replayD raw_malloc raw_free rest (sd_blocks d (blk_remove b0 (d_blocks d)))) st' Q ms') ->
    implM psegs (replayD raw_malloc raw_free (ZF b0 :: rest) d) st Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spc + -80)) gp tp t0 t1 t2 (Z_to_bv 64 NS) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 pv) s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x2b8))) fc None m (seg_rom psegs)).
  Proof using ZFR.
    intros until nS.
    intros HP ERR AUX MI ST ATL LOSP SPAB AB TP PV0 PVH OPQ PD0 PDH PD8 PDS ZV FR DC RD LK0 INB ENS K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    pose proof zfh_range as ZFH. unfold HOOK_STACK_P in LOSP.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spc + -80)) = bv_unsigned spc + -80)
      by (rewrite unsigned_lit by lia; reflexivity).
    apply implM_prefix'.
    eapply (ZdCopyRawP.dc_free_s _ m F fc ra (Z_to_bv 64 (bv_unsigned spc + -80)) gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7
              s3 s4 (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv S NS za AddrP.f_fa_zfree_hook opq z0 z1);
      [lia| lia| lia| lia| exact ZV| ].
    zstep. subst NS.
    apply evt_done.
    eapply (dc_zf ZFR); [exact HP| exact INB| exact LK0| exact ERR| exact AUX| exact MI| rewrite USP; exact ST| exact ATL
                         | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| ].
    intros st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HP' SO' MI' ST' ERR' AUX' RP'.
    rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x2c8)%Z))) by lia.
    rewrite USP in ST', RP'.
    assert (FR' : rw_cells psegs m' (bv_unsigned spc + -80) (ZdCopyRawP.dc_frame j fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7))
      by (eapply rpres_rw_cells; [exact RP'| exact FR| left; lia| intros ? _ Hf; exact Hf]).
    assert (DC' : rw_cells psegs m' (pd + 56) [C8 dst])
      by (eapply rpres_rw_cells; [exact RP'| exact DC| exact RD| intros ? _ Hf; exact Hf]).
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (ZdCopyRawP.dc_fail_ret m' F fc (Z_to_bv 64 (symaddr ((SymR2P.s_deflateCopy + 0x2c8)%Z))) spc gp tp t0' t1' t2' _ s1 a0' a1' a2' a3' a4' a5' a6' a7'
                (Z_to_bv 64 pv) s3 s4 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 dst lo pd j);
        [exact MI'| exact ST'| lia| exact FR'| exact PD0| exact PDH| exact PD8| exact PDS| exact DC']. }
    intros ms' POST. apply evt_done.
    eapply K; [exact HP'| exact SO'| exact ERR'| exact AUX'| exact RP'| exact POST].
  Qed.
End SlotS.

(* ===================================================================== *)
(** ** the failure path's bookkeeping (zlib 1.4, + 0x25c .. + 0x2c8), stage by stage: each free takes the FRONT entry
    of the table and the FRONT block of the list (the newest grant first: pending_buf, head, prev, window, then the
    copy itself), so every slot's facts and the table / list after it are closed forms; the     cells ride every
    hook (they lie in the client statics, outside every hook's write set) *)

Lemma dcu_lbr_head : forall (q : bptr) A r (L : list block), List.NoDup (map blk_id ((q, A, r) :: L)) ->
  lb_remove q ((q, A, r) :: L) = L.
Proof.
  intros q A r L ND. cbn [map] in ND. apply List.NoDup_cons_iff in ND as [NI _].
  rewrite HookPProof.lb_remove_cons_drop by reflexivity. apply HookPProof.lb_remove_notin'. exact NI.
Qed.

Lemma dcu_stage : forall (d : DS) (o : option (bptr * Z * list byte)) (k r : Z) (T : list (N * (bptr * Z)))
    (L : list block) (p0 : bptr),
  List.NoDup (map blk_id (ZdInitLibP.oblkI o r ++ L)) ->
  exists p A n, ZdEndWalkU.de_slot (sd_blocks d (ZdInitFailP.onb o k r ++ T)) (ZdInitLibP.oblkI o r ++ L)
                  (ZdInitModelP.ob (ZdInitLibP.isnone o) k) p A n (ZdInitLibP.oval o)
    /\ ZdEndWalkU.de_lb (ZdInitLibP.oblkI o r ++ L) (ZdInitModelP.ob (ZdInitLibP.isnone o) k) p = L
    /\ ZdEndWalkU.de_d (sd_blocks d (ZdInitFailP.onb o k r ++ T)) (ZdInitModelP.ob (ZdInitLibP.isnone o) k)
       = sd_blocks d T.
Proof.
  intros d [[[q A] b]|] k r T L p0 ND.
  - exists q, A, r.
    cbn [ZdInitLibP.oblkI ZdInitFailP.onb ZdInitLibP.isnone ZdInitModelP.ob app ZdInitLibP.oval
         ZdEndWalkU.de_slot ZdEndWalkU.de_lb ZdEndWalkU.de_d] in *.
    rewrite !d_blocks_sd, sd_blocks_sd_blocks. cbn [blk_lookup blk_remove]. rewrite N.eqb_refl.
    split; [split; [reflexivity| split; [left; reflexivity| reflexivity]]|].
    split; [apply dcu_lbr_head; exact ND| reflexivity].
  - exists p0, 0, 0.
    cbn [ZdInitLibP.oblkI ZdInitFailP.onb ZdInitLibP.isnone ZdInitModelP.ob app ZdInitLibP.oval
         ZdEndWalkU.de_slot ZdEndWalkU.de_lb ZdEndWalkU.de_d].
    split; [reflexivity| split; reflexivity].
Qed.

Lemma dcu_allocinj_rp : forall (mA mB : mem) L SP (dX : DS), rpres L SP (fun _ => False) mA mB ->
  allocinj_cells psegs PAEF_BLOCK PAEF_EXT mA dX -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT mB dX.
Proof.
  intros mA mB L SP dX RP (AR & NCa & EL & (rest & RL & EXT)).
  unfold allocinj_cells. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rpres_rw_cells; [exact RP| exact AR| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                 | intros ? _ []]|].
  split; [eapply rpres_rw_cells; [exact RP| exact NCa| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                 | intros ? _ []]|].
  split; [eapply rpres_rw_cells; [exact RP| exact EL| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
                                 | intros ? _ []]|].
  exists rest. split; [exact RL|].
  eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096);
    [reflexivity| exact RP| exact EXT| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia
    | intros ? _ []].
Qed.

Lemma dcu_allocinj_eq : forall (m : mem) (d1 d2 : DS), allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d1 ->
  d_sched32 d1 = d_sched32 d2 -> d_alloc_n d1 = d_alloc_n d2 -> d_cfg d1 = d_cfg d2 ->
  allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d2.
Proof. intros m d1 d2 H E1 E2 E3. unfold allocinj_cells in *. rewrite <- E1, <- E2, <- E3. exact H. Qed.

(** list paths: the state's block (the last of the new ones), a kept block (one of the old list) *)
Local Ltac dcu_in_q0 := repeat (apply in_or_app; right); left; reflexivity.
Local Ltac dcu_in_tail H := repeat (apply in_or_app; right); exact H.
Local Ltac dcu_in_old H := repeat (apply in_or_app; right); right; exact H.

(* ===================================================================== *)
(** ** the copy's facts about the twin (zlib 1.4, all four granted) *)

(** more of the twin's core fields are the model state's (DeflateDeq.dcoreq) *)
Lemma dcu_deq_more : forall s t, ZdDeqU.DEQs s t ->
  ds_sym_next t = ds_sym_next s /\ ds_pending_buf_size t = ds_pending_buf_size s /\ ds_pending_out t = ds_pending_out s
  /\ ds_pending t = ds_pending s /\ ds_high_water t = ds_high_water s /\ ds_strstart t = ds_strstart s
  /\ ds_insert t = ds_insert s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdCopyP ()) [] "#2'Yp%1p%2p%3p'2g0000S10Q10g001Qf1f0O2g002WS11g0032S12f2f1O2Q!s7$4FS13!s7/5NS14g005hS15g006FS16f2O1g007bS17O3Q14Q!sB$8@S18f3O1Q17O3pB1000!sl%9`S19g00:<S1:!sd&;\S1;f2O!t9%Q19Q17g00=9S1<!s=+g00>WS1=f2O1!sL';!sg&?_S1>!sP%g00A>S1?!u0%!s$/!s[$!tn&kCS1@!sp%@f3O1O3!sD/O7S1A!sD%A!sD2Q18!s?%8!s?4!v&$Q16!s?4!th$Q1>!s?4!u5$Q1;!s?'!tM%12SS1B!sA%B!sA%!u=/f0Q12f4f3!uH&3f5f4!uT-Q16f5!w?&!u&,6!wQ3!v^$:!sP%;f5!wB0Q1<!s8-=!sK%!w8'!s3$>!sF'?!tL%!w-5g00JoS1CQ!s%~!s%J5Q15O2S1D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&ig00KOS1jO2S1kg00L\S1lQ1jO1O2S1mQ!s3-n!s3/o!s3/pg00M>S1qO2S1rg00NWS1sQ1pQ1qQ1sQ!sT,!s4$n!s40m!s40k!s40iQ1j!s/$h!xI$sQ!u7$!s/$f!s/'e!s/'d!s/'c!s/'b!s/'a!s/'`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'Y!s/'X!s/'W!s/'V!s/'U!s/'T!s/'S!s/'R!s/'Q!s/'P!s/'O!s/'N!s/'M!s/'L!s/'K!s/'J!s/'I!s/'H!s/'G!s/'F!s/'E!s/'D!s/'5!#5Q$BGS1t!~B%A!~B$4Q18!s/'6!s/%g00IVS1u!s4+H;S1v!s4+P\S1w!s4+R7S1x!s4+CbS1y!s4+SVS1z!s4+U1S1{!s4+VLS1|!s4+WlS1}!s4+E=S1~!s4+YFS20!s4+ZdS21!s4+\BS22!u5':!s=+]aS23!s4+_BS24!sK';!s/'<!sF+`fS25!s4+bFS2!v#,ckS27!s4+eNS28!s4+fhS29!s4+hES2!tP,idS2;!s4+F[S2!t>&Q1@!s=+l`S2=!s4+n<S2>!s4+oXS2?!s4'117S2!s^&Q1B!s=+3nS2A!s4+5IS2!sB&!#7h&4g016fS2C!s4+8CS2D!s4+9bS2E!s4+;?S2F!s4+<\S2G!s4+>@S2H!t''!~E~!~E~!~E~!~E~!~EUQ1t!#>N$Af6!wv%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%O3Q11g01?YS2IQ19g01@3S2J!v%'2Q19Q2J!ul'2S2KO2!#D_'ANS2Lf6O1Q2Lf7O1!#Cm-2K!sM+BnS2M!sM%M!sM3!#F|+1DMS2N!s1%E`S2O!~3$2Q!s:$Q2O!tO%!#FF-!sT'G;S2P!sT1P!sT=HTS2Q!sT1Q!sT=ImS2R!sT1R!sT=KMS2S!sT1S!sT=LnS2T!sT1T!sT=NOS2U!sT1U!sT=P0S2V!sT1V!sT=QQS2W!sT1W!sT=S0S2X!sT1X!sT=TOS2Y!sT1Y!sT=UlS2Z!sT1Z!sT,!sQ0WES2[!sQ1[!sQ'!#J80!#JB/g01X_S2\Q17!~|&!xo&Q!y,&4!z}$!sF%!|k$!z;&Q!zQ&!sF+!~M$g01Z4S2]!#L['!~u%2!y>&Q!yT&!s['!~^%Q2]!s0'!~f&!sV;17g01ZQS2^!ya&Q!yw&!sG0[jS2_!x~&Q!y<&!sG0]CS2`!xC&Q!xY&4g01^]S2a!vv'!#Nl+!uM$_6S2bQ15p-0!}f'!s2/!sI$PS2cf0Q2]Q1;f8!sd%2S2dQ1y!s5$2Q!s,%P!sC%~f8O1O6g01`jS2ef0Q!sQ-P!s,'7O1O5O2i203InspB0120O2!tF%!xC:!u9&!vk%Q1@!#3m$!s?-A!s?%A!s?4!uk&8!s?46!x='!s?3!y&%1>!s?4;!s?%;!s?'!s<%B!s<%B!s<%!u-/f!s`%rQ1!#@F~!#@F~!#@F~!#@F~!#@FT7!yT,4!yD'4!y4'4Q1u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'!|j&4Q2=!s/'>!s/'?!s/'!sJ'!{\&4Q2!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!se'!|A~!|A~!|A~!|A~!|AY8!|A%8!wv%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'!#9T$!|A$!s/&1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%!#:I$2I!#IH&3f9O!#IW/!s5$S2f!#IW&Q2Lf9!#IR$:!#IR1f!sH'M!sH%M!sH3!#C^0Q2O!tR$!#IC,9!#D/7!#>C%!#I>-!sO;Q!sO1Q!sO<R!sO1R!sO<S!sO1S!sO<T!sO1T!sO<U!sO1U!sO<V!sO1V!sO<W!sO1W!sO<X!sO1X!sO<Y!sO1Y!sO<Z!sO1Z!sO,!sL/[!sL1[!sL'!#C>6!#CB&!#HZ'!yb$Q!s,'!z}%!#HZ-!s?$O!s,'!sF08!s<%]!s0'16!tH%!x_&!xu'!#HU,!sV&!s0&1@!sV@17Q!#HP$!sB$S!sB4_!xL&!xb'!sB/`!wn&!x+'4Q!#HA-!tK$7O3O1Q!#H<?Q!#H7,;O!#H7&gQ1y!s5$2Q!s,%P!sC%~f;O1O6Q!#H2$!sL,P!s,':!#H2$!#H'Dg01bDS2hQ1rQ15!s+$C!#<i&5f0!s4$!#<n,5f1!s9$n!s95m!s95k!s95!#=&$!s4'!#=/$!s4'g!s40f!s40e!s40d!s40c!s40b!s40a!s40`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s405!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126Q1!#NK~!#NK~!#NK~!#NK~!#NKT9!#NK$9!#@&$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'!#Co%4Q2=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!se'!|A~!|A~!|A~!|A~!|AY:!|A%:!wv%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2if1O6!#MP%!#5%&!wm$O3Q!#Kg~!#Kg~!#Kg~!#Kg~!#Kg~!#Kg~!#Kg~5f1f0!#JQ2!#K]~!#K]~!#K]~!#K]~!#K]~!#K]~!#K]~!#K]~!#K]&!s:63!s:64!s:r5!#KI%2iQ1!#B1~!#B1~!#B1~!#B1~!#B1T;!#B1$;!#>M$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'!#d6$4Q20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2jf2!#B1+Af:!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3!#@u$!#Ag~!#Ag~!#Ag~!#Ag~!#AgQ<!#=#$<!#>'$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2kf3!#Ag+8f;O1!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE3kQ1!#AE~!#AE~!#AE~!#AE~!#AET=!#AE$=!#=a$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2lf4!#AE+6f<O1!wT'!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AEY!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3lQ1!#@{~!#@{~!#@{~!#@{~!#@{T>!#@{$>!#=?$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2mf5!#@{+uf=O1!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3mQ1!#@Y~!#@Y~!#@Y~!#@Y~!#@YT?!#@Y$?!#<u$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2nf6!#@Y+vf>O1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@73nQ1!#@7~!#@7~!#@7~!#@7~!#@7T@!#@7$@!#<S$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2of7!#@7+wf?O1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3oQ1!#?m~!#?m~!#?m~!#?m~!#?mTA!#?m$A!#<1$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2pf8!#?m+xf@O1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3pQ1!#?K~!#?K~!#?K~!#?K~!#?KTB!#?K$B!#;g$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2qf9!#?K+yfAO1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3!#>x$!#?%~!#?%~!#?%~!#?%~!#?%QC!#?%$C!#;E$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2rf:!#?%+zfBO1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3!&Vu~!&Vu~!&Vu~!&Vu~!&VuWD!#>_$D!#:{$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2sf;!#>_+{fCO1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3sQ1!#>=~!#>=~!#>=~!#>=~!#>=TE!#>=$E!#:Y$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2tf<!#>=+|fDO1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3tQ1!#=s~!#=s~!#=s~!#=s~!#=sTF!#=s$F!#:7$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2uf=!#=s+}fEO1!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3uQ1!#=Q~!#=Q~!#=Q~!#=Q~!#=QTG!#=Q$G!#9m$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2vf>!#=Q+~fFO1!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3vQ1!#=/~!#=/~!#=/~!#=/~!#=/TH!#=/$H!#9K$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2wf?!#=/'!#@K$!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3wQ1!#<e~!#<e~!#<e~!#<e~!#<eTI!#<e$I!#9%$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2xf@!#<e+1fHO1!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3xQ1!#<C~!#<C~!#<C~!#<C~!#<CTJ!#<C$J!#8_$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2yfA!#<C+2fIO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3yQ1!#;y~!#;y~!#;y~!#;y~!#;yTK!#;y$K!#8=$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2zfB!#}-+:fJO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3zQ1!#;W~!#;W~!#;W~!#;W~!#;WTL!#;W$L!#7s$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2{fC!#PR+3fKO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53{Q1!#;5~!#;5~!#;5~!#;5~!#;5TM!#;5$M!#7Q$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2|fD!#;5+4fLO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E!#6w<!s:~!s:~!s:~!s:f!#:k~!#:k3|Q1!#:k~!#:k~!#:k~!#:k~!#:kTN!#:k$N!#7/$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2}fE!#cS+;fMO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3}Q1!#:I~!#:I~!#:I~!#:I~!#:ITO!#:I$O!#6e$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S2~fF!#:I+<fNO1!ub'!#:I~!#:I~!#:I~!#:Iqf0!#5#/0!#6[O!s:~!s:~!s:~!s:>!#:#~!#:#3~Q1!#:#~!#:#~!#:#~!#:#~!#:#TP!#:#$P!#6C$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S30fG!#a7+5fOO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]230Q1!#9]~!#9]~!#9]~!#9]~!#9]TQ!#9]$Q!#5y$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S31fH!#9]+6fPO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3!#8R$!#9;~!#9;~!#9;~!#9;~!#9;QR!#9;$R!#5W$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S32fI!#9;+7fQO1!uG'!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q32Q1!#8q~!#8q~!#8q~!#8q~!#8qTS!#8q$S!#55$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S33fJ!#8q+8fRO1!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s%$!#8O~!#8O33Q1!#8O~!#8O~!#8O~!#8O~!#8OTT!#8O$T!#4k$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S34fK!#8O+9fSO1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3!,ki~!,ki~!,ki~!,ki~!,kiWU!#8,$U!#4I$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S35fL!#8,+:fTO1!u+'!#8,~!#8,~!#8,y!#7w~!#7w~!#7w[!#7c~!#7c3!#3+$!#7c~!#7c~!#7c~!#7c~!#7cQV!#7c$V!#4#$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S36fM!#7c+;fUO1!t{'!#7c~!#7c~!#7ck!#7U~!#7U~!#7UG!#7A~!#7A3!->+~!->+~!->+~!->+~!->+WW!#7A$W!#3]$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S37fN!#7A+<fVO1!tr'!#7A~!#7A~!#7A]!#73~!#73~!#733!#6w~!#6w37!~@$!#6w~!#6w~!#6w~!#6w~!#6wQX!#6w$X!#3;$8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S38fO!$l7+@fWO1!ti'!#6w~!#6w~!#6wO!#6i~!#6i{!#6U~!#6U38!}v$!#6U~!#6U~!#6U~!#6U~!#6UQY!#6U$Y!~q%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S39fP!#FN+=fXO1!t`'!#6U~!#6U~!#6UA!#6G~!#6Gg!#63~!#6339!}T$!#63~!#63~!#63~!#63~!#63QZ!#63$Z!~O%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3:fQ!#63+>fYO1!tW'!#63~!#63~!#633!#5}~!#5}S!#5i~!#5i3:!}2$!#5i~!#5i~!#5i~!#5i~!#5iQ[!#5i$[!~,%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3;fR!#5i+?fZO1!tN'!#5i~!#5i~!#5[~!#5[B!#5G~!#5G3;!|h$!#5G~!#5G~!#5G~!#5G~!#5GQ\!#5G$\!}c%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3<fS!#5G+@f[O1!tE'!#5G~!#5Gs!#59~!#59'!#4}~!#4}3<!|F$!#4}~!#4}~!#4}~!#4}~!#4}Q]!#4}$]!}A%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3=fT!#pm+Bf\O1!t<'!#4}~!#4}e!#4os!#4[~!#4[3=!{|$!#4[~!#4[~!#4[~!#4[~!#4[Q^!#4[$^!|w%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3>fU!#BZ+Af]O1!t3'!#4[~!#4[W!#4M_!#49~!#493>!{Z$!#49~!#49~!#49~!#49~!#49Q_!#49$_!|U%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3?fV!#49+Bf^O1!t&'!#49~!#49I!#4'K!#3o~!#3o3?!{8$!#3o~!#3o~!#3o~!#3o~!#3oQ`!#3o$`!|3%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3@fW!#N_+>f_O1!sy'!#3o'j!#3o0j!#3o4j!#3o4j!#3o4j!#3o4j!#3o/j!#3a9!#3M~!#3M3@!zn$!#3M~!#3M~!#3M~!#3M~!#3MQa!#3M$a!{i%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3AfX!#3M%j!#48%!sp'!#3M'!|''!#3R-!s:%!#3W4!s>&!#3\3!s>0m!s>:k!s>5!#3]7!#3I{A!zj$!#3I~!#3I~!#3I~!#3I~!#3IQb!#3I$b!{e%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3BfY!#3I%!{j&!#40$!sl'!#3N~!#3N3!#36s!~z+B!zC$!~z~!~z~!~z~!~z~!~zVc!~z%c!{>%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3CfZ!~z2Efb!s,%c!~z{!~b`!~N+C!yo$!~N~!~N~!~N~!~N~!~NVd!~N%d!zj%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3Df[!~N2!~{$!sZ'!~N`!~6L!}z+D!yC$!}z~!}z~!}z~!}z~!}zVe!}z%e!z>%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%S3Ef\!}z2!~F$!sQ'!}z+q!}u1qf0!}X8!}D+E!xe$!}D~!}D~!}D~!}D~!}DVf!}D%f!y`%8!s/'6!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!sJ':!s8'3!s/'4!sA';!s/'<!sA'5!s/'!u&'27!s/'!uE'29!s/'!t$+!sn'2!sn'1@!s8'=!s/'>!s/'?!s/'!sJ'1B!s8'!vY'2!s8'1!s\+C!s/'D!s/'E!s/'F!s/'G!s/'H!s/%f]!}A&q!}W&!s@'3!s<,f!s<%g!s<+!}m,g!s,%h!sA4Ffh!s,%i!sA4Efi!s,%j!sA4Df!s,&k!sA+jQ2CfkO1Q2Cfl!s<+5Q1>flO1Q1>fm!s<-2BfmO1Q2Bfn!s</AfnO1Q2Afo!sh/BfoO1Q1Bfp!sR/@fpO1Q2@fq!s</?fqO1Q2?fr!s</>frO1Q2>fs!s</=fsO1Q2=ft!t</@ftO1Q1@fu!sR/<fuO1Q2<fv!s</;fvO1Q2;fw!s</:fwO1Q2:fx!s</9fxO1Q29fy!s</8fyO1Q28fz!s</7fzO1Q27f{!s</6f{O1Q26f|!s</5f|O1Q25f}!u</<f}O1Q1<f~!s</;f~O1Q1;p+01@!sk/4!s8&!s0&A!sB/3!s8&!s0&B!sw/:!s8&!s0&C!s^/2!s8&!s0&D!sB/1!s8&!s0&E!sB/0!s8&!s0&F!t>/~!s8&!s0&G!sB/}!s8&!s0&H!sB/|!s8&!s0&I!sB/{!s8&!s0&J!sB/z!s8&!s0&K!sB/y!s8&!s0&L!sB/x!s8&!s0&M!sB/w!s8&!s0&N!sB/v!s8&!s0&O!sB/u!s8&!s0&P!sB/6!s8&!s0&Q!sB/8!s8&!s0&R!sB/A!s8&!s0&S!sB/t!s8&!s0&TO1O3g01baS3F!sJ'@!s@&!s0&!%l5$!1EF+A!sE+A!sE+S3G!sH-8!sH+8!sH-H!sH-6!sH+6!sH-I!sH->!sH+>!sH-J!sH-;!sH+;!sH-!1UV%Q1B!sE+B!sE-LO2S3MO2S3NO2S3OO2S3PO2fNQ3FQ3GQ3Pf1!s1$HQ3Of2!s1$IQ3Nf3!s1$JQ3MfV!s1$KQ3LfDfSO4!s$,pB0000!s+~!s+~!s+uf0O1i271HpB2127f0O1!s0~!s0~!s0~!s0~!s0ki282_HpB0128i291C!s1$9f1f0O2n2111000010!#J7$!xl%!sQ$:2DR!s2$:!sR'00!sR87i2;1t!s1$;i2<1!1T'$<o").
Qed.

(** the live part of prev the 1.4 copy moves: at most w_size entries *)
Lemma dcu_prev_n_range : forall s, 0 <= ds_w_size s -> 0 <= Api14.dcopy14_prev_n s <= ds_w_size s.
Proof.
  intros s W0. unfold Api14.dcopy14_prev_n. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [lia|].
  apply orb_false_iff in E as [_ E]. apply Z.ltb_ge in E.
  pose proof (ZIface.wrap32_range (ds_strstart s - ds_insert s)) as R. lia.
Qed.

(* ===================================================================== *)
(** ** The assembly (zlib 1.4) *)

Section Main.
  Context {rc : runConstT}.
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.
  Hypothesis ZFR : zfree_hook_raw.
  (** the copy's rows over the 1.4 model copy (s2's,            's                hypotheses of the walk until they
      exist): the model's copy (oracles G0) and the twin's (oracles the grants' bytes) are DEQs, and the copy keeps
      the source's RDI facts.             's                both take DeflPend.PH s1 as a NAMED premise until s2's
      flip puts it into the twin relation; the seven ranges are DeflPend.DREL_dcpy14's premises, in its order. *)
  Hypothesis DEQ_DC14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb', ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1 ->
    0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
    0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
    0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
    ZdDeqU.DEQs (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
  Hypothesis RDI_DC14 : forall ds z b0 bw bp bh bb gw gp gb, ZdRdiDefU.dsk_rdi ds z -> DeflPend.PH ds ->
    0 < ds_w_size ds -> 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 -> 0 <= ds_high_water ds <= 2 * ds_w_size ds ->
    0 <= ds_pending_out ds -> ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds ->
    0 <= ds_lit_bufsize ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
    ZdRdiDefU.dsk_rdi (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) z.
  (** where copy_ok gets PH of the source's model state: the twin relation, once s2's flip lands (its second conjunct
      becomes ZdHzNewP.HZ14, which contains PH). Until then a hypothesis, the flip's row. *)
  Hypothesis PH_DEQ : forall s1 s2, ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1.

  Theorem copy_ok : ZdStmt2DP.deflateCopy_stmtP ZdRepP.srep_def.
  Proof using DEQ_DC14 PH_DEQ RDI_DC14 ZAD ZAG ZFR.
    unfold ZdStmt2DP.deflateCopy_stmtP.
    intros d st LB LBL m HA ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab
      pv pd errv z ds pdj HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRD PDC PD8 PD0 PDR
      PDI PDAB PVB PDX.
    unfold ZdStmtDP.ZD_STACK_P, ZdStmtDP.ZD_TICKS, ZdStmtDP.ZSTRM_SIZE in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (proj1 ST) as LO0.
    (* the             twin dt at S, pointers p *)
    pose proof SRD as SRD0.
    destruct SRD as (dt & DQ & (S & p & gh & SA) & R4 & LG & SY & RDs).
    pose proof LG as (CHK & _).
    destruct (deq_core ds dt DQ) as (Est & Ews & Ehs & Elb & Egz & Ewr).
    (* the model's run *)
    unfold zliftD. apply implM_getD'.
    rewrite (ZdCopyModelP.dcopy14_run G0 ds (d_alloc_n d) (d_sched32 d) (d_cfg d) CHK).
    cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitLibP.di_log_cons.
    apply implMD_bind_cps.
    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
    (* the source as the walks read it: its struct, z_stream and arrays; where each lies *)
    destruct (ZdCopySrcP.src_dc _ _ _ _ _ _ _ _ _ SA)
      as (b1 & b2 & b3 & b4 & b5 & b6 & b6a & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & SC).
    set (cs := ZdCopySrcP.dc_src dt p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14) in *.
    pose proof SA as (ZSv & PSTRM & S0 & S8 & SH & GZ & SCAL & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB' & BLK & WR & AP & INV).
    pose proof ZSv as ZSv'. unfold ZRepP.zsrep, ZRepP.zsrep_hz in ZSv'.
    destruct ZSv' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    destruct (ZdInitLibP.pv_heap st (LB ++ LBL) m pv 112 HP PVB ltac:(lia)) as (NHXv & PVA & PVI).
    pose proof WR as (_ & _ & _ & _ & _ & WPV). rewrite PSTRM in WPV.
    destruct (ZdCopySrcP.src_zs m pv S z ZSv WPV PVI) as (z0 & z1 & ZV).
    destruct (ZdCopySrcP.src_arrs _ _ _ _ _ _ _ _ _ SA) as (wsrc & psrc & hsrc & bsrc & WS & PS & HS & BS).
    destruct BLK as (GS & GW & GP & GH & GB & BOUT).
    destruct (grant_blk d LB LBL _ _ _ GS) as (bS & IbS & BS1 & BS2).
    destruct (ZdInitLibP.pv_heap st (LB ++ LBL) m S DS6p.ds6p_SIZE HP (ex_intro _ bS (conj IbS (conj BS1 BS2)))
                ltac:(unfold DS6p.ds6p_SIZE; lia)) as (NHXs & SA0 & SI).
    unfold DS6p.ds6p_SIZE in *.
    (* dest: in a heap block or the caller's frame (r11: outside the image) *)
    assert (PDB : (exists b, In b (LB ++ LBL) /\ blk_addr b <= pd /\ pd + 112 <= blk_addr b + blk_size b)
                  \/ (bv_unsigned sp <= pd /\ pd + 112 <= ab)).
    { destruct PDR as [H|[H|H]]; [right; lia| exfalso| left; exact H]. clear - H PDI. lia. }
    destruct (ZdInitLibP.pv_place st (LB ++ LBL) m pd 112 (bv_unsigned sp) ab HP ltac:(lia) ltac:(lia) ltac:(lia) PDB)
      as (NHXd & PDA & PDI' & PDAB').
    match type of PDA with ?T => change (id T) in PDA end.
    (* dest apart from the source's z_stream *)
    assert (PDV : pd + 112 <= pv \/ pv + 112 <= pd).
    { destruct (Z_lt_le_dec pd pv) as [L1|L1]; [left|right].
      - destruct (Z_lt_le_dec (pd + 112) (pv + 1)) as [L2|L2]; [lia| exfalso].
        destruct (PDX pv ltac:(lia)) as (X & _). apply X. unfold fp_strm. replace (Z.of_N SIZEOF_z_stream) with 112 by reflexivity. lia.
      - destruct (Z_lt_le_dec pd (pv + 112)) as [L2|L2]; [exfalso| lia].
        destruct (PDX pd ltac:(lia)) as (X & _). apply X. unfold fp_strm. replace (Z.of_N SIZEOF_z_stream) with 112 by reflexivity. lia. }
    (* the source struct's strm and status cells *)
    pose proof (ZdInitLibP.sub_C8 m S 5968 _ 0 (DSLayout.p_strm p) SC (ZdCopyRepP.dc_cells_sizeZ cs) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia)) as C00.
    rewrite Z.add_0_r, PSTRM in C00.
    pose proof (ZdInitLibP.sub_C4 m S 5968 _ 8 (ds_status dt) SC (ZdCopyRepP.dc_cells_sizeZ cs) eq_refl
                  ltac:(lia) ltac:(lia) ltac:(lia)) as C08.
    assert (SOK : ZdRawU.dstatus_ok (ds_status dt)) by (rewrite Est; apply ZdModelU.deflateStateCheck_false; exact CHK).

    (* the source's cells as one fact, and where its six ranges lie: each in a heap block, each apart from dest *)
    assert (SRC0 : srcf m pv S cs z0 z1 (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt) wsrc psrc hsrc bsrc)
      by exact (conj SC (conj ZV (conj WS (conj PS (conj HS BS))))).
    assert (DBK : LibInvD.def_blks dt = LibInvD.def_blks ds) by exact (ZdTwinU.DEQs_def_blks _ _ DQ).
    assert (SZP : 0 < ds_w_size dt /\ 0 < ds_hash_size dt /\ 0 < ds_lit_bufsize dt).
    { unfold ZdRepP.dsizesP in DSZ. destruct DSZ as (DZ1 & DZ2 & DZ3 & _ & DZ5 & _ & _ & DZ8 & _).
      rewrite DZ3, DZ5, DZ8. split; [|split]; apply Z.pow_pos_nonneg; lia. }
    assert (SRCI : Forall (fun iv => (exists b, In b (LB ++ LBL) /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                                     /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ 0 < snd iv)
                   (srcf_ivls pv S cs (ds_w_size dt) (ds_hash_size dt) (ds_lit_bufsize dt))).
    { unfold ZdRepP.dsizesP in DSZ.
      destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
      unfold srcf_ivls. cbn [cs ZdCopySrcP.dc_src ZdCopyRawP.c_win ZdCopyRawP.c_prv ZdCopyRawP.c_hd ZdCopyRawP.c_pb].
      assert (FPX : forall R k, 0 < k -> (forall x, R <= x < R + k -> fp_strm pv x \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) x) ->
                      pd + 112 <= R \/ R + k <= pd)
        by (intros R k K0 IN; exact (pd_apart_fp pd pv _ _ R k PDX IN K0)).
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      - split; [exists bS; split; [exact IbS| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply grant_fp; [exact GS| rewrite <- DBK; apply ZdLawsP.in_def_self| lia].
      - split; [exact PVB|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. left. unfold fp_strm. replace (Z.of_N SIZEOF_z_stream) with 112 by reflexivity. lia.
      - destruct (sgrant_blk d LB LBL _ _ _ GW) as (bw & Ibw & BW1 & BW2).
        split; [exists bw; split; [exact Ibw| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GW| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_win; exact Eb| lia].
      - destruct (sgrant_blk d LB LBL _ _ _ GP) as (bp & Ibp & BP1 & BP2).
        split; [exists bp; split; [exact Ibp| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GP| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_prev; exact Eb| lia].
      - destruct (sgrant_blk d LB LBL _ _ _ GH) as (bh & Ibh & BH1 & BH2).
        split; [exists bh; split; [exact Ibh| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GH| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_head; exact Eb| lia].
      - destruct (sgrant_blk d LB LBL _ _ _ GB) as (bb & Ibb & BB1 & BB2).
        split; [exists bb; split; [exact Ibb| lia]|]. split; [| lia].
        apply FPX; [lia|]. intros x Hx. right. eapply sgrant_fp; [exact GB| intros b Eb; rewrite <- DBK; apply ZdLawsP.in_def_pend; exact Eb| lia]. }
    (* zlib 1.4: the entry, the check, on to the state's zalloc; dest is not touched (D35 dc_seg0) *)
    apply implM_prefix'.
    eapply (ZdCopyRawP.dc_seg0 _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv pd S (ds_status dt) AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z0 z1);
      [exact MI| exact ST| lia| exact PV0| exact PVH| exact PV8| exact PD0| lia| exact S0| exact SH| exact S8| lia| lia
      | exact ZV| lia| lia| lia| exact C00| exact C08| exact SOK| ].
    intros m1 j a4' a5' a6' MI1 ST1 FR1 MU1 WM1.
    zstep.
    apply evt_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; lia).
    destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m m1 d errv ab _ HP ALLOCINJ ERR AUX MU1 WM1) as (AEF1 & ERR1 & AUX1 & HP1).
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (RP1 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m1).
    { eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU1| exact WM1| | exact ATL| lia].
      constructor; [right; cbn [fst snd]; split; lia| constructor]. }
    assert (PDC1 : rw_cells psegs m1 pd [CB 112 pdj]).
    { eapply rw_cells_transport; [exact PDC| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
      unfold id in PDA. lia. }
    (* the state's zalloc *)
    eapply (ZdInitHookP.di_za ZAD ZAG) with (d := d) (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv).
    { unfold hook_preR. rewrite USP.
      split; [exact HP1|]. split; [exact AEF1|]. split; [exact ERR1|]. split; [exact AUX1|]. split; [exact MI1|].
      split; [replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia; exact ST1|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
      split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
      split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [lia|]. exact CFG. }
    { reflexivity. }
    { lia. }
    { lia. }
    { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
    - (* the state is refused: dest->state = NULL, Z_MEM_ERROR, nothing granted *)
      intros B0 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 FRM2 HP2 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbn [replayD]. rewrite USP in RP2, ST2.
      rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0xcc)%Z))) by lia.
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdCopyRawP.dc_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
      assert (PDC2 : rw_cells psegs m2 pd [CB 112 pdj]).
      { eapply rpres_rw_cells; [exact RP2| exact PDC1| |].
        - cbn [cells_size csize]. destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; split; [exact Hb| lia]| left; lia].
        - cbn [cells_size csize]. intros a Ha. apply NHXd. lia. }
      destruct (rw_C8_of_wviewP_s7 m2 (pd + 56) ltac:(lia) ltac:(lia) ltac:(unfold id in PDI'; lia)) as (dst & DST).
      { intros a Ha. destruct PDC2 as (_ & (_ & _ & WV)). replace a with (pd + (a - pd)) by lia. apply WV.
        cbn [cells_size csize]. lia. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (ZdCopyRawP.dc_seg1_null m2 FRa fca) with (sp := sp) (lo := lo) (pd := pd) (dst := dst) (j := j);
          [exact MI2| replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) in ST2 by lia; exact ST2| lia| exact FR2
          | exact PD0| lia| exact PD8| unfold id in PDA; lia| exact DST]. }
      intros ms3 (m3 & E3 & MI3 & ST3 & DC3 & MU3 & WM3). subst ms3. apply evt_done.
      destruct (ZdInitLibP.keep_lib st (LB ++ LBL) m2 m3 (dd_tick d) errv ab _ HP2 AEF2 ERR2 AUX2 MU3 WM3)
        as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [| constructor].
        destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
          [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]. }
      apply implMD_ret. apply evt_done. unfold Q. cbv beta. cbn [fst snd].
      apply implM_modify_ret'. apply evt_done.
      unfold ZdCopyModelP.dc_res14. rewrite B0. cbv beta iota zeta.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM2|].
      split; [vm_compute; split; congruence|].
      split; [apply sd_alloc_n_selfx|].
      split; [rewrite d_alloc_n_sd; unfold ZdInitModelP.tk1; rewrite m32_small by lia; lia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HP3|].
      split; [reflexivity|].
      split; [exact AEF3|].
      split; [exact MI3|]. split; [exact ST3|]. split; [exact ERR3|]. split; [exact AUX3|].
      assert (RPT : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m3).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_trans; [eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]|].
        eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP2| exact MU3| exact WM3| | exact ATL| lia].
        constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia
                     | constructor]. }
      split; [exact RPT|].
      split; [eapply (src_keep st m m3 d LB LBL HA pv z ds (bv_unsigned sp) pd [] []);
              [exact SRD0| exact HP| exact RPT| exact PDX| exact PVB| intros b _; reflexivity]|].
      split; [intros E; vm_compute in E; discriminate E|]. split; reflexivity.
    - (* the state is granted *)
      intros B0 q0 st2 t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a FRa fca m2 errv2 A0 body0
        FRM2 HP2 SO2 HDR0 BODY0 AEF2 MI2 ST2 ERR2 AUX2 RP2.
      rewrite B0. cbv iota. unfold ZdInitLibP.di_rest. cbn [app].
      rewrite USP in RP2, ST2.
      rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0xcc)%Z))) by lia.
      unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in *.
      remember (A0 + 32) as NS eqn:ENS.
      pose proof (RPI.RHEAP_block_range_proof _ _ _ (q0, A0, req_fa 1 5968) HP2 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA3, RA4, RA5.
      match type of RA5 with ?T => change (id T) in RA5 end.
      (* the sizes the copy reads, from the twin (dsizesP) *)
      unfold ZdRepP.dsizesP in DSZ.
      destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
      assert (WSR : 512 <= ds_w_size dt <= 32768)
        by (rewrite DZ3; split; [change 512 with (2 ^ 9)| change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia).
      assert (HSR : 256 <= ds_hash_size dt <= 65536)
        by (rewrite DZ5; split; [change 256 with (2 ^ 8)| change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia).
      assert (LBR : 128 <= ds_lit_bufsize dt <= 32768)
        by (rewrite DZ8; split; [change 128 with (2 ^ 7)| change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia).
      assert (W32 : forall x, 0 <= x < 2^32 -> wrap32 x = x)
        by (intros x Hx; unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia;
            apply Z.mod_small; lia).
      rewrite <- Ews, <- Ehs, <- Elb, !W32 by lia.
      set (WSZ := ds_w_size dt) in *. set (HSZ := ds_hash_size dt) in *. set (LBZ := ds_lit_bufsize dt) in *.
      set (n := d_alloc_n d) in *.
      set (BIT := allocinj_bit (d_sched32 d) (sched_ext (d_cfg d))) in *.
      set (d1 := ZdInitHookP.d_grant d n q0 (req_fa 1 5968)).
      match goal with |- context [replayD raw_malloc raw_free (_ :: _ :: _ :: _ :: ?T) _] => set (TLG := T) end.
      (* the new block apart from every old client range *)
      assert (FNS : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A0 + (32 + 1 * 5968) <= R \/ R + k <= A0)
        by (intros R k HR K0; eapply fresh_apart; [exact HP2| exact HR| exact K0| lia]).
      (* the source's cells, dest and the frame across the frame stores and the state's hook *)
      assert (SRC1 : srcf m1 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { eapply srcf_tr; [exact SRC0| exact MU1| exact WM1| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & PA' & K0). cbn [fst snd] in *.
        pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        cbn [disjoint_from]. lia. }
      assert (SRC2 : srcf m2 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { eapply srcf_rp; [exact SRC1| exact RP2| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & PA' & K0). cbn [fst snd] in *.
        pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        split; [right; right; exists b; split; [exact Hb| lia]|].
        (*           (    (3), mirrors ZdCopyU): the address facts only; the plain lia stays as the fallback *)
        intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX.
        first [ solve [ clear - Ha HX B1 B2 Q1 Q2 Q3 Q4 Q5; lia ] | lia ]. }
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rpres_rw_cells; [exact RP2| exact FR1| left; lia|].
        unfold ZdCopyRawP.dc_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
      assert (PDC2 : rw_cells psegs m2 pd [CB 112 pdj]).
      { eapply rpres_rw_cells; [exact RP2| exact PDC1| |].
        - cbn [cells_size csize]. destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
            [right; right; exists b; split; [exact Hb| lia]| left; lia].
        - cbn [cells_size csize]. intros a Ha. apply NHXd. lia. }
      assert (RP2' : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m2).
      { eapply rpres_trans; [exact RP1|].
        eapply rpres_weaken; [exact RP2| lia| auto| intros a Xa; right; exact Xa]. }
      pose proof SRC2 as (SC2 & ZV2 & _ & _ & _ & _).
      try rewrite <- ENS in BODY0.
      clear FR1 PDC1 RP2 SRC1.
      (* + 0xcc .. + 0x10c: s0 = ds, memcpy(ds, ss, 5968), the window's zalloc arguments (D35 dc_seg1) *)
      apply implM_prefix'.
      (*           (    gate, mirrors ZdCopyU): the eapply alone, then each of its side goals as its own sentence, in the same
         order *)
      eapply (ZdCopyRawP.dc_seg1 _ m2 FRa fca) with (pv := pv) (pd := pd) (S := S) (NS := NS)
        (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1) (body := body0) (c := cs).
      { exact MI2. } { exact PV0. } { exact PVH. } { exact S0. } { exact SH. }
      { lia. }
      { lia. }
      { rewrite ENS; Z.div_mod_to_equations; lia. }
      { pose proof SRCI as SIQ. unfold srcf_ivls in SIQ. apply Forall_cons_iff in SIQ. destruct SIQ as (_ & SIQ).
        apply Forall_cons_iff in SIQ. destruct SIQ as ((PVB' & _ & _) & _). cbn [fst snd] in PVB'.
        destruct (FNS pv 112 ltac:(right; right; exact PVB') ltac:(lia)) as [X|X]; [right| left]; lia. }
      { destruct (FNS S 5968 ltac:(right; right; exists bS; split; [exact IbS| lia]) ltac:(lia)) as [X|X]; [right| left]; lia. }
      { exact ZV2. }
      { lia. }
      { lia. }
      { exact SC2. }
      { cbn [cs ZdCopySrcP.dc_src ZdCopyRawP.c_ws]; lia. }
      { exact BODY0. }
      intros m3 t0b t1b t2b a4b a5b a6b a7b t3b t4b t5b t6b MI3 ZV3 SC3 NC3 MU3 WM3.
      zstep.
      apply evt_done.
      (* the library's state and the client bytes across seg1's stores (the new struct only) *)
      destruct (ZdInitLibP.keep_lib st2 ((q0, A0, req_fa 1 5968) :: LB ++ LBL) m2 m3 (dd_tick d) errv2 ab _ HP2 AEF2 ERR2 AUX2
                  MU3 WM3) as (AEF3 & ERR3 & AUX3 & HP3).
      { constructor; [|constructor].
        right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
        split; [left; reflexivity| lia]. }
      assert (RP3 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m3).
      { eapply rpres_trans; [exact RP2'|].
        eapply (ZdInitLibP.rpres_fresh st2 [(q0, A0, req_fa 1 5968)] (LB ++ LBL) m2 m3 (bv_unsigned sp) lo);
          [exact HP2| exact MU3| exact WM3| exact ATL| lia|].
        constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                      split; [left; reflexivity| lia]| constructor]. }
      assert (SRC3 : srcf m3 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { eapply srcf_tr; [exact SRC2| exact MU3| exact WM3| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & PA' & K0). cbn [fst snd] in *.
        destruct (FNS R k ltac:(right; right; exists b; split; [exact Hb| lia]) ltac:(lia)) as [X|X];
          cbn [disjoint_from]; lia. }
      assert (PDNS : pd + 112 <= NS \/ NS + 5968 <= pd) by (destruct (FNS pd 112 PDR ltac:(lia)) as [X|X]; [right| left]; lia).
      assert (FR3 : rw_cells psegs m3 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
      { eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3|]. unfold ZdCopyRawP.dc_frame. simpl_sizes.
        cbn [disjoint_from]. lia. }
      assert (PDC3 : rw_cells psegs m3 pd [CB 112 pdj]).
      { eapply rw_cells_transport; [exact PDC2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize]. lia. }
      assert (ST3 : stk psegs m3 lo (bv_unsigned sp - 80))
        by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; lia]).
      clear MU3 WM3 HP2 AEF2 ERR2 AUX2 RP2' FR2 PDC2 SRC2 SC2 ZV2 ZV3 SC3 PDV PDI PVI SI ST2.
      match type of PDI' with ?T => change (id T) in PDI' end.
      (* the source's six ranges: heap blocks of LB ++ LBL, apart from hook_X *)
      assert (SRCH : Forall (fun iv => (exists b, In b (LB ++ LBL) /\ blk_addr b <= fst iv /\ fst iv + snd iv <= blk_addr b + blk_size b)
                                      /\ forall a, fst iv <= a < fst iv + snd iv -> ~ HookP.hook_X a)
                       (srcf_ivls pv S cs WSZ HSZ LBZ)).
      { eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & _ & K0). cbn [fst snd] in *.
        split; [exists b; split; [exact Hb| lia]|].
        pose proof (RPI.RHEAP_block_range_proof _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5).
        intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
      (* across a zalloc hook: the frame, dest's raw bytes, the copy's struct, the source's cells *)
      assert (HKC : forall L (mA mB : mem) c, (forall b, In b ((q0, A0, req_fa 1 5968) :: LB ++ LBL) -> In b L) ->
                rpres L (bv_unsigned sp - 80) HookP.hook_X mA mB ->
                rw_cells psegs mA (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
                rw_cells psegs mA pd [CB 112 pdj] ->
                rw_cells psegs mA NS (ZdCopyRawP.dc_cells c) -> srcf mA pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
                rw_cells psegs mB (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)
                /\ rw_cells psegs mB pd [CB 112 pdj]
                /\ rw_cells psegs mB NS (ZdCopyRawP.dc_cells c) /\ srcf mB pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { intros L mA mB c INC RP FRA PDA' NCA SRA.
        split.
        { eapply rpres_rw_cells; [exact RP| exact FRA| left; lia|].
          unfold ZdCopyRawP.dc_frame. simpl_sizes. intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. lia. }
        split.
        { eapply rpres_rw_cells; [exact RP| exact PDA'| |]; cbn [cells_size csize].
          - destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; right; exists b; split; [apply INC; right; exact Hb| lia]| left; lia].
          - intros a Ha. apply NHXd. lia. }
        split.
        { eapply rpres_rw_cells; [exact RP| exact NCA| |]; rewrite ZdCopyRepP.dc_cells_sizeZ.
          - right; right. exists (q0, A0, req_fa 1 5968). cbn [blk_addr blk_size fst snd]. unfold req_fa.
            split; [apply INC; left; reflexivity| lia].
          - intros a Ha HX. apply ZdInitLibP.hook_X_img' in HX. unfold id in RA5. lia. }
        eapply srcf_hk; [exact SRA| exact RP| intros b Hb; apply INC; right; exact Hb| lia| lia| lia| exact SRCH]. }
      (* across a store into the copy's struct (segments 2 - 5): the stack, the frame, dest, the source's cells *)
      assert (SGC : forall mA mB : mem, munch [(NS, NS + 5968)] mA mB -> wmono psegs mA mB ->
                stk psegs mA lo (bv_unsigned sp - 80) ->
                rw_cells psegs mA (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
                rw_cells psegs mA pd [CB 112 pdj] ->
                srcf mA pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
                stk psegs mB lo (bv_unsigned sp - 80)
                /\ rw_cells psegs mB (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)
                /\ rw_cells psegs mB pd [CB 112 pdj]
                /\ srcf mB pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc).
      { intros mA mB MU WM STA FRA PDA' SRA.
        split; [eapply stk_transport_disjoint; [exact STA| exact MU| exact WM| cbn [disjoint_from]; lia]|].
        split.
        { eapply rw_cells_transport; [exact FRA| exact MU| exact WM|]. unfold ZdCopyRawP.dc_frame. simpl_sizes.
          cbn [disjoint_from]. lia. }
        split.
        { eapply rw_cells_transport; [exact PDA'| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]. lia. }
        eapply srcf_tr; [exact SRA| exact MU| exact WM| lia| lia| lia|].
        eapply Forall_impl; [| exact SRCI]. intros [R k] ((b & Hb & B1 & B2) & _ & K0). cbn [fst snd] in *.
        destruct (FNS R k ltac:(right; right; exists b; split; [exact Hb| lia]) ltac:(lia)) as [X|X];
          cbn [disjoint_from]; lia. }

      assert (PVNS : pv + 112 <= NS \/ NS + 5968 <= pv).
      { pose proof SRCI as SIQ. unfold srcf_ivls in SIQ. apply Forall_cons_iff in SIQ. destruct SIQ as (_ & SIQ).
        apply Forall_cons_iff in SIQ. destruct SIQ as ((PVB' & _ & _) & _). cbn [fst snd] in PVB'.
        destruct (FNS pv 112 ltac:(right; right; exact PVB') ltac:(lia)) as [X|X]; [right| left]; lia. }
      (* after the pending_buf's zalloc (+ 0x164): a NULL among the four, or the copy *)
      assert (AFTER_B : forall (ow op oh ob : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh -> BIT (ZdInitModelP.tk4 n) = ZdInitLibP.isnone ob ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ob (req_fa LBZ 4) ++ ZdInitLibP.oblkI oh (req_fa HSZ 2) ++ ZdInitLibP.oblkI op (req_fa WSZ 2)
                    ++ ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d))))) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pd [CB 112 pdj] ->
         rw_cells psegs m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))
                                                     (ZdInitLibP.oval op)) (ZdInitLibP.oval oh))) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HSZ * 2)) -> ZdInitLibP.obody m5 ob (Z.to_nat (LBZ * 4)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         implM psegs (replayD raw_malloc raw_free TLG
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))
                           (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))
                           (ZdInitModelP.tk4 n) ob (req_fa LBZ 4))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x158))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ob))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x158))) fc5 None m5 (seg_rom psegs))).

      { intros ow op oh ob st5 m5 errv5 FR5 fc5 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH BB FRM5 HP5 SO5 AEF5 MI5 ST5 ERR5 AUX5 FRa5 PD5 NC5 SRC5 OBW5 OBP5 OBH5 OBB5 RP5.
        clear HKC.
        (* the facts of the earlier stages this decision never reads: out of every lia's context (zify scans them all) *)
        try clear SC. try clear ZSv. try clear ZV. try clear WS. try clear PS. try clear HS. try clear BS.
        try clear SRC0. try clear SRC3. try clear C00. try clear C08. try clear PDC. try clear SCAL. try clear ARR.
        try clear TL. try clear DB. try clear WA. try clear PA. try clear HA'. try clear PB'. try clear BOUT. try clear WR.
        try clear AP. try clear GZ. try clear SOK. try clear NHXv. try clear NHXs. try clear WPV. try clear PV8.
        try clear PSTRM. try clear S8. try clear W32. try clear Ews. try clear Ehs. try clear Elb. try clear Egz.
        try clear Ewr. try clear RAE. try clear PDR. try clear FNS. try clear SRCH.
        try clear LO0. try clear BS1. try clear BS2. try clear SA0. try clear PVA.
        try clear MI1. try clear ST1. try clear MU1. try clear WM1. try clear AEF1. try clear ERR1. try clear AUX1. try clear HP1.
        try clear RP1. try clear MI2. try clear ST2. try clear SO2. try clear HDR0. try clear BODY0. try clear FRM2.
        try clear FR3. try clear PDC3. try clear NC3. try clear MI3. try clear ST3. try clear AEF3. try clear ERR3. try clear AUX3.
        try clear HP3. try clear RP3. try clear ALLOCINJ. try clear ERR. try clear AUX. try clear MI. try clear ST. try clear FRM.
        try clear SP16.
        (* the ticks; the four arrays' outcomes (denied: pointer 0; granted: a block of the list) *)
        assert (B0n : BIT n = false) by exact B0.
        assert (TK1 : ZdInitModelP.tk1 n = n + 1) by (unfold ZdInitModelP.tk1; apply m32_small; lia).
        assert (TK2 : ZdInitModelP.tk2 n = n + 2) by (unfold ZdInitModelP.tk2; rewrite TK1, m32_small by lia; try lia).
        assert (TK3 : ZdInitModelP.tk3 n = n + 3) by (unfold ZdInitModelP.tk3; rewrite TK2, m32_small by lia; try lia).
        assert (TK4 : ZdInitModelP.tk4 n = n + 4) by (unfold ZdInitModelP.tk4; rewrite TK3, m32_small by lia; try lia).
        assert (TK5 : ZdInitModelP.tk5 n = n + 5) by (unfold ZdInitModelP.tk5; rewrite TK4, m32_small by lia; try lia).
        assert (ED5 : ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))
                        (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))
                        (ZdInitModelP.tk4 n) ob (req_fa LBZ 4)
                      = sd_blocks d (ZdInitFailP.onb ob (n + 4) (req_fa LBZ 4) ++ ZdInitFailP.onb oh (n + 3) (req_fa HSZ 2)
                                     ++ ZdInitFailP.onb op (n + 2) (req_fa WSZ 2) ++ ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2)
                                     ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)).
        { unfold d1, ZdInitHookP.d_grant. rewrite !ZdInitFailP.dgo_sd, TK1, TK2, TK3, TK4. rewrite <- ?app_assoc. reflexivity. }
        rewrite ED5.
        assert (COW : (ZdInitLibP.isnone ow = true /\ ZdInitLibP.oval ow = 0)
                     \/ (ZdInitLibP.isnone ow = false /\ HOOK_HDR < ZdInitLibP.oval ow
                         /\ ZdInitLibP.oval ow - HOOK_HDR + req_fa WSZ 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst ow.
          apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        assert (COP : (ZdInitLibP.isnone op = true /\ ZdInitLibP.oval op = 0)
                     \/ (ZdInitLibP.isnone op = false /\ HOOK_HDR < ZdInitLibP.oval op
                         /\ ZdInitLibP.oval op - HOOK_HDR + req_fa WSZ 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst op.
          apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        assert (COH : (ZdInitLibP.isnone oh = true /\ ZdInitLibP.oval oh = 0)
                     \/ (ZdInitLibP.isnone oh = false /\ HOOK_HDR < ZdInitLibP.oval oh
                         /\ ZdInitLibP.oval oh - HOOK_HDR + req_fa HSZ 2 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst oh.
          apply in_or_app; right; apply in_or_app; left; left; reflexivity. }
        assert (COB : (ZdInitLibP.isnone ob = true /\ ZdInitLibP.oval ob = 0)
                     \/ (ZdInitLibP.isnone ob = false /\ HOOK_HDR < ZdInitLibP.oval ob
                         /\ ZdInitLibP.oval ob - HOOK_HDR + req_fa LBZ 4 <= ATOP)).
        { eapply ZdInitLibP.oval_cases; [exact HP5|]. intros q A b E. subst ob.
          apply in_or_app; left; left; reflexivity. }
        assert (OVB : 0 <= ZdInitLibP.oval ow < 2^47 /\ 0 <= ZdInitLibP.oval op < 2^47 /\ 0 <= ZdInitLibP.oval oh < 2^47
                      /\ 0 <= ZdInitLibP.oval ob < 2^47).
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
          destruct COW as [(_ & W0)|(_ & W1 & W2)], COP as [(_ & P0)|(_ & P1 & P2)], COH as [(_ & H0)|(_ & H1 & H2)],
            COB as [(_ & B0')|(_ & B1 & B2)]; lia. }
        clear COW COP COH COB.
        assert (IO : forall o : option (bptr * Z * list byte), ZdInitLibP.isnone o = true -> ZdInitLibP.oval o = 0)
          by (intros [[[? ?] ?]|] E; [discriminate E| reflexivity]).
        destruct (orb (orb (orb (ZdInitLibP.isnone ow) (ZdInitLibP.isnone op)) (ZdInitLibP.isnone oh))
                   (ZdInitLibP.isnone ob)) eqn:ANY.
        - (* a NULL among the four: the copy frees what was granted (pending_buf, head, prev, window), then itself,
             sets dest->state = NULL and returns Z_MEM_ERROR *)
          assert (NUL : ZdInitLibP.oval ow = 0 \/ ZdInitLibP.oval op = 0 \/ ZdInitLibP.oval oh = 0 \/ ZdInitLibP.oval ob = 0).
          { repeat rewrite orb_true_iff in ANY.
            destruct ANY as [[[E|E]|E]|E]; [left| right; left| right; right; left| right; right; right]; exact (IO _ E). }
          apply implM_prefix'.
          eapply (ZdCopyRawP.dc_seg5_fail _ m5 FR5 fc5) with (NS := NS) (B := ZdInitLibP.oval ob)
            (c := ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))
                    (ZdInitLibP.oval oh));
            [exact MI5| lia| lia| lia
            | cbn [ZdCopyRawP.c_win ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set]; lia
            | cbn [ZdCopyRawP.c_prv ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set]; lia
            | cbn [ZdCopyRawP.c_hd ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set]; lia
            | exact NUL| exact NC5| ].
          intros mF a0x a2x NCF MUF WMF MIF.
          apply evt_done.
          clear NUL.
          set (cF := ZdCopyRawP.dc_pbuf (ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))
                                                             (ZdInitLibP.oval op)) (ZdInitLibP.oval oh)) (ZdInitLibP.oval ob)) in *.
          destruct (SGC m5 mF MUF WMF ST5 FRa5 PD5 SRC5) as (STF & FRF & PDF & SRCF).
          (* the library's state and the client bytes across the failure store (the copy's pending_buf) *)
          destruct (ZdInitLibP.keep_lib st5 _ m5 mF _ errv5 ab _ HP5 AEF5 ERR5 AUX5 MUF WMF) as (AEFF & ERRF & AUXF & HPF).
          { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
            split; [dcu_in_q0| lia]. }
          assert (RPF : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m5 mF).
          { eapply (ZdInitLibP.rpres_fresh st5 (ZdInitLibP.oblkI ob (req_fa LBZ 4) ++ ZdInitLibP.oblkI oh (req_fa HSZ 2)
                      ++ ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ [(q0, A0, req_fa 1 5968)])
                      (LB ++ LBL) m5 mF (bv_unsigned sp) lo);
              [rewrite <- !app_assoc; exact HP5| exact MUF| exact WMF| exact ATL| lia|].
            constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                          split; [dcu_in_q0| lia]| constructor]. }
          destruct (rw_C8_of_wviewP_s7 mF (pd + 56) ltac:(lia) ltac:(lia) ltac:(unfold id in PDI'; lia)) as (dst & DST).
          { intros a Ha. destruct PDF as (_ & (_ & _ & WV)). replace a with (pd + (a - pd)) by lia. apply WV.
            cbn [cells_size csize]. lia. }
          assert (CARF : dcu_carry mF pv S AddrP.f_fa_zalloc_hook 0 NS pd (bv_unsigned sp + -80) z0 z1 cF
                           (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) dst)
            by exact (conj (proj1 (proj2 SRCF)) (conj NCF (conj FRF DST))).
          (* the client ranges the hooks keep: the source's z_stream, the copy, the frame, dest's state field *)
          set (LK := (q0, A0, req_fa 1 5968) :: LB ++ LBL).
          assert (RZ : rclient_range LK (bv_unsigned sp - 80) pv 112).
          { destruct PVB as (b & Hb & B1 & B2). right; right. exists b. split; [right; exact Hb| lia]. }
          assert (RN : rclient_range LK (bv_unsigned sp - 80) NS 5968).
          { right; right. exists (q0, A0, req_fa 1 5968). split; [left; reflexivity|].
            cbn [blk_addr blk_size fst snd]. unfold req_fa. lia. }
          assert (RF : rclient_range LK (bv_unsigned sp - 80) (bv_unsigned sp + -80)
                         (Z.of_nat (cells_size (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)))) by (left; lia).
          assert (RD : rclient_range LK (bv_unsigned sp - 80) (pd + 56) 8).
          { destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [right; exact Hb| lia]| left; lia]. }
          (* the replay's tail: the frees, newest first *)
          unfold TLG, ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY, TK1, TK2, TK3, TK4.
          (* stage 1: pending_buf *)
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPF) as ND0.
          destruct (dcu_stage d ob (n + 4) (req_fa LBZ 4)
                      (ZdInitFailP.onb oh (n + 3) (req_fa HSZ 2) ++ ZdInitFailP.onb op (n + 2) (req_fa WSZ 2)
                       ++ ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2) ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND0) as (pB & AB1 & nB & SL1 & EL1 & ED1).
          eapply (dcu_slot_b ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrP.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pB) (A := AB1) (n := nB);
            [exact HPF| exact ERRF| exact AUXF| exact MIF| rewrite USP; exact STF| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| exact CARF
            | intros b Hb; rewrite EL1; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL1| ].
          intros stb mb rab t0e t1e t2e a0e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e HPb SOb MIb STb ERRb AUXb CARb RPb.
          rewrite EL1 in HPb, RPb. rewrite ED1.
          (* stage 2: head *)
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPb) as ND1.
          destruct (dcu_stage d oh (n + 3) (req_fa HSZ 2)
                      (ZdInitFailP.onb op (n + 2) (req_fa WSZ 2)
                       ++ ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2) ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND1) as (pH & AH1 & nH & SL2 & EL2 & ED2).
          eapply (dcu_slot_h ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrP.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pH) (A := AH1) (n := nH);
            [exact HPb| exact ERRb| exact AUXb| exact MIb| exact STb| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| lia
            | unfold cF; cbn [ZdCopyRawP.c_hd ZdCopyRawP.dc_pbuf ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set];
              lia
            | exact CARb| intros b Hb; rewrite EL2; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL2| ].
          intros sth mh rah t0g t1g t2g a1g a2g a3g a4g a5g a6g a7g t3g t4g t5g t6g HPh SOh MIh STh ERRh AUXh CARh RPh.
          rewrite EL2 in HPh, RPh. rewrite ED2.
          (* stage 3: prev *)
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPh) as ND2.
          destruct (dcu_stage d op (n + 2) (req_fa WSZ 2)
                      (ZdInitFailP.onb ow (n + 1) (req_fa WSZ 2) ++ (Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND2) as (pP & AP1 & nP & SL3 & EL3 & ED3).
          eapply (dcu_slot_p ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrP.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pP) (A := AP1) (n := nP);
            [exact HPh| exact ERRh| exact AUXh| exact MIh| exact STh| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| lia
            | unfold cF; cbn [ZdCopyRawP.c_prv ZdCopyRawP.dc_pbuf ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set];
              lia
            | exact CARh| intros b Hb; rewrite EL3; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL3| ].
          intros stp mp rap t0h t1h t2h a1h a2h a3h a4h a5h a6h a7h t3h t4h t5h t6h HPp SOp MIp STp ERRp AUXp CARp RPp.
          rewrite EL3 in HPp, RPp. rewrite ED3.
          (* stage 4: window *)
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPp) as ND3.
          destruct (dcu_stage d ow (n + 1) (req_fa WSZ 2) ((Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d)
                      _ q0 ND3) as (pW & AW1 & nW & SL4 & EL4 & ED4).
          eapply (dcu_slot_w ZFR) with (LK := LK) (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrP.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (FRA := bv_unsigned sp + -80)
            (z0 := z0) (z1 := z1) (c := cF) (FRc := ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) (dst := dst)
            (p := pW) (A := AW1) (n := nW);
            [exact HPp| exact ERRp| exact AUXp| exact MIp| exact STp| exact ATL
            | rewrite USP; unfold HOOK_STACK_P; lia| rewrite USP; lia| exact AB| exact TP| lia| lia| lia| lia| lia
            | unfold cF; cbn [ZdCopyRawP.c_win ZdCopyRawP.dc_pbuf ZdCopyRawP.dc_hd ZdCopyRawP.dc_prv ZdCopyRawP.dc_win ZdCopyRawP.dc_set];
              lia
            | exact CARp| intros b Hb; rewrite EL4; dcu_in_tail Hb
            | rewrite USP; exact RZ| rewrite USP; exact RN| rewrite USP; exact RF| rewrite USP; exact RD| exact SL4| ].
          intros stw mw ra_w t0i t1i t2i a1i a2i a3i a4i a5i a6i a7i t3i t4i t5i t6i HPw SOw MIw STw ERRw AUXw CARw RPw.
          rewrite EL4 in HPw, RPw. rewrite ED4.
          (* stage 5: the copy itself, then the failure return *)
          pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HPw) as ND4.
          assert (ELS : lb_remove q0 ((q0, A0, req_fa 1 5968) :: LB ++ LBL) = LB ++ LBL) by (apply dcu_lbr_head; exact ND4).
          assert (EDS : sd_blocks (sd_blocks d ((Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d))
                          (blk_remove (Z.to_N n) (d_blocks (sd_blocks d ((Z.to_N n, (q0, req_fa 1 5968)) :: d_blocks d))))
                        = d).
          { rewrite d_blocks_sd, sd_blocks_sd_blocks. cbn [blk_remove]. rewrite N.eqb_refl. apply HookPProof.sd_blocks_id. }
          rewrite USP in STw.
          destruct CARw as (ZVw & _ & FRw & DCw).
          eapply (dcu_slot_s ZFR) with (lo := lo) (ab := ab) (errv := errv5) (pv := pv) (S := S)
            (za := AddrP.f_fa_zalloc_hook) (opq := 0) (NS := NS) (pd := pd) (z0 := z0) (z1 := z1) (j := j)
            (dst := dst) (b0 := Z.to_N n) (pS := q0) (AS := A0) (nS := req_fa 1 5968);
            [exact HPw| exact ERRw| exact AUXw| exact MIw
            | replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact STw| exact ATL
            | unfold HOOK_STACK_P; lia| lia| exact AB| exact TP| lia| lia| lia| exact PD0| lia| exact PD8
            | unfold id in PDA; lia| exact ZVw| exact FRw| exact DCw
            | rewrite ELS; destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)]; [right; right; exists b; split; [exact Hb| lia]| left; lia]
            | rewrite d_blocks_sd; cbn [blk_lookup]; rewrite N.eqb_refl; reflexivity
            | left; reflexivity
            | unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR; lia| ].
          intros sts mS t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f msS HPs SOs ERRs AUXs RPs POST.
          rewrite ELS in HPs, RPs. rewrite EDS.
          destruct POST as (mT & ET & MIT & STT & DCT & MUT & WMT). subst msS.
          (* the     cells across the five hooks, then the library's state across dest->state = NULL *)
          assert (AEFs : allocinj_cells psegs PAEF_BLOCK PAEF_EXT mS (dd_tick (dd_tick (dd_tick (dd_tick (dd_tick d)))))).
          { eapply dcu_allocinj_rp; [exact RPs|]. eapply dcu_allocinj_rp; [exact RPw|]. eapply dcu_allocinj_rp; [exact RPp|].
            eapply dcu_allocinj_rp; [exact RPh|]. eapply dcu_allocinj_rp; [exact RPb|]. exact AEFF. }
          destruct (ZdInitLibP.keep_lib sts (LB ++ LBL) mS mT _ errv5 ab _ HPs AEFs ERRs AUXs MUT WMT)
            as (AEFT & ERRT & AUXT & HPT).
          { constructor; [| constructor].
            destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
              [right; exists b; cbn [fst snd]; split; [exact Hb| lia]| left; cbn [fst snd]; lia]. }
          assert (RPT : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m mT).
          { eapply rpres_trans; [exact RP5|]. eapply rpres_trans; [exact RPF|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPb| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPh| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPp| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPw| rewrite USP; lia| intros b Hb; dcu_in_old Hb| intros a []]|].
            eapply rpres_trans; [eapply rpres_weaken; [exact RPs| lia| intros b Hb; exact Hb| intros a []]|].
            eapply (PSpPres.rpres_of_munch sts (LB ++ LBL) (bv_unsigned sp) lo); [exact HPs| exact MUT| exact WMT| | exact ATL| lia].
            constructor; [left; intros a Ha; cbn [fst snd] in Ha; unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE; left; lia
                         | constructor]. }
          cbn [replayD]. apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdCopyModelP.dc_res14. rewrite B0n. unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB, ANY.
          cbv beta iota zeta.
          do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
          split; [reflexivity|]. split; [exact FRM5|].
          split; [vm_compute; split; congruence|].
          split; [apply sd_alloc_n_selfx|].
          split; [rewrite d_alloc_n_sd, TK5; try unfold ZdStmtDP.ZD_TICKS; lia|].
          split; [intros b []|]. split; [constructor|].
          split; [exact I|].
          split; [cbn [app]; exact HPT|].
          split; [rewrite SOs, SOw, SOp, SOh, SOb; exact SO5|].
          split; [eapply dcu_allocinj_eq; [exact AEFT| reflexivity| reflexivity| reflexivity]|].
          split; [exact MIT|]. split; [exact STT|]. split; [exact ERRT|]. split; [exact AUXT|].
          split; [exact RPT|].
          split; [eapply (src_keep st m mT d LB LBL HA pv z ds (bv_unsigned sp) pd [] []);
                  [exact SRD0| exact HP| exact RPT| exact PDX| exact PVB| intros b _; reflexivity]|].
          split; [intros E; vm_compute in E; discriminate E|]. split; reflexivity.

        - (* all four granted: the copy (my ZdCopyRaw2P.dc_ok: dest's z_stream, the struct, the four arrays), the
             epilogue, the copy's representation over its twin *)
          repeat rewrite orb_false_iff in ANY. destruct ANY as (((IW & IP) & IH) & IB).
          destruct ow as [[[qW Aw] bW]|]; [|discriminate IW].
          destruct op as [[[qP Ap] bP]|]; [|discriminate IP].
          destruct oh as [[[qH Ah] bH]|]; [|discriminate IH].
          destruct ob as [[[qB Ab] bB]|]; [|discriminate IB].
          clear IW IP IH IB IO.
          cbn [ZdInitLibP.isnone ZdInitLibP.oval ZdInitLibP.obody ZdInitLibP.oblkI app] in BW, BP, BH, BB, OBW5, OBP5, OBH5,
            OBB5, OVB, HP5, NC5 |- *.
          set (NB := ZdInitFailP.nb5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) n q0
                       (req_fa WSZ 2) (req_fa HSZ 2) (req_fa LBZ 4) (req_fa 1 5968)).
          set (NL := ZdInitFailP.nl5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) q0 A0
                       (req_fa WSZ 2) (req_fa HSZ 2) (req_fa LBZ 4) (req_fa 1 5968)).
          assert (NLE : NL = [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2); (qW, Aw, req_fa WSZ 2);
                              (q0, A0, req_fa 1 5968)]) by reflexivity.
          assert (HP5' : RHEAP st5 (NL ++ LB ++ LBL) m5) by exact HP5.
          assert (INSn : In (q0, A0, req_fa 1 5968) (NL ++ LB ++ LBL))
            by (apply in_or_app; left; rewrite NLE; right; right; right; right; left; reflexivity).
          pose proof (ZdInitFailP.nb5_all qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 (req_fa WSZ 2) (req_fa HSZ 2)
                        (req_fa LBZ 4) (req_fa 1 5968) (d_blocks d) LBL AN0) as LK.
          cbv zeta in LK. fold NB NL in LK. destruct LK as (LKS & LKW & LKP & LKH & LKB).
          (* the four blocks' ranges *)
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qW, Aw, req_fa WSZ 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; right; left; reflexivity)) as (QW1 & QW2 & QW3 & QW4 & QW5).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qP, Ap, req_fa WSZ 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; right; left; reflexivity)) as (QP1 & QP2 & QP3 & QP4 & QP5).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qH, Ah, req_fa HSZ 2) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; right; left; reflexivity)) as (QH1 & QH2 & QH3 & QH4 & QH5).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ (qB, Ab, req_fa LBZ 4) HP5'
                        ltac:(apply in_or_app; left; rewrite NLE; left; reflexivity)) as (QB1 & QB2 & QB3 & QB4 & QB5).
          cbn [blk_addr blk_size fst snd] in QW1, QW2, QW3, QW4, QW5, QP1, QP2, QP3, QP4, QP5, QH1, QH2, QH3, QH4, QH5,
            QB1, QB2, QB3, QB4, QB5.
          unfold req_fa in QW3, QW4, QW5, QP3, QP4, QP5, QH3, QH4, QH5, QB3, QB4, QB5.
          match type of QW5 with ?T => change (id T) in QW5 end. match type of QP5 with ?T => change (id T) in QP5 end.
          match type of QH5 with ?T => change (id T) in QH5 end. match type of QB5 with ?T => change (id T) in QB5 end.
          assert (HPn : RHEAP st5 ([(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                    (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)] ++ LB ++ LBL) m5)
            by (rewrite <- NLE; exact HP5').
          (* the six regions the copy writes, pairwise apart: dest's z_stream (a heap block or the caller's frame) and the
             five new blocks *)
          assert (AAP : ZdRepP.all_apart [(pd, 112); (NS, 5968); (Aw + HOOK_HDR, 2 * WSZ); (Ap + HOOK_HDR, 2 * WSZ);
                                          (Ah + HOOK_HDR, 2 * HSZ); (Ab + HOOK_HDR, 4 * LBZ)]).
          { assert (NDq : List.NoDup (map blk_id NL)).
            { pose proof (RPI.RHEAP_blocks_nodup_proof _ _ _ HP5') as ND. rewrite map_app in ND.
              exact (NoDup_app_remove_r _ _ ND). }
            destruct PDB as [(bz & Hbz & Bz1 & Bz2)|(PF1 & PF2)].
            2:{ match goal with |- ZdRepP.all_apart ((?a, ?n) :: ?r) =>
                  change (Forall (fun bk : Z * Z => a + n <= fst bk \/ fst bk + snd bk <= a) r /\ ZdRepP.all_apart r) end.
                split.
                - repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; right;
                    clear - ENS RA4 QW4 QP4 QH4 QB4 PF1 ATL LOSP; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR in *; lia.
                - apply NoDup_rev in NDq. rewrite NLE in NDq. cbn [map app rev blk_id fst] in NDq.
                  eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                            [(q0, A0, req_fa 1 5968); (qW, Aw, req_fa WSZ 2); (qP, Ap, req_fa WSZ 2); (qH, Ah, req_fa HSZ 2);
                             (qB, Ab, req_fa LBZ 4)]); [exact HP5'| | exact NDq|].
                  + intros b Hb. apply in_or_app. left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. tauto.
                  + unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
                    repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
            assert (NDp : List.NoDup (map blk_id (NL ++ [bz]))).
            { rewrite map_app. apply (ZdInitLibP.nodup_prefix_pick _ (map blk_id (LB ++ LBL))).
              - rewrite <- map_app. exact (RPI.RHEAP_blocks_nodup_proof _ _ _ HP5').
              - apply in_map. exact Hbz. }
            apply NoDup_rev in NDp. rewrite NLE in NDp. cbn [map app rev blk_id fst] in NDp.
            eapply (ZdInitLibP.all_apart_blocks st5 (NL ++ LB ++ LBL) m5 _
                      [bz; (q0, A0, req_fa 1 5968); (qW, Aw, req_fa WSZ 2); (qP, Ap, req_fa WSZ 2); (qH, Ah, req_fa HSZ 2);
                       (qB, Ab, req_fa LBZ 4)]); [exact HP5'| | exact NDp|].
            + intros b Hb. apply in_or_app. destruct Hb as [<-|Hb]; [right; exact Hbz|].
              left. rewrite NLE. cbn [In] in Hb |- *. clear - Hb. tauto.
            + unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *.
              repeat apply Forall2_cons; try apply Forall2_nil; cbn [blk_addr blk_size fst snd]; split; lia. }
          match type of PDB with ?T => change (id T) in PDB end.
          pose proof AAP as AA6. cbn [ZdRepP.all_apart] in AA6. destruct AA6 as (APD & AA5).
          apply Forall_cons_iff in APD as [A_pd_NS APD]. apply Forall_cons_iff in APD as [A_pd_W APD].
          apply Forall_cons_iff in APD as [A_pd_P APD]. apply Forall_cons_iff in APD as [A_pd_H APD].
          apply Forall_cons_iff in APD as [A_pd_B _]. cbn [fst snd] in A_pd_NS, A_pd_W, A_pd_P, A_pd_H, A_pd_B.
          destruct (aa5 _ _ _ _ _ _ _ _ _ _ AA5) as (A_NW & A_NP & A_NH & A_NB & A_WP & A_WH & A_WB & A_PH & A_PB & A_HB).
          clear AA5.
          (* the six regions the copy reads: each in a heap block of the old list, each apart from dest *)
          pose proof SRCI as SRI. unfold srcf_ivls in SRI.
          apply Forall_cons_iff in SRI as [SIs SRI]. apply Forall_cons_iff in SRI as [SIv SRI].
          apply Forall_cons_iff in SRI as [SIw SRI]. apply Forall_cons_iff in SRI as [SIp SRI].
          apply Forall_cons_iff in SRI as [SIh SRI]. apply Forall_cons_iff in SRI as [SIb _].
          cbn [fst snd] in SIs, SIv, SIw, SIp, SIh, SIb.
          destruct SIs as ((bS' & IbS' & KS1 & KS2) & DS_S & _). destruct SIv as ((bvb & Ibv & KV1 & KV2) & DS_v & _).
          destruct SIw as ((bw & Ibw & KW1 & KW2) & DS_w & _). destruct SIp as ((bp & Ibp & KP1 & KP2) & DS_p & _).
          destruct SIh as ((bh & Ibh & KH1 & KH2) & DS_h & _). destruct SIb as ((bb & Ibb & KB1 & KB2) & DS_b & _).
          (* the disjunctions out of lia's sight (lia case-splits on every disjunctive hypothesis) *)
          match type of A_pd_NS with ?T => change (id T) in A_pd_NS end. match type of A_pd_W with ?T => change (id T) in A_pd_W end.
          match type of A_pd_P with ?T => change (id T) in A_pd_P end. match type of A_pd_H with ?T => change (id T) in A_pd_H end.
          match type of A_pd_B with ?T => change (id T) in A_pd_B end. match type of DS_S with ?T => change (id T) in DS_S end.
          match type of DS_v with ?T => change (id T) in DS_v end. match type of DS_w with ?T => change (id T) in DS_w end.
          match type of DS_p with ?T => change (id T) in DS_p end. match type of DS_h with ?T => change (id T) in DS_h end.
          match type of DS_b with ?T => change (id T) in DS_b end. try (match type of PVNS with ?T => change (id T) in PVNS end).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bw HP Ibw) as (OW1 & OW2 & OW3 & OW4 & _).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bp HP Ibp) as (OP1 & OP2 & OP3 & OP4 & _).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bh HP Ibh) as (OH1 & OH2 & OH3 & OH4 & _).
          pose proof (RPI.RHEAP_block_range_proof _ _ _ bb HP Ibb) as (OB1 & OB2 & OB3 & OB4 & _).
          (* a new block's range against an old one's: distinct heap blocks *)
          assert (NOA : forall bn b x k y jj, In bn [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                    (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)] -> In b (LB ++ LBL) ->
                          blk_addr bn <= x -> x + k <= blk_addr bn + blk_size bn -> blk_addr b <= y ->
                          y + jj <= blk_addr b + blk_size b -> ZdCopyRaw2P.apart x k y jj)
            by (intros bn b x k y jj Hbn Hb B1 B2 B3 B4;
                exact (new_old_apart st5 [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                          (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)] (LB ++ LBL) m5
                                         bn b x k y jj HPn Hbn Hb B1 B2 B3 B4)).
          (* explicit paths: tauto would case-split on every disjunctive hypothesis of this context *)
          assert (IBS : In (q0, A0, req_fa 1 5968) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                     (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; right; right; right; left; reflexivity).
          assert (IBW : In (qW, Aw, req_fa WSZ 2) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; right; right; left; reflexivity).
          assert (IBP : In (qP, Ap, req_fa WSZ 2) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; right; left; reflexivity).
          assert (IBH : In (qH, Ah, req_fa HSZ 2) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (right; left; reflexivity).
          assert (IBB : In (qB, Ab, req_fa LBZ 4) [(qB, Ab, req_fa LBZ 4); (qH, Ah, req_fa HSZ 2); (qP, Ap, req_fa WSZ 2);
                                                   (qW, Aw, req_fa WSZ 2); (q0, A0, req_fa 1 5968)])
            by (left; reflexivity).

          assert (DCA : ZdCopyRaw2P.dc_ap14 pd NS (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)
                          pv S (ZdCopyRawP.c_win cs) (ZdCopyRawP.c_prv cs) (ZdCopyRawP.c_hd cs) (ZdCopyRawP.c_pb cs)
                          (2 * WSZ) (2 * HSZ) (4 * LBZ)).
          { unfold ZdCopyRaw2P.dc_ap14.
            split; [exact A_pd_NS|].
            split; [exact A_pd_W|].
            split; [exact A_pd_P|].
            split; [exact A_pd_H|].
            split; [exact A_pd_B|].
            split; [exact A_NW|].
            split; [exact A_NP|].
            split; [exact A_NH|].
            split; [exact A_NB|].
            split; [exact A_WP|].
            split; [exact A_WH|].
            split; [exact A_WB|].
            split; [exact A_PH|].
            split; [exact A_PB|].
            split; [exact A_HB|].
            split; [exact DS_v|].
            split; [exact DS_S|].
            split; [exact DS_w|].
            split; [exact DS_p|].
            split; [exact DS_h|].
            split; [exact DS_b|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBS Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBW Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBP Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBH Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibv); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB IbS'); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibw); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibp); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            split; [eapply (NOA _ _ _ _ _ _ IBB Ibh); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]|].
            eapply (NOA _ _ _ _ _ _ IBB Ibb); first [assumption| cbn [blk_addr blk_size fst snd]; unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa; clear - ENS; lia]. }

          (* the copy's record before the pending_buf store; the twin's facts dc_ok reads *)
          set (cH := ZdCopyRawP.dc_hd (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (Aw + HOOK_HDR)) (Ap + HOOK_HDR))
                       (Ah + HOOK_HDR)) in *.
          destruct (deq_core ds dt DQ) as (_ & Ews' & _ & Elb' & _ & _). fold LBZ in Elb'. fold WSZ in Ews'.
          destruct (dcu_deq_more ds dt DQ) as (Esn & Epbs & Epo3 & Epn3 & Ehw3 & Est3 & Ein3).
          pose proof SY as (SN0 & SNR).
          pose proof INV as (_ & _ & _ & _ & PO0 & PO1 & _ & _ & _ & PPV2 & PHD2 & _ & _ & WPL & WIN2 & PPL & PRV2 & HPL & HD2
                             & BPL & PB2 & HWR & INS0).
          match type of WPL with ?T => change (id T) in WPL end. match type of PPL with ?T => change (id T) in PPL end.
          match type of HPL with ?T => change (id T) in HPL end. match type of BPL with ?T => change (id T) in BPL end.
          pose proof RG as (_ & PEN & _).
          pose proof (dcu_prev_n_range dt ltac:(change (ds_w_size dt) with WSZ; lia)) as PNR.
          assert (EPO : ZdCopyRawP.c_po cs - ZdCopyRawP.c_pb cs = ds_pending_out dt)
            by (change (ZdCopyRawP.c_po cs) with (DSLayout.p_pending_buf p + ds_pending_out dt);
                change (ZdCopyRawP.c_pb cs) with (DSLayout.p_pending_buf p); lia).
          pose proof SRC5 as (SC5 & ZV5 & WS5 & PS5 & HS5 & BS5).
          (* + 0x164 .. + 0x6c: the pending_buf store, the four tests, dest's z_stream, the struct's copy, the four
             arrays, Z_OK *)
          apply implM_prefix'.
          eapply (ZdCopyRaw2P.dc_ok _ m5 FR5 fc5) with (pv := pv) (pd := pd) (S := S) (NS := NS) (B := Ab + HOOK_HDR)
            (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1) (pdj := pdj)
            (wj := bW) (wsrc := wsrc) (pj := bP) (psrc := psrc) (hj := bH) (hsrc := hsrc) (bj := bB) (bsrc := bsrc)
            (c := cH) (cs := cs).
          { exact MI5. }
          { lia. }
          { lia. }
          { lia. }
          { lia. }
          { exact PD8. }
          { lia. }
          { lia. }
          { lia. }
          { lia. }
          { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. lia. }
          { change (ZdCopyRawP.c_hs cH) with HSZ. lia. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. lia. }
          { change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. pose proof (@ATOP_hi rc). lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. change (ZdCopyRawP.c_hw cs) with (ds_high_water dt). lia. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. clear - QP2. Z.div_mod_to_equations. lia. }
          { lia. }
          { change (ZdCopyRawP.c_ws cH) with WSZ. pose proof (@ATOP_hi rc). lia. }
          { exact PPV2. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). change (ZdCopyRawP.c_hs cH) with HSZ. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. clear - QH2. Z.div_mod_to_equations. lia. }
          { lia. }
          { change (ZdCopyRawP.c_hs cH) with HSZ. pose proof (@ATOP_hi rc). lia. }
          { exact PHD2. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. pose proof (@ATOP_hi rc). unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          { lia. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. pose proof (@ATOP_hi rc). lia. }
          { change (ZdCopyRawP.c_po cs) with (DSLayout.p_pending_buf p + ds_pending_out dt).
            change (ZdCopyRawP.c_pb cs) with (DSLayout.p_pending_buf p). lia. }
          { change (ZdCopyRawP.c_pn cs) with (ds_pending dt). lia. }
          { change (ZdCopyRawP.c_po cs) with (DSLayout.p_pending_buf p + ds_pending_out dt).
            change (ZdCopyRawP.c_pb cs) with (DSLayout.p_pending_buf p). change (ZdCopyRawP.c_pn cs) with (ds_pending dt).
            change (ZdCopyRawP.c_lb cH) with LBZ. lia. }
          { reflexivity. }
          { change (ZdCopyRawP.c_sn cs) with (ds_sym_next dt). lia. }
          { change (ZdCopyRawP.c_sn cs) with (ds_sym_next dt). change (ZdCopyRawP.c_lb cH) with LBZ. lia. }
          { exact DCA. }
          { exact ZV5. }
          { exact PD5. }
          { exact NC5. }
          { exact SC5. }
          { change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ.
            replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBW5). }
          { exact WS5. }
          { change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR). change (ZdCopyRawP.c_ws cH) with WSZ.
            replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBP5). }
          { exact PS5. }
          { change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR). change (ZdCopyRawP.c_hs cH) with HSZ.
            replace (2 * HSZ) with (HSZ * 2) by lia. exact (proj1 OBH5). }
          { exact HS5. }
          { change (ZdCopyRawP.c_lb cH) with LBZ. replace (4 * LBZ) with (LBZ * 4) by lia. exact (proj1 OBB5). }
          { exact BS5. }
          intros m6 t0e t1e t2e a4e a5e a6e a7e t3e t4e t5e t6e MI6 NC6 ZD6 W6 P6 H6 B6 ZV6 SC6 WS6 PS6 HS6 BS6 MU6 WM6.
          change (ZdCopyRawP.c_win cH) with (Aw + HOOK_HDR) in MU6, W6.
          change (ZdCopyRawP.c_prv cH) with (Ap + HOOK_HDR) in MU6, P6.
          change (ZdCopyRawP.c_hd cH) with (Ah + HOOK_HDR) in MU6, H6.
          change (ZdCopyRawP.c_ws cH) with WSZ in MU6, W6, P6, WS6, PS6.
          change (ZdCopyRawP.c_hs cH) with HSZ in MU6, H6, HS6.
          change (ZdCopyRawP.c_lb cH) with LBZ in MU6, B6, BS6.
          rewrite EPO in B6.

          (* the six writes: dest's z_stream (a heap block of the old list or the caller's frame) and the five new blocks *)
          assert (FW6 : Forall (fun w : Z * Z => exists bn, In bn NL /\ blk_addr bn <= fst w /\ snd w <= blk_addr bn + blk_size bn)
                          [(NS, NS + 5968); (Aw + HOOK_HDR, Aw + HOOK_HDR + 2 * WSZ); (Ap + HOOK_HDR, Ap + HOOK_HDR + 2 * WSZ);
                           (Ah + HOOK_HDR, Ah + HOOK_HDR + 2 * HSZ); (Ab + HOOK_HDR, Ab + HOOK_HDR + 4 * LBZ)]).
          { rewrite NLE. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
            - exists (q0, A0, req_fa 1 5968). split; [right; right; right; right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qW, Aw, req_fa WSZ 2). split; [right; right; right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qP, Ap, req_fa WSZ 2). split; [right; right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qH, Ah, req_fa HSZ 2). split; [right; left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia.
            - exists (qB, Ab, req_fa LBZ 4). split; [left; reflexivity|].
              cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa. lia. }
          destruct (ZdInitLibP.keep_lib st5 (NL ++ LB ++ LBL) m5 m6 _ errv5 ab _ HP5' AEF5 ERR5 AUX5 MU6 WM6)
            as (AEF6 & ERR6 & AUX6 & HP6).
          { constructor.
            - destruct PDB as [(b & Hb & B1 & B2)|(PF1 & PF2)];
                [right; exists b; cbn [fst snd]; split; [apply in_or_app; right; exact Hb| lia]| left; cbn [fst snd]; lia].
            - eapply Forall_impl; [| exact FW6]. intros [x y] (bn & Hbn & N1 & N2). right. exists bn.
              split; [apply in_or_app; left; exact Hbn| exact (conj N1 N2)]. }
          assert (RP6 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m5 m6).
          { eapply (ZdInitLibP.rpres_fresh st5 NL (LB ++ LBL) m5 m6 (bv_unsigned sp) lo);
              [exact HP5'| exact MU6| exact WM6| exact ATL| lia|].
            constructor.
            - left. intros a Ha. cbn [fst snd] in Ha. unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE. left. lia.
            - eapply Forall_impl; [| exact FW6]. intros [x y] (bn & Hbn & N1 & N2). right; right. exists bn.
              split; [exact Hbn| exact (conj N1 N2)]. }
          assert (ST6 : stk psegs m6 lo (bv_unsigned sp - 80)).
          { eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6|].
            unfold id in PDA. cbn [disjoint_from]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          assert (FR6 : rw_cells psegs m6 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7)).
          { eapply rw_cells_transport; [exact FRa5| exact MU6| exact WM6|]. unfold ZdCopyRawP.dc_frame. simpl_sizes.
            unfold id in PDA. cbn [disjoint_from]. unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
          clear MU6 WM6.
          (* the epilogue *)
          eapply evt_cut.
          { eapply (ZdCopyRawP.dc_ret m6 FR5 fc5) with (sp := sp) (lo := lo) (j := j);
              [replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST6| lia| exact FR6]. }
          intros ms8 (E8 & ST8). subst ms8. apply evt_done.
          (* no frees: the replay ends; the model's result is the copy *)
          unfold TLG, ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb replayD].
          apply implMD_ret. apply evt_done.
          unfold Q. cbv beta. try fold BIT. try fold n. cbn [fst snd].
          apply implM_modify_ret'. apply evt_done.
          unfold ZdCopyModelP.dc_res14. rewrite B0n. unfold ZdInitModelP.anyd. rewrite BW, BP, BH, BB. cbn [orb].
          cbv beta iota zeta.

          set (DD := DeflPend.dcpy14 ds (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                       (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (G0 (ZdInitModelP.tk1 n))
                       (G0 (ZdInitModelP.tk2 n)) (G0 (ZdInitModelP.tk4 n))).
          set (TW := DeflPend.dcpy14 dt (Z.to_N n) (Z.to_N (ZdInitModelP.tk1 n)) (Z.to_N (ZdInitModelP.tk2 n))
                       (Z.to_N (ZdInitModelP.tk3 n)) (Z.to_N (ZdInitModelP.tk4 n)) (ZdInitCellP.bor bW)
                       (ZdInitCellP.bor bP) (ZdInitCellP.bor bB)).
          assert (RPT : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m6)
            by (eapply rpres_trans; [exact RP5| exact RP6]).
          assert (FRS : forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a -> m6 (wa a) = m (wa a))
            by exact (src_frame st m m6 d LB LBL (bv_unsigned sp) pv ds pd HP RPT PDX PVB).
          (* the copy's twin: its four arrays' lengths, its five blocks as the grown table names them *)
          assert (LW : arr_len (ds_window TW) = 2 * WSZ).
          { unfold TW. DeflPend.dcpy14_cbn. fold WSZ. rewrite ZIface.arr_len_blit, ZdCopyRep2P.blk_bytes_len by lia. reflexivity. }
          assert (LP : arr_len (ds_prev TW) = WSZ).
          { unfold TW. DeflPend.dcpy14_cbn. fold WSZ. rewrite ZIface.arr_len_blit, ZdCopyRep2P.blk_ush_len by lia. reflexivity. }
          assert (LH : arr_len (ds_head TW) = HSZ).
          { unfold TW. DeflPend.dcpy14_cbn. exact DZ12. }
          assert (LB4 : arr_len (ds_pending_buf TW) = 4 * LBZ).
          { unfold TW. DeflPend.dcpy14_cbn. fold LBZ. rewrite !ZIface.arr_len_blit, ZdCopyRep2P.blk_bytes_len by lia. lia. }
          set (L5 := bmap (NB ++ d_blocks d) (NL ++ LBL)).
          assert (DBL : ZdRepP.dsk_blocks L5 TW NS (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR))).
          { unfold ZdRepP.dsk_blocks, ZdRepP.dsk_blocks_hz, ZdRepP.sgrant_at_hz.
            change (ds_self_blk TW) with (Z.to_N n).
            change (ds_window_blk TW) with (Some (Z.to_N (ZdInitModelP.tk1 n))).
            change (ds_prev_blk TW) with (Some (Z.to_N (ZdInitModelP.tk2 n))).
            change (ds_head_blk TW) with (Some (Z.to_N (ZdInitModelP.tk3 n))).
            change (ds_pending_buf_blk TW) with (Some (Z.to_N (ZdInitModelP.tk4 n))).
            rewrite LW, LP, LH, LB4.
            cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
            split.
            { exists (q0, A0, req_fa 1 5968). split; [exact LKS|]. cbn [blk_addr blk_size fst snd].
              unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa, DS6p.ds6p_SIZE. split; lia. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk1 n)). split; [reflexivity|]. exists (qW, Aw, req_fa WSZ 2).
              rewrite TK1. split; [exact LKW|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk2 n)). split; [reflexivity|]. exists (qP, Ap, req_fa WSZ 2).
              rewrite TK2. split; [exact LKP|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk3 n)). split; [reflexivity|]. exists (qH, Ah, req_fa HSZ 2).
              rewrite TK3. split; [exact LKH|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            split.
            { exists (Z.to_N (ZdInitModelP.tk4 n)). split; [reflexivity|]. exists (qB, Ab, req_fa LBZ 4).
              rewrite TK4. split; [exact LKB|]. cbn [blk_addr blk_size fst snd]. split; [reflexivity| hl]. }
            { intros b blk Hb Lb.
              change (LibInvD.def_blks TW) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                                 Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)] in Hb.
              unfold L5 in Lb. unfold ZdRepP.blk_out.
              destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
              - rewrite LKS in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in RA5. clear - RA1 RA5. lia.
              - rewrite TK1, LKW in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QW5. clear - QW1 QW5. lia.
              - rewrite TK2, LKP in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QP5. clear - QP1 QP5. lia.
              - rewrite TK3, LKH in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QH5. clear - QH1 QH5. lia.
              - rewrite TK4, LKB in Lb. injection Lb as <-. cbn [blk_addr blk_size fst snd]. unfold req_fa.
                unfold id in QB5. clear - QB1 QB5. lia. } }
          assert (DAP : ZdRepP.dsk_apart pd NS (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)) TW).
          { unfold ZdRepP.dsk_apart. rewrite LW, LP, LH, LB4.
            cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf]. unfold DS6p.ds6p_SIZE.
            exact AAP. }
          assert (DPL : ZdCopyRep2P.dc_place dt NS (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR))).
          { unfold ZdCopyRep2P.dc_place. cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
            rewrite DZ10, DZ11, DZ12, DZ13. unfold DS6p.ds6p_SIZE, HOOK_HDR.
            unfold id in RA5, QW5, QP5, QH5, QB5. pose proof (@ATOP_hi rc) as AH'.
            refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
            - clear - QP2. Z.div_mod_to_equations. lia.
            - clear - QH2. Z.div_mod_to_equations. lia.
            - clear - ENS RA1 RA5. lia.
            - clear - ENS RA4 AH'. lia.
            - clear - QW1 QW5. lia.
            - clear - QW4 AH'. lia.
            - clear - QP1 QP5. lia.
            - clear - QP4 AH'. lia.
            - clear - QH1 QH5. lia.
            - clear - QH4 AH'. lia.
            - clear - QB1 QB5. lia.
            - clear - QB4 AH'. lia. }
          (* the model state's ranges the copy rows take (DREL_dcpy14's), from the twin's through dcoreq *)
          assert (RDS : 0 < ds_w_size ds /\ 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32
                        /\ 0 <= ds_high_water ds <= 2 * ds_w_size ds /\ 0 <= ds_pending_out ds
                        /\ ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds /\ 0 <= ds_lit_bufsize ds
                        /\ ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds).
          { pose proof RG as (_ & _ & _ & _ & STR & _).
            pose proof SNR as SNR'. rewrite <- Elb', <- Esn, <- Epbs in SNR'.
            rewrite <- Ews', <- Elb', <- Est3, <- Ein3, <- Ehw3, <- Epo3, <- Epn3, <- Esn.
            clear - WSR LBR INS0 STR HWR DZ9 PO0 PO1 DZ14 SNR'. lia. }
          do 18 eexists. exists NB, NL.
          split; [reflexivity|]. split; [exact FRM5|].
          split; [vm_compute; split; congruence|].
          split; [rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd, TK5; try unfold ZdStmtDP.ZD_TICKS; lia|].
          split; [intros b Hb; rewrite d_alloc_n_sd, TK5; unfold NB in Hb; apply ZdInitFailP.nb5_ids in Hb; [lia| exact AN0]|].
          split; [unfold NB; apply ZdInitFailP.nb5_nodup; try exact AN0|].
          split; [unfold NB, NL; apply ZdInitFailP.nb5_rel|].
          split; [eapply RHEAP_perm; [exact HP6| apply Permutation_app_swap_app]|].
          split; [exact SO5|].
          split; [exact AEF6|].
          split; [exact MI6|]. split; [exact ST8|]. split; [exact ERR6|]. split; [exact AUX6|].
          split; [exact RPT|].
          split.
          { eapply (src_keep st m m6 d LB LBL HA pv z ds (bv_unsigned sp) pd NB NL);
              [exact SRD0| exact HP| exact RPT| exact PDX| exact PVB|].
            intros b Hb. apply bmap_app_new; [unfold NB, NL; apply ZdInitFailP.nb5_rel|].
            intros Hin. unfold NB in Hin. apply ZdInitFailP.nb5_ids in Hin; [| exact AN0].
            rewrite <- DBK in Hb. pose proof (def_old (d_blocks d) LBL dt S p n IDS GS GW GP GH GB b Hb). lia. }
          split; [reflexivity|].
          split.
          { change (def_blks DD) with [Z.to_N n; Z.to_N (ZdInitModelP.tk1 n); Z.to_N (ZdInitModelP.tk2 n);
                                       Z.to_N (ZdInitModelP.tk3 n); Z.to_N (ZdInitModelP.tk4 n)].
            unfold NB. rewrite ZdInitFailP.nb5_all_keys, TK1, TK2, TK3, TK4.
            change [Z.to_N n; Z.to_N (n + 1); Z.to_N (n + 2); Z.to_N (n + 3); Z.to_N (n + 4)]
              with (rev [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n]).
            apply Permutation_rev. }
          split.
          { (* dest's representation: the copy's twin at NS, its arrays the source's live bytes over the grants' *)
            destruct RDS as (RD1 & RD2 & RD3 & RD4 & RD5 & RD6 & RD7).
            exists TW. split; [exact (DEQ_DC14 _ _ _ _ _ _ _ _ _ _ _ _ _ DQ (PH_DEQ _ _ DQ) RD1 RD2 RD3 RD4 RD5 RD6 RD7)|].
            split; [| split; [exact R4| split; [exact LG| split; [exact SY|
              exact (RDI_DC14 _ _ _ _ _ _ _ _ _ _ RDs (PH_DEQ _ _ DQ) RD1 RD2 RD3 RD4 RD5 RD6 RD7)]]]].
            exists NS, (DSLayout.DSP pd (Aw + HOOK_HDR) (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR)), gh.
            eapply (ZdCopyRep2P.copy_srep_at14 m6 m5 (bmap (d_blocks d) LBL) L5 HA pv pd z dt S p gh NS (Aw + HOOK_HDR)
                      (Ap + HOOK_HDR) (Ah + HOOK_HDR) (Ab + HOOK_HDR) _ _ _ _ _ b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12
                      b13 b14 z0 z1 wsrc psrc hsrc bsrc bW bP bB).
            - apply (src_keep_at m m6 _ HA pv z dt S p gh SA). rewrite DBK. exact FRS.
            - exact SC6.
            - exact NC6.
            - exact ZV6.
            - exact ZD6.
            - exact WS6.
            - exact W6.
            - change (ds_w_size dt) with WSZ. replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBW5).
            - exact PS6.
            - exact P6.
            - change (ds_w_size dt) with WSZ. replace (2 * WSZ) with (WSZ * 2) by lia. exact (proj1 OBP5).
            - exact HS6.
            - exact H6.
            - exact BS6.
            - exact B6.
            - change (ds_lit_bufsize dt) with LBZ. replace (4 * LBZ) with (LBZ * 4) by lia. exact (proj1 OBB5).
            - change (ds_w_size dt) with WSZ. lia.
            - exact PNR.
            - lia.
            - change (ds_lit_bufsize dt) with LBZ. lia.
            - exact PD0.
            - exact PD8.
            - lia.
            - rewrite ENS. Z.div_mod_to_equations. lia.
            - exact DBL.
            - exact DAP.
            - exact DPL. }
          repeat split; reflexivity. }

      (* after the head's zalloc (+ 0x148): store head, the pending_buf's zalloc *)
      assert (AFTER_H : forall (ow op oh : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         BIT (ZdInitModelP.tk3 n) = ZdInitLibP.isnone oh ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI oh (req_fa HSZ 2) ++ ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2)
                    ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick (dd_tick d)))) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pd [CB 112 pdj] ->
         rw_cells psegs m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2)) ->
         ZdInitLibP.obody m5 oh (Z.to_nat (HSZ * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         implM psegs (replayD raw_malloc raw_free
                        (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBZ 4 :: TLG)
                        (ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))
                           (ZdInitModelP.tk2 n) op (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x13c))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval oh))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x13c))) fc5 None m5 (seg_rom psegs))).
      { intros ow op oh st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          BW BP BH FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 PD4 NC4 SRC4 OBW4 OBP4 OBH4 RP4.
        set (PRE := ZdInitLibP.oblkI oh (req_fa HSZ 2) ++ ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- !app_assoc; exact HP4).
        assert (OVH : 0 <= ZdInitLibP.oval oh < 2^64).
        { assert (OIH : forall q A b, oh = Some (q, A, b) -> In (q, A, req_fa HSZ 2) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
            by (intros q A b E; unfold PRE; rewrite E; left; reflexivity).
          destruct (ZdInitLibP.oval_cases st4 _ m4 oh (req_fa HSZ 2) HP4' OIH) as [(_ & E)|(_ & E1 & E2)];
            [rewrite E; lia| unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia]. }
        apply implM_prefix'.
        eapply (ZdCopyRawP.dc_seg4 _ m4 FR4 fc4) with (pv := pv) (S := S) (NS := NS) (H := ZdInitLibP.oval oh)
          (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1)
          (c := ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op));
          [exact MI4| lia| lia| lia| lia| exact OVH| exact PVNS| exact (proj1 (proj2 SRC4))| lia| lia| exact NC4
          | change (ZdCopyRawP.c_lb (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))) with LBZ; lia| ].
        intros m5 ZV5 NC5 MU5 WM5 MI5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(NS, NS + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (OBW5 : ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBW4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBP5 : ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBP4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBH5 : ZdInitLibP.obody m5 oh (Z.to_nat (HSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBH4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        destruct (SGC m4 m5 MU5 WM5 ST4 FRa4 PD4 SRC4) as (ST5 & FRa5 & PD5 & SRC5).
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 PD4 NC4 OBW4 OBP4 OBH4 SRC4 ST4 ZV5.
        (* the pending_buf's zalloc *)
        try change (ZdCopyRawP.c_lb (ZdCopyRawP.dc_prv (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)) (ZdInitLibP.oval op))) with LBZ.
        eapply (ZdInitHookP.di_za ZAD ZAG) with
          (d := ZdInitLibP.dgo (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op
                  (req_fa WSZ 2)) (ZdInitModelP.tk3 n) oh (req_fa HSZ 2))
          (dd := dd_tick (dd_tick (dd_tick (dd_tick d)))) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4) (items := LBZ) (size := 4).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia. rewrite (m32_small (d_alloc_n d + 1 + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        - intros BB t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x158)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_B ow op oh None st4 m6 errv4 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBH5|].
            intros q A b E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BB q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 A body
            FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x158)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_B ow op oh (Some (q, A, body)) st6 m6 errv6 FR6 fc6).
          + exact BW.
          + exact BP.
          + exact BH.
          + exact BB.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- !app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBW5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBP5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBH5|].
            intros q' A' b' E. subst oh. split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }


      (* after the prev's zalloc (+ 0x12c) *)
      assert (AFTER_P : forall (ow op : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow -> BIT (ZdInitModelP.tk2 n) = ZdInitLibP.isnone op ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick (dd_tick d))) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pd [CB 112 pdj] ->
         rw_cells psegs m5 NS (ZdCopyRawP.dc_cells (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) -> ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         implM psegs (replayD raw_malloc raw_free (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HSZ 2 :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBZ 4 :: TLG) (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op (req_fa WSZ 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x120))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval op))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x120))) fc5 None m5 (seg_rom psegs))).
      { intros ow op st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          Bow Bop FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 PD4 NC4 SRC4 OBow4 OBop4 RP4.
        set (PRE := ZdInitLibP.oblkI op (req_fa WSZ 2) ++ ZdInitLibP.oblkI ow (req_fa WSZ 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- ?app_assoc; exact HP4).
        assert (OVL : 0 <= ZdInitLibP.oval op < 2^64).
        { assert (OIL : forall q A b, op = Some (q, A, b) -> In (q, A, req_fa WSZ 2) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
            by (intros q A b E; unfold PRE; rewrite E; left; reflexivity).
          destruct (ZdInitLibP.oval_cases st4 _ m4 op (req_fa WSZ 2) HP4' OIL) as [(_ & E)|(_ & E1 & E2)];
            [rewrite E; lia| unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia]. }
        apply implM_prefix'.
        eapply (ZdCopyRawP.dc_seg3 _ m4 FR4 fc4) with (pv := pv) (S := S) (NS := NS) (P := ZdInitLibP.oval op)
          (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1)
          (c := (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow)));
          [exact MI4| lia| lia| lia| lia| exact OVL| exact PVNS| exact (proj1 (proj2 SRC4))| lia| lia| exact NC4
          | change (ZdCopyRawP.c_hs (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))) with HSZ; lia| ].
        intros m5 ZV5 NC5 MU5 WM5 MI5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(NS, NS + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (OBow5 : ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBow4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; apply in_or_app; right; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        assert (OBop5 : ZdInitLibP.obody m5 op (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBop4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst op. split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        destruct (SGC m4 m5 MU5 WM5 ST4 FRa4 PD4 SRC4) as (ST5 & FRa5 & PD5 & SRC5).
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 PD4 NC4 OBow4 OBop4 SRC4 ST4 ZV5.
        (* the head's zalloc *)
        try change (ZdCopyRawP.c_hs (ZdCopyRawP.dc_win cs (ZdInitLibP.oval ow))) with HSZ.
        eapply (ZdInitHookP.di_za ZAD ZAG) with
          (d := (ZdInitLibP.dgo (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)) (ZdInitModelP.tk2 n) op (req_fa WSZ 2)))
          (dd := dd_tick (dd_tick (dd_tick d))) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4) (items := HSZ) (size := 2).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        - intros BN t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x13c)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_H ow op None st4 m6 errv4 FR6 fc6).
          + exact Bow.
          + exact Bop.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBop5|].
            intros q A b E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BN q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 A body
            FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x13c)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_H ow op (Some (q, A, body)) st6 m6 errv6 FR6 fc6).
          + exact Bow.
          + exact Bop.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBop5|].
            intros q' A' b' E. subst op.
            split; [unfold PRE; apply in_or_app; left; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }

      (* after the window's zalloc (+ 0x110) *)
      assert (AFTER_W : forall (ow : option (bptr * Z * list byte)) (st5 : PState) (m5 : mem) (errv5 : word)
                 (FR5 : bvmap 5 word) (fc5 : bv 32) (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
         BIT (ZdInitModelP.tk1 n) = ZdInitLibP.isnone ow ->
         frm0 fc5 ->
         RHEAP st5 (ZdInitLibP.oblkI ow (req_fa WSZ 2) ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m5 ->
         ps_so st5 = ps_so st ->
         allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 (dd_tick (dd_tick d)) ->
         mem_inv psegs m5 -> stk psegs m5 lo (bv_unsigned sp - 80) -> rw_cells psegs m5 RERRNO [C4 errv5] -> rauxv_ok m5 ab ->
         rw_cells psegs m5 (bv_unsigned sp + -80) (ZdCopyRawP.dc_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
         rw_cells psegs m5 pd [CB 112 pdj] ->
         rw_cells psegs m5 NS (ZdCopyRawP.dc_cells cs) ->
         srcf m5 pv S cs z0 z1 WSZ HSZ LBZ wsrc psrc hsrc bsrc ->
         ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2)) ->
         rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5 ->
         implM psegs (replayD raw_malloc raw_free (ZdInitHookP.zev_of (BIT (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) WSZ 2 :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) HSZ 2 :: ZdInitHookP.zev_of (BIT (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) LBZ 4 :: TLG) (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2))) st5 Q
           (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x104))) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
                    t0c t1c t2c (Z_to_bv 64 NS) (Z_to_bv 64 S) (Z_to_bv 64 (ZdInitLibP.oval ow))
                    a1c a2c a3c a4c a5c a6c a7c
                    (Z_to_bv 64 pv) (Z_to_bv 64 5968) (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 pd) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c)
               FR5 (Z_to_bv 64 (addr! (AddrP.f_deflateCopy + 0x104))) fc5 None m5 (seg_rom psegs))).
      { intros ow st4 m4 errv4 FR4 fc4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c
          Bow FRM4 HP4 SO4 AEF4 MI4 ST4 ERR4 AUX4 FRa4 PD4 NC4 SRC4 OBow4 RP4.
        set (PRE := ZdInitLibP.oblkI ow (req_fa WSZ 2)) in *.
        assert (HP4' : RHEAP st4 (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL) m4) by (unfold PRE; rewrite <- ?app_assoc; exact HP4).
        assert (OVL : 0 <= ZdInitLibP.oval ow < 2^64).
        { assert (OIL : forall q A b, ow = Some (q, A, b) -> In (q, A, req_fa WSZ 2) (PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL))
            by (intros q A b E; unfold PRE; rewrite E; left; reflexivity).
          destruct (ZdInitLibP.oval_cases st4 _ m4 ow (req_fa WSZ 2) HP4' OIL) as [(_ & E)|(_ & E1 & E2)];
            [rewrite E; lia| unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR, req_fa in *; lia]. }
        apply implM_prefix'.
        eapply (ZdCopyRawP.dc_seg2 _ m4 FR4 fc4) with (pv := pv) (S := S) (NS := NS) (W := ZdInitLibP.oval ow)
          (za := AddrP.f_fa_zalloc_hook) (zf := AddrP.f_fa_zfree_hook) (opq := 0) (z0 := z0) (z1 := z1)
          (c := cs);
          [exact MI4| lia| lia| lia| lia| exact OVL| exact PVNS| exact (proj1 (proj2 SRC4))| lia| lia| exact NC4
          | change (ZdCopyRawP.c_ws cs) with WSZ; lia| ].
        intros m5 ZV5 NC5 MU5 WM5 MI5.
        zstep. apply evt_done.
        destruct (ZdInitLibP.keep_lib st4 _ m4 m5 _ errv4 ab _ HP4' AEF4 ERR4 AUX4 MU5 WM5) as (AEF5 & ERR5 & AUX5 & HP5).
        { constructor; [|constructor]. right. exists (q0, A0, req_fa 1 5968). cbn [fst snd blk_addr blk_size]. unfold req_fa.
          split; [apply in_or_app; right; left; reflexivity| lia]. }
        assert (RP5 : rpres (LB ++ LBL) (bv_unsigned sp) (ZdStmtDP.zdiX pd) m m5).
        { eapply rpres_trans; [exact RP4|].
          eapply (ZdInitLibP.rpres_fresh st4 (PRE ++ [(q0, A0, req_fa 1 5968)]) (LB ++ LBL) m4 m5 (bv_unsigned sp) lo);
            [rewrite <- app_assoc; exact HP4'| exact MU5| exact WM5| exact ATL| lia|].
          constructor; [right; right; exists (q0, A0, req_fa 1 5968); cbn [fst snd blk_addr blk_size]; unfold req_fa;
                        split; [apply in_or_app; right; left; reflexivity| lia]| constructor]. }
        assert (FW5 : Forall (fun iv : Z * Z => blk_addr (q0, A0, req_fa 1 5968) <= fst iv
                                               /\ snd iv <= blk_addr (q0, A0, req_fa 1 5968) + blk_size (q0, A0, req_fa 1 5968))
                        [(NS, NS + 5968)]) by (constructor; [cbn [fst snd blk_addr blk_size]; unfold req_fa; lia| constructor]).
        assert (OBow5 : ZdInitLibP.obody m5 ow (Z.to_nat (WSZ * 2))).
        { eapply (ZdInitLibP.obody_tr_pre st4 PRE); [exact HP4'| exact OBow4| exact MU5| exact WM5| | exact FW5].
          intros q A b E. subst ow. split; [unfold PRE; left; reflexivity|].
          unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia. }
        destruct (SGC m4 m5 MU5 WM5 ST4 FRa4 PD4 SRC4) as (ST5 & FRa5 & PD5 & SRC5).
        clear MU5 WM5 HP4 HP4' AEF4 ERR4 AUX4 RP4 FRa4 PD4 NC4 OBow4 SRC4 ST4 ZV5.
        (* the prev's zalloc *)
        try change (ZdCopyRawP.c_ws cs) with WSZ.
        eapply (ZdInitHookP.di_za ZAD ZAG) with
          (d := (ZdInitLibP.dgo d1 (ZdInitModelP.tk1 n) ow (req_fa WSZ 2)))
          (dd := dd_tick (dd_tick d)) (LB := PRE ++ (q0, A0, req_fa 1 5968) :: LB ++ LBL)
          (lo := lo) (ab := ab) (errv := errv4) (items := WSZ) (size := 2).
        { unfold hook_preR. rewrite USP.
          split; [exact HP5|]. split; [exact AEF5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact MI5|].
          split; [exact ST5|].
          split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
          split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
          split; [exact FRM4|].
          unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
          rewrite (m32_small (d_alloc_n d + 1)) by lia.
          rewrite (m32_small (d_alloc_n d + 1 + 1)) by lia.
          split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
        { reflexivity. }
        { lia. }
        { lia. }
        { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
        - intros BN t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 FRM6 HP6 AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x120)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_P ow None st4 m6 errv4 FR6 fc6).
          + exact Bow.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q A b E. subst ow.
            split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + exact I.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa].
        - intros BN q st6 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d FR6 fc6 m6 errv6 A body
            FRM6 HP6 SO6 HDR BODY AEF6 MI6 ST6 ERR6 AUX6 RP6.
          rewrite USP in RP6, ST6. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x120)%Z))) by lia.
          destruct (HKC _ m5 m6 _ (fun b Hb => in_or_app _ _ _ (or_intror Hb)) RP6 FRa5 PD5 NC5 SRC5) as (FR6' & PD6 & NC6 & SRC6).
          eapply (AFTER_P ow (Some (q, A, body)) st6 m6 errv6 FR6 fc6).
          + exact Bow.
          + exact BN.
          + exact FRM6.
          + unfold PRE in HP6. rewrite <- ?app_assoc in HP6. exact HP6.
          + rewrite SO6. exact SO4.
          + exact AEF6.
          + exact MI6.
          + exact ST6.
          + exact ERR6.
          + exact AUX6.
          + exact FR6'.
          + exact PD6.
          + exact NC6.
          + exact SRC6.
          + eapply ZdInitLibP.obody_rp; [exact HP5| exact RP6| exact OBow5|].
            intros q' A' b' E. subst ow.
            split; [unfold PRE; apply in_or_app; left; left; reflexivity|].
            unfold req_fa, HOOK_HDR. rewrite Z2Nat.id by lia. lia.
          + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
          + eapply rpres_trans; [exact RP5|].
            eapply rpres_weaken; [exact RP6| lia| intros b Hb; apply in_or_app; right; right; exact Hb
                                 | intros a Xa; right; exact Xa]. }

      (* the window's zalloc *)
      try change (ZdCopyRawP.c_ws cs) with WSZ.
      eapply (ZdInitHookP.di_za ZAD ZAG) with (d := d1) (dd := dd_tick d) (LB := (q0, A0, req_fa 1 5968) :: LB ++ LBL)
        (lo := lo) (ab := ab) (errv := errv2) (items := WSZ) (size := 2).
      { unfold hook_preR. rewrite USP.
        split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
        split; [exact ST3|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_P; lia|]. split; [lia|]. split; [exact AB|].
        split; [rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [reflexivity|].
        split; [exact FRM2|].
        unfold dd_tick. rewrite !d_alloc_n_sd. cbn [d_sched32 d_cfg sd_alloc_n].
        rewrite (m32_small (d_alloc_n d + 1)) by lia.
        split; [exact SCH|]. split; [lia|]. split; [lia|]. exact CFG. }
      { reflexivity. }
      { lia. }
      { lia. }
      { unfold HookU.HOOK_HDR, HOOK_HDR, ZRepP.HOOK_HDR. lia. }
      -- intros BW t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x104)%Z))) by lia.
        destruct (HKC _ m3 m4 cs (fun b Hb => Hb) RP4 FR3 PDC3 NC3 SRC3) as (FR4' & PD4 & NC4 & SRC4).
        eapply (AFTER_W None st2 m4 errv2 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + exact FR4'.
        + exact PD4.
        + exact NC4.
        + exact SRC4.
        + exact I.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
      -- intros BW q st4 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c FR4 fc4 m4 errv4 A body
           FRM4 HP4 SO4 HDR BODY AEF4 MI4 ST4 ERR4 AUX4 RP4.
        rewrite USP in RP4, ST4. rewrite (ret_pc_even (symaddr ((SymR2P.s_deflateCopy + 0x104)%Z))) by lia.
        destruct (HKC _ m3 m4 cs (fun b Hb => Hb) RP4 FR3 PDC3 NC3 SRC3) as (FR4' & PD4 & NC4 & SRC4).
        eapply (AFTER_W (Some (q, A, body)) st4 m4 errv4 FR4 fc4).
        + exact BW.
        + exact FRM4.
        + exact HP4.
        + rewrite SO4. exact SO2.
        + exact AEF4.
        + exact MI4.
        + exact ST4.
        + exact ERR4.
        + exact AUX4.
        + exact FR4'.
        + exact PD4.
        + exact NC4.
        + exact SRC4.
        + cbn [ZdInitLibP.obody]. split; [exact BODY|]. destruct BODY as [[[L _] _] _]. exact L.
        + eapply rpres_trans; [exact RP3|].
          eapply rpres_weaken; [exact RP4| lia| intros b Hb; right; exact Hb| intros a Xa; right; exact Xa].
  Qed.
End Main.

