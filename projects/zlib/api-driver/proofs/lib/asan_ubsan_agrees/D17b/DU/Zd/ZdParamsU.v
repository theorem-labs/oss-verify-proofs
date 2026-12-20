(*         (Part D, unit E, E7.5,           ): deflateParams_stmtU (ZdStmt2DU r10, E7.0e) for srep_def (ZdRepU r15),
   directly over the twin form: the raw walks (ZdParamsRawU) + srep_def's field facts + the model
   (DeflateGz.deflateParams_pm), in ZdReset2U's style. Memory represents a twin of the model state; the switch runs on
   the twin with prev[] normalised to u16 (twin16) and ZdDeqParamsU.switch_deqs moves the result to the model state.
   Section hypotheses (deflateParams_stmtU_ok takes them as arguments):
   - ZD_BLOCK, the inner deflate(strm, Z_BLOCK) at next_in = NULL:             's deflate_stmtU instance
     (                     ) with r2's stack premise lowered by 64, r3's model fact `cs_avail_in (ds_strm ds') = 0` on
     the new state (                         ) and r10's output byte below; E7.1 - E7.4 discharge it
     (ZdDeflCallU.deflate_block_ok, once its model facts are);
   - BS_ROOM: UBSan's `(strstart - block_start) + lookahead` after the flush stays below 2^63 on any represented state
     (                     named until srep_def carries a block_start bound). NEW.
   r16 rider (                       , E15 M3): ZdRepU r16's dsk_legal has no di_live conjuncts (two patterns), and
   DEQs r16's deq_gze is kept by set_strm (deqs_set_strm).
   r17 rider (                  ,                     item 2; RDI r3         ): srep_def carries ZdRdiDefU.dsk_rdi LAST.
   The returns of the input and of the flush's result carry their own dsk_rdi; the call-stream returns keep it by
   ZdRdiStrmU.rdi_set_strm; the switch takes it from RDI_PSW (ZdRdiStmtU.RDI_PARAMS_SWITCH, a Section hypothesis beside
   ZD_BLOCK / BS_ROOM), whose class-change premise comes from Params' BUF_ERROR test after the flush (ss - bs + la = 0)
   and from driver patch D2 without it (r17e's premise `dslp_params_d2 ds level strategy = false`,              YES       ).
   r17g rider (                  ,           item 3): RDI_PARAMS_SWITCH r17g (                     ) takes HZ1,
   projected from DEQs' HZ, and a class-change consequent with `level = 0 -> sym_next = 0`: after the flush
   from ZBLK0 (ZdZbTopU.zblk0_ok) on the input, then the guard's fact GSN_PU (a Section hypothesis, the one input
   the guard settles), without it from that fact directly; TBYX (trep's extra-field bytes) is ZBLK0's premise. *)
(* Modified by Theorem Labs, 2026-12. Open the shared output condition at the model step. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified (              swap) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* patch C1 (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv.   (* patch C1: di_sn0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU ZdFrameU ZdSmallU ZdUpdU ZdCellsU ZdResetRawU ZdReset2RawU ZdParamsRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInvHash DeflateParams DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdParamsU () := KReplay.lz_vm "#%HcI47Corelib7Numbers7BinNums1N00!sD,4Init9Datatypes6option00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees6Malloc<!s,%Blocks5block!ta>Z00I45stdpp9bitvector;definitions2bv00K!uJ?2!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:!vkZ8ZlibSpec6zmodel6ZIface5zstrm00!s~l<DeflateState=d!s3%_state00I!xy[2E18DSLayout7ds_ptrs!z:>4list00C;!t=Z4D17b2DU2Zd6ZdRepU7srep_at!{3\3Lib3Mem7mem_invC:!tjb5DUImg5psegs!td`5Frame3stkC56Stdlib6ZArith6BinInt1Z3addC!|d@;bv_unsigned!|k>Z03!t3<2le!s`@2!u\`4Step8rw_cellsK!yPA2I!vo`Cells4cell00K!spk5!u&<3nat!#4>-!sE71!tVl1!vZB1!}L25Logic2or!#8X]!~]/6p_prev!zj=mulC!#5|q7arr_lenC!#5|w7ds!uI%!v=jhead!tx}!t+$!}@fo!}@%!#7Jf<ZdReset2RawU=cfg_tab_bytes!zK83and!#>B?Z01C!s_8not!{E9eq00!w:y8ds_level!t,y:ds_matches!#7@=t!tKy<ds_hash_size!}kxge!u1z9ds_w!u-%<!{$b3Tr22Sp5ZRepU8zsrep_hz!~lkstrm!xH<6modulo!#6K<pow!uVrgzh_addr!w]}gz!#5X_!u,$3D6U4DS6u<ds6u_scalars!}9zset!u'q;!u'$array!u&m9TreeM!s0$tree_lens!#H0m:dsk_range!s|o7dsizesU!syn9dsk!#9S$!yypwindowA!szj:!sz$prev!sxqhead!trrendA!wen=!we$locks_hz!#4kkHookU8HOOK_HDR!t~n6dsk_wr!z_sapart!|Wqk_inv!#D%`Exec3evt!#C|iParamsRawU:dp_ok_pos!t&h9!t&'U4dp_W!#6Bk=!#8F%!t'%Dd!s4/_switch!w#`6MState2MS!#UifmkR!#UL@7Z_to_b!#NK=sub!#P>;!#aX&!#U/`8PropExec7seg_rom!#Li|wrap!t+y;ds_bi_valid!#AO|bi_buf!t-y>ds_pending_ou!#HCy:!t3,!t/yC!u<-buf!#K^p!x`4strstar!#Ms}looka!#Uf|>ds!#@F%!vHa!#>V09ds6u_SIZE!#Lrg8p!tr&!|g}!t-&!t|g=p!z?/!}b~!}b&!t3|=ds_high_wate!#OT}inser!#U;~_bits!}Y}hash!t1~!u9%mask!u9~ash!t1~=!#[l'hift!#?R<div!|>}lit_bufsize!#G|iUpd!#Ks$apart_all!#scc5wr_at!#cA75proj1!#z-:?!s<2>Riscv!#zM+wview!tmd2wa!#dl9x!#m3]!t+'3mrd!#EBC1!#FO@D!#tu,_in!#W6$!sYA:bv_modulus!#K@pAstate!y4&table!xG86eq_ind!sB88!sB%_rK!#i};1!|^<=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!uj$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!$#$<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#xW=!u'%1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#o\:1!va=bool!#pu-!sF81!tZA=!tZ0C!yQ<4f!{j$!sE49SatDivModCZ_mod_nonneg!s,&!{b<>pow_pos!sN&!#4d74True00!sj<:pow!t6'!tgBdiv!tgJ7div_mod!}l=mod!u0$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vJ=1!#82_9LiaTuning9zify_done!z;<:comparison!wi>7!sL%e!#4_?2!#4AE8!sJF5!~=I3!#3/D!t`G3!sJF6!un@!tWF!sIF5!#;[f8ZdFrameU9wr_at_sub!#<Zi!#~v$U8junk_CB4!#Qyi!#q7$!#Rt%!#O}]6MemRel4cell!tie6Segs6u8s6u_seg!#n~j>!#m0$!#}^c!#U\6!#ukm9!#oy'!#C-p=!s~$!$%z%P!#59_:CellBridge@cell_!$/L&_C4!|yE7!$7Jk2!u<{8!{sf5!$2Vn!#mX+>!ty%w_C2_inP!w5E!wX7!#G9:3!#8JC5Psatz!#8%7!s{;2!s{K6!s{N1!s{K!zO?3Pol!spM5!sOK7!#:rE7!ssD3Op2!$?L95False!$BSm!$F+<3eqb!#Z0yset_strategy!#5Ap6dp_rowC!#II;andb!sD=neg!ujz;set!$9}'!t0k9!t0&Lz:slide_hash!t+wclear!t+%!yE;8eqb_spec!#Fp;7reflect00!#Ua79!{A$_ind!#68s5dp_sw!#ONA2!#]+<2!#Hn<eqb_neq!$#[d8evt_mono!#Qe<prod!#Qe>!sF$1!|_q;dp_!}e$repI!#`&X=machin!$Xr'!tor!$&3%_sub!$#9e7outside!sqf6sub_fp!y1e7evt_cu!$,ju!#3<$!$,jj!t&0?!#4@+!~u$!u}`!$+d%<!#d$'lit!swg6ret_pc!x[f5mun!$/Aa!so&wmono!wUt4sli!#6Wt7dp_j144!~1q:srep_!yV$!vofB!$^Q&_transpor!#qX<6of_n!$d2a!#B<$:!tA%!#Se_!u:,=disjoint_from!swfFstk!v-,_!t,'!w5ho!w54!#:0sfin_srep!#9Aypr!#o087and_ind!#4%f;!#4%$_even!#\po!z8$_!#4=$!{N<to!{N$!tFi!{W$U9u16!$JT%!s}p!yc$2_CB!z[f?!#`+$!zX,:!txb8F_memset;!s,%!#<:$!s|tspec!zP,5Lists7ListDef6repea!}qg;!yK$!v<%!suf<!su%weaken!tmgwmono!tm&!yyo:CB0!#4b$2!#BAtd!#:h$218!#;kvclear!v'p;rw_C2z!v-$!u$q<dp!$Ix%_eq!t%g!$Nw%;!$YN+4!s}n9dsk_legal!s{n7dsk_sy!$c6<3op!$HP}!#Yk'!$4u{last_flu!#W-m!t24nice!#YB$!t2yB!$mH&_availabl!$GIl7!t7&Ad!t?-Chec!$9Qy>ds!$[r$_!$HW}9!yq$atu!$gfzINIT_STATE!t/zGZIP!t/~e;EXTRA!u9~e:NAME!t/~e=COMMEN!wN~te:HCRC!wN~!#5[$ym_nex!#K]q6sw_eqs!%8ux5c!%9{$!v3y7!#8h$m!#A3i!%$8+8cfg_nice!#B5s=cfg_row!$@N%!u/xgood!t$ylazy!t$t9cfg_chain!#oF;3or!#oEy:BUSY!}o~e<FINISH!t1%!#{AD6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.   (* E7.0f: HDRP, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU.   (* E7.0f: HDRP_hpk / hp_params_switch, model level, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdZbTopU.   (* r17: dsk_rdi, RDI_PSW, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzPswU.   (* the flip: HZ1v, RDI_PARAMS_SWITCH14; qualified only *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** srep_at across the switch's stores *)

(** the table row the switch stores (deflateParams_switch's level branch, without the slide / clear) *)
Definition dp_row (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (cfg_lazy nl)) (cfg_good nl))
                                       (cfg_nice nl)) (cfg_chain nl).

(** strategy alone (the level unchanged): + 0x254 *)
Lemma srep_set_strategy : forall (m m' : mem) L HA pv z X S p gh st,
  srep_at m L HA pv z X S p gh -> munch [(S + 200, S + 204)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  srep_at m' L HA pv z (set_strategy X st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh st SAt MU WM HST.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_strategy X st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (    ): the 60 field cases see only the facts they use (z14: 21.2 s u over the whole context) *)
    clear - SC MU HST S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HST ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HST ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia | lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_strategy ds_pending_buf]. eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - exact DIv.
Qed.

(** the level, the row's four fields and the strategy (dp_set's six stores): + 0x224 *)
Lemma srep_set_row : forall (m m' : mem) L HA pv z X S p gh nl st,
  srep_at m L HA pv z X S p gh -> munch [(S + 188, S + 212)] m m' -> wmono psegs m m' -> 0 <= nl <= 9 ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__level) [C4 (Z_to_bv 64 nl)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))] ->
  srep_at m' L HA pv z (set_strategy (dp_row X nl) st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh nl st SAt MU WM NLR HMC HML HLV HST HGD HNC.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_strategy (dp_row X nl) st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (    ): the 60 field cases see only the facts they use (z14: 21.1 s u over the whole context) *)
    clear - SC MU HMC HML HLV HST HGD HNC S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMC | apply rw_C4_cell; exact HML | apply rw_C4_cell; exact HLV
                   | apply rw_C4_cell; exact HST | apply rw_C4_cell; exact HGD | apply rw_C4_cell; exact HNC ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMC | apply rw_C4_cell; exact HML | apply rw_C4_cell; exact HLV
                   | apply rw_C4_cell; exact HST | apply rw_C4_cell; exact HGD | apply rw_C4_cell; exact HNC ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia | lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_strategy dp_row set_max_chain_length set_nice_match set_good_match
                                       set_max_lazy_match set_level ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in RG |- *. cbn -[Z.pow]. lia.
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv. cbn -[Z.pow]. repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
Qed.

(** srep_at when head[] and prev[] are rewritten (slide_hash) and the struct is not: ZdUpdU.srep_at_upd2 with prev too *)
Lemma srep_at_upd3 : forall (m m' : mem) L HA pv z ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6u.ds6u_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  DS6u.ds6u_scalars m S p (set_gzhead ds' gh) -> DS6u.ds6u_arrays m S ds' ->
  DS6u.ds6u_prevA m' p ds' -> DS6u.ds6u_headA m' p ds' -> DS6u.ds6u_pendA m p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds ->
  arr_len (ds_prev ds') = arr_len (ds_prev ds) -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DS DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [eapply fields_munch; [exact SC' | exact DS6u.ds6u_layout_within | exact MU | exact DS | lia | unfold DS6u.ds6u_SIZE; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR' | exact MU | eapply disjoint_from_sub; [exact DS | lia | lia | lia] | lia | lia]|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6u.ds6u_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** zlib 1.4 (                 ): srep_at_upd3 when the struct is written too (slide_hash ends with `s->slid = 1`):
    the scalars and the inline arrays are given at the NEW memory *)
Lemma srep_at_upd3s : forall (m m' : mem) L HA pv z ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  DS6u.ds6u_scalars m' S p (set_gzhead ds' gh) -> DS6u.ds6u_arrays m' S ds' ->
  DS6u.ds6u_prevA m' p ds' -> DS6u.ds6u_headA m' p ds' -> DS6u.ds6u_pendA m p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds ->
  arr_len (ds_prev ds') = arr_len (ds_prev ds) -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6u.ds6u_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** matches := 0 (dp_fin218's store) *)
Lemma srep_set_matches0 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> munch [(S + 5928, S + 5932)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_matches X 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HMT.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_matches X 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (    ): the 60 field cases see only the facts they use (z14: 22.6 s u over the whole context) *)
    clear - SC MU HMT S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMT ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; lia ]
                   | apply rw_C4_cell; exact HMT ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [lia | exact I] | lia | lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_matches ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact DB8.
  - exact DIv.
Qed.

(* ===================================================================== *)
(** ** the twin's prev[] as u16 values (the walk slides the 16-bit cells; srep_def's twin may hold any Z there) *)

Definition norm16 (a : arr) : arr := arr_init (arr_len a) (fun i => arr_get a i mod 65536).
Definition twin16 (X : deflate_state) : deflate_state := set_prev X (norm16 (ds_prev X)).

Lemma twin16_range : forall X i, 0 <= arr_get (ds_prev (twin16 X)) i < 65536.
Proof. intros X i. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_get_init. apply Z.mod_pos_bound. lia. Qed.

(** the same memory represents the normalised twin *)
Lemma srep_twin16 : forall (m : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> srep_at m L HA pv z (twin16 X) S p gh.
Proof.
  intros m L HA pv z X S p gh SAt.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  unfold srep_at, srep_at_hz.
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ
           (conj DB8 (conj WA (conj _ (conj HD (conj PB (conj BLK (conj WRb (conj APt DIv))))))))))))))))))).
  unfold DS6u.ds6u_prevA, MemRel.cells in *. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_len_init.
  intros i Hi. rewrite arr_get_init. apply (cell_mod m _ 2 (arr_get (ds_prev X) i)); [exact (PA i Hi)|].
  change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma prev_agree16 : forall Ins str ws p1 p2, prev_agree Ins str ws p1 p2 -> 0 < ws ->
  (forall i, 0 <= i < ws -> 0 <= arr_get p1 i < 65536) -> prev_agree Ins str ws p1 (norm16 p2).
Proof.
  intros Ins str ws p1 p2 H Hws R q Hq Hs. unfold norm16. rewrite arr_get_init. rewrite (H q Hq Hs).
  apply Z.mod_small. apply R. apply Z.mod_pos_bound. lia.
Qed.

(** the model state's DEQs to the normalised twin: prev agrees where it agreed (the model's values are u16: dcells) *)
Lemma deqs_twin16 : forall Y X, DEQs Y X -> 0 < ds_w_size Y -> DEQs Y (twin16 X).
Proof.
  intros Y X (DR & HZ0 & P0 & BS & LA & DC & SH) Wp.
  pose proof DC as (_ & DCP & _).
  split; [| split; [| exact (conj P0 (conj BS (conj LA (conj DC SH))))]].
  - unfold DREL, DRELh in *. destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    refine (conj CORE (conj MS (conj PM (conj LENS (conj HD (conj WIN (conj PB (conj SB (conj FL (conj FD (conj FB _))))))))))).
    intros L0. destruct (PRV L0) as (Ins & HC & PA). exists Ins. split; [exact HC|].
    unfold twin16. cbn [ds_prev set_prev]. apply prev_agree16; [exact PA | exact Wp | exact DCP].
  - (* zlib 1.4 (the flip; as                                 ): the pair ZdHzNewU.HZ14 reads the twin only through
       its prev, in the raw agreement *)
    destruct HZ0 as [HN HR]. split; [| exact HR].
    intros L0 M2. destruct (HN L0 M2) as (Ins & HC & HB & HE & PA).
    exists Ins. split; [exact HC | split; [exact HB | split; [exact HE |]]].
    unfold twin16. cbn [ds_prev set_prev]. apply prev_agree16; [exact PA | exact Wp | exact DCP].
Qed.

(* ===================================================================== *)
(** ** srep_at across slide_hash and CLEAR_HASH *)

(** slide_hash's model, entry by entry, on u16 values (DeflateInvHash.slide_hash_loop_get) *)
Lemma slide_loop_get : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = slid ws (arr_get a i).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Lemma srep_slide : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p, DSLayout.p_head p + 2 * ds_hash_size X); (DSLayout.p_prev p, DSLayout.p_prev p + 2 * ds_w_size X);
         (S + 5960, S + 5964)] m m' ->
  wmono psegs m m' ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  MemRel.cells psegs m' (DSLayout.p_head p) 2 2 (ds_hash_size X) (fun i => slid (ds_w_size X) (arr_get (ds_head X) i)) ->
  MemRel.cells psegs m' (DSLayout.p_prev p) 2 2 (ds_w_size X) (fun i => slid (ds_w_size X) (arr_get (ds_prev X) i)) ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 1)] ->
  srep_at m' L HA pv z (slide_hash X) S p gh.
Proof.
  (* zlib 1.4 (                 , STATEMENT CHANGE on a 1.4 code fact): slide_hash ends with `s->slid = 1`
     (ZdParamsRawU.slide_post), so the write set has the 4 bytes at S + 5960 and the lemma takes that cell; the
     scalars are redone by fields_upd (cell 59 from the slid cell, the other 59 untouched) *)
  intros m m' L HA pv z X S p gh SAt MU WM RH RP CH CP HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6u.ds6u_SIZE in *.
  assert (WS0 : 0 < ds_w_size X) by (rewrite EWS; apply Z.pow_pos_nonneg; clear - WBR; lia).
  rewrite slide_hash_eq.
  eapply (srep_at_upd3s m m' L HA pv z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_zh A_zp A_zs EHL EPL. repeat split; lia.
  - cbn [disjoint_from]. clear - A_wh A_wp A_sw EHL EPL. repeat split; lia.
  - cbn [disjoint_from]. clear - A_hb A_pb A_sb EHL EPL. repeat split; lia.
  - clear - SC MU HSL A_sh A_sp EHL EPL S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed: do 60 as three sentences *)
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh A_sp EHL EPL S0 SH; repeat split; lia
                              | lia | lia].
  - unfold DS6u.ds6u_prevA, MemRel.cells. cbn [ds_prev set_prev set_slid]. rewrite DeflateInvHash.slide_hash_loop_len.
    intros i Hi. rewrite (slide_loop_get (ds_prev X) (ds_w_size X))
      by first [clear - EPL WS0 Hi; lia | intros j Hj; apply RP; clear - EPL Hj; lia].
    apply CP. clear - EPL Hi. lia.
  - unfold DS6u.ds6u_headA, MemRel.cells. cbn [ds_head set_prev set_head set_slid]. rewrite DeflateInvHash.slide_hash_loop_len.
    intros i Hi. rewrite (slide_loop_get (ds_head X) (ds_hash_size X))
      by first [clear - EHL WS0 Hi; lia | intros j Hj; apply RH; clear - EHL Hj; lia].
    apply CH. clear - EHL Hi. lia.
  - exact PB.
  - reflexivity.
  - reflexivity.
  - cbn [ds_prev set_prev set_slid]. apply DeflateInvHash.slide_hash_loop_len.
  - cbn [ds_head set_prev set_head set_slid]. apply DeflateInvHash.slide_hash_loop_len.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - unfold dsizesU in *. cbn [ds_prev ds_head set_prev set_head set_slid]. rewrite !DeflateInvHash.slide_hash_loop_len. exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. cbn [ds_prev ds_head set_prev set_head set_slid]. rewrite !DeflateInvHash.slide_hash_loop_len. exact DIv.
Qed.

(** CLEAR_HASH: head[hash_size - 1] = 0 and the rest zeroed (ZdReset2U's lm_init step, at any state) *)
Lemma srep_clear : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p + 2 * (ds_hash_size X - 1), DSLayout.p_head p + 2 * ds_hash_size X);
         (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size X - 1)); (S + 5960, S + 5964)] m m' ->
  wmono psegs m m' ->
  MemRel.cell psegs m' (DSLayout.p_head p + 2 * (ds_hash_size X - 1)) 2 0 ->
  MemRel.cells psegs m' (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0) ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (clear_hash X) S p gh.
Proof.
  (* zlib 1.4 (                 , STATEMENT CHANGE on a 1.4 code fact): CLEAR_HASH also stores `s->slid = 0`
     (ZdParamsRawU.dp_slid218), so the write set has the 4 bytes at S + 5960 and the lemma takes that cell *)
  intros m m' L HA pv z X S p gh SAt MU WM CL CR HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  assert (HS0 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6u.ds6u_SIZE in *.
  unfold clear_hash, NIL. cbn [ds_head ds_hash_size set_head].
  eapply (srep_at_upd2 m m' L HA pv z z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_wh A_sw EHL HS0. repeat split; lia.
  - cbn [disjoint_from]. clear - A_ph A_sp EHL HS0. repeat split; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; clear - A_zh A_zs EHL HS0; repeat split; lia].
  - clear - SC MU HSL A_sh EHL HS0 S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed: do 60 as three sentences *)
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh EHL HS0 S0 SH; repeat split; lia | lia | lia].
  - unfold DS6u.ds6u_pendA in *. cbn [ds_pending_buf set_head set_slid].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; clear - A_hb A_sb EHL HS0; repeat split; lia
                      | clear - DIv; unfold dsk_inv in DIv; lia | right; clear - DIv; unfold dsk_inv in DIv; lia | reflexivity].
  - unfold DS6u.ds6u_headA, MemRel.cells. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set.
    intros i Hi. rewrite (ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - EHL HS0 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size X - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size X - 1) by (clear - EHL Hi Hg; lia). exact CL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - unfold dsizesU in *. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. exact DIv.
Qed.

(* ===================================================================== *)
(** ** the model's switch, as the code runs it *)

Lemma dp_switch_eq : forall X nl st,
  DeflateParams.deflateParams_switch X nl st =
  if ds_level X =? nl then set_strategy X st
  else set_strategy (dp_row (if (ds_level X =? 0) && negb (ds_matches X =? 0)
                             then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0 else X) nl) st.
Proof.
  intros X nl st. unfold DeflateParams.deflateParams_switch, dp_row.
  destruct (Z.eqb (ds_level X) nl); cbn [negb]; [reflexivity|].
  unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  destruct (DeflateLz.configuration_table nl) as [[[g l] n] c]. reflexivity.
Qed.

(** matches as a cell (DSLayout's field 54) *)
Lemma ds6u_matchesP : forall (m : mem) S p ds, DS6u.ds6u_scalars m S p ds -> MemRel.cell psegs m (S + 5928) 4 (ds_matches ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth Segs6u.s6u_segs m S _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.

(** the Z_OK return through the epilogue, as the statement's zd_ret, with the earlier stores of the switch *)
Lemma ok_to_ret : forall (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    lo W Wa W' (m1 m3 : mem) (P Q' : mem -> Prop) ms,
  dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W' m3 P ms ->
  munch Wa m1 m3 -> wmono psegs m1 m3 -> sub_fp Wa (W ++ [(lo, bv_unsigned sp)]) -> sub_fp W' (W ++ [(lo, bv_unsigned sp)]) ->
  frm0 fc -> (forall m', munch W' m3 m' -> wmono psegs m3 m' -> P m' -> Q' m') ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m1 0 Q' ms.
Proof.
  intros F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W Wa W' m1 m3 P Q' ms
    (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST' & HP)
    MUa WMa SA SB FRM HQ.
  unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
  split; [exact E|]. split; [exact FRM|]. split; [lia|].
  split; [apply (munch_trans _ m1 m3 m'); [eapply munch_weaken; [exact SA | exact MUa] | eapply munch_weaken; [exact SB | exact MU']]|].
  split; [exact (wmono_trans psegs m1 m3 m' WMa WM')|]. split; [exact MI'|]. split; [exact ST'|].
  exact (HQ m' MU' WM' HP).
Qed.

(* ===================================================================== *)
(** ** the switch's tails over srep_at *)

(** the state struct lies outside the image, so apart from configuration_table *)
Lemma state_apart_table : forall X S p, dsk_inv X S p ->
  S + 5968 <= AddrU.d_configuration_table \/ AddrU.d_configuration_table + 160 <= S.
Proof.
  intros X S p DIv. pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & _).
  unfold DS6u.ds6u_SIZE in IS. lia.
Qed.

(** + 0x224 with the state represented: the row, the strategy, the return *)
Lemma dp_set_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s4' s5' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 188, S + 212)] m
               (fun m' => srep_at m' L HA pv z (set_strategy (dp_row Y nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
             s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x228))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS CTAB NLR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (state_apart_table Y S p DIv) as STB.
  pose proof (DS6u.ds6u_max_chain_length _ _ _ _ SC) as F1. pose proof (DS6u.ds6u_max_lazy_match _ _ _ _ SC) as F2.
  pose proof (DS6u.ds6u_level _ _ _ _ SC) as F3. pose proof (DS6u.ds6u_strategy _ _ _ _ SC) as F4.
  pose proof (DS6u.ds6u_good_match _ _ _ _ SC) as F5. pose proof (DS6u.ds6u_nice_match _ _ _ _ SC) as F6.
  unfold Segs6u.s6u_segs in F1, F2, F3, F4, F5, F6.
  apply cell_rw_C4 with (S := S) in F1; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F2; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F3; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F4; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F5; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F6; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  eapply evt_mono.
  { exact (dp_set m F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s4' s5'
             lo S nl st j _ _ _ _ _ _ MI ST LOSP FR S0 SH SS NLR CTAB STB F1 F2 F3 F4 F5 F6). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & H1 & H2 & H3 & H4 & H5 & H6).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  repeat (split; [eassumption|]).
  exact (srep_set_row m m' L HA pv z Y S p gh nl st SAt0 MU WM NLR H1 H2 H3 H4 H5 H6).
Qed.

(** + 0x254 with the state represented: the strategy, the return *)
Lemma dp_same_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' s4' s5' : word)
    (lo pv : Z) z Y S p gh st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 200, S + 204)] m
               (fun m' => srep_at m' L HA pv z (set_strategy Y st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (DS6u.ds6u_strategy _ _ _ _ SC) as F4. unfold Segs6u.s6u_segs in F4.
  apply cell_rw_C4 with (S := S) in F4; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  eapply evt_mono.
  { exact (dp_same m F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
             ra' (Z_to_bv 64 S) s1' s2' s3' s4' s5' lo S st j _ MI ST LOSP FR S0 SH SS F4). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & H4).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  repeat (split; [eassumption|]).
  exact (srep_set_strategy m m' L HA pv z Y S p gh st SAt0 MU WM H4).
Qed.

(** + 0x218 with the state represented: matches := 0, then dp_set_srep *)
Lemma dp_fin_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 ra' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 5928, S + 5932); (S + 188, S + 212)] m
               (fun m' => srep_at m' L HA pv z (set_strategy (dp_row (set_matches Y 0) nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + AddrU.o_deflate_state__matches))
             a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x21c))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS CTAB NLR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (state_apart_table Y S p DIv) as STB.
  pose proof (ds6u_matchesP _ _ _ _ SC) as FM.
  apply cell_rw_C4 with (S := S) in FM; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
  pose proof (proj1 ST) as LO0.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  eapply (dp_fin218 _ m F fc ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
            (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S nl st _ MI S0 SH FM).
  intros m3 MI3 MU3 WM3 HMT3.
  pose proof (srep_set_matches0 m m3 L HA pv z Y S p gh SAt0 MU3 WM3 HMT3) as SAt3.
  pose proof (rw_cells_transport psegs _ m m3 _ _ FR MU3 WM3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS LOSP SPR; repeat split; lia)) as FR3.
  assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -64)).
  { eapply stk_transport_disjoint; [exact ST | exact MU3 | exact WM3 |]. cbn [disjoint_from]. clear - SS LOSP. repeat split; lia. }
  pose proof (ro_cells_transport psegs _ m m3 _ _ CTAB MU3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - STB; repeat split; lia)) as CT3.
  eapply evt_mono.
  { exact (dp_set_srep L HA m3 F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra'
             (Z_to_bv 64 (S + AddrU.o_deflate_state__matches)) (Z_to_bv 64 nl) (Z_to_bv 64 st) lo pv z (set_matches Y 0) S p gh nl st j
             SAt3 MI3 ST3 LOSP FR3 SS CT3 NLR). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & HP).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|].
  split.
  { apply (munch_trans _ m m3 m').
    - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  split; [exact (wmono_trans psegs m m3 m' WM3 WM)|]. split; [exact MI'|]. split; [exact ST'|]. exact HP.
Qed.

(* ===================================================================== *)
(** ** the whole switch over srep_at: + 0x110 / + 0x114 / + 0x254 to the return, srep_at at deflateParams_switch *)

(** everything the switch may write: head[], prev[], matches, the row's fields and the strategy *)
Definition dp_W (S : Z) (p : DSLayout.ds_ptrs) (Y : deflate_state) : list (Z * Z) :=
  [(DSLayout.p_head p, DSLayout.p_head p + 2 * ds_hash_size Y); (DSLayout.p_prev p, DSLayout.p_prev p + 2 * ds_w_size Y);
   (S + 5928, S + 5932); (S + 188, S + 212); (S + 5960, S + 5964)].   (* zlib 1.4: and slid *)

Lemma ok_post_sub : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W W' (m : mem) (P P' : mem -> Prop) ms,
  dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m P ms -> sub_fp W W' ->
  (forall m', P m' -> P' m') -> dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W' m P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP) SB IMP.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_weaken; [exact SB | exact MU]|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST|]. exact (IMP _ HP).
Qed.

Lemma ok_post_pre : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W W1 W2 (m m2 : mem) (P : mem -> Prop) ms,
  dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W2 m2 P ms -> munch W1 m m2 -> wmono psegs m m2 ->
  sub_fp W1 W -> sub_fp W2 W -> dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m P ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP)
    MU1 WM1 S1 S2.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|].
  split; [apply (munch_trans _ m m2 m'); [eapply munch_weaken; [exact S1 | exact MU1] | eapply munch_weaken; [exact S2 | exact MU]]|].
  split; [exact (wmono_trans psegs m m2 m' WM1 WM)|]. split; [exact MI|]. split; [exact ST|]. exact HP.
Qed.

(** a disjunction kept out of lia's sight (lia case-splits every disjunction in context); [unfold dp_hide] to use it *)
Definition dp_hide (P : Prop) : Prop := P.
Local Ltac dp_hide_disj := repeat match goal with H : ?A \/ ?B |- _ => change (dp_hide (A \/ B)) in H end.

(** + 0x114 (the level changes): from level 0 with matches, slide_hash (matches 1) or CLEAR_HASH (matches 2) and
    + 0x218; else straight to the row at + 0x224 *)
Lemma dp_sw_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a3 a4 a5 a6 a7 ra' s4r s5r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 -> ds_level Y <> nl -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r (Z_to_bv 64 (ds_level Y))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
             (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4r s5r s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x114))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsU ()) [] "#Y,yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp%gp%hp%ip%jp%kp'2p'3p'4p'5p'6g0000g000NS10g0010O1pB1!s;%2CS11Q10Q11!s</aS12g003DS13g003bS14Q!s%1g004GS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<!t0$2Q13Q!sK%=O1S1>O1S1?!tC%S1@g004lQ!t>$5XS1A!t5$!t,&BO1Q1<O2!sk'9O1!s8$!s%~1<Q11Q11g006=g007US1C!s6%9;!sA%!s4%:JS1DQ!uD%Eg00:jS1Ff\f^f]f8f7f6f5f4f3O9g00<=S1Gg00=FS1Hf]O2g00>SS1IQ1Hf^f;g00?ZS1Jg00@7S1KQ1;fZ!sL$@aS1LQ!vr%MO2O4g00A?S1NQ1Jf<g00A[S1O!sG&PO2Q!sc%[O2!se$B9S1QQ1Hf`Q1J!sB&\O2Q1M!sE$CDS1Rg00CdS1Sg00DnS1Tg00F8S1UQ!s%7g00FWS1V!wf%WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]f4O2Q1RQ!t&$G6S1^fQO1!s8%Q1^fR!s3/S!s3/T!s3/U!s3/V!s3/]O1g00H@S1_Q1SO1O3!s$24g00H`S1`Q!vP%:Q1O!{71A!s+1AQ1BO1S1aO1S1bO1S1c!ua%dO1!s$,S1eO2f>O2!s}$!vt$]O2f:O2O2Q!t;'g00I:S1ff:!tt$JFS1g!tM'!{F&hg00JcS1i!yi%L;S1jf<O1O2O2O2f?!t//^O2Q!ss%!t43MYS1kf;O1Q1gQ1hQ!su'NeS1lf=!su+@!su/_O2Q!s\%!yA&PCS1mQ1Hfd!vB7A!vB1A!v`7!uK&nO1S1oO1S1p!vR/!s$3S1q!x7'TQ!z+:!s%~!s%~!s%~!s%~!s%i]O1S1rO1S1s!xk?!s$sS1t!sKE!s$~!s$fS1ug00QNO2Q!#4|'S1vO4g00RmS1wQ1Ng00SHS1xf;!~%$f;!}a$AQ!#<v$yO1S1z!~,&SfS1{g00T?S1|!~n%TYS1}f@O1f<O3O1Q!sy$Q1xg00V8S1~fAO1!#3%%!s2$Q1h!#3q$!sQ,f0O2S20g00WYS21f0g00X5S22fC!#4F&!s{,YXS23!sd$lfDO1f1O3S24O2Q21Q24!#3l3!s%5:!v6$25!vG226!s,%7O2O2!#?-$i201ipB1120!t}&20Q!tn&[0S28fD!tn2Q!ti&jfE!ti'9!ti&9Q!t%/!s|%f=Q1FfjflfkfFfEfDfCfBfAO9Q1wg00\PS2!#9R-A!s%7!#6&-oO1S2;!u>%<O!y#92=!sx=!s;'!sc=>fkfGfDfFO6!uk$!xs&]gS2?fCO1fGO3!vG$1Q1xfD!v9&!sL&_3S2@fD!tN$7O1S2AO2Q1x!sX%!#<9$Dg00_SS2BQ1h!sN$!uI$CO2S2DO2Q!s>&PO2S2E!t'$g00`0S2Fflg00aGS2G!wA$B!s{$g00bgS2HfkfDfCg00d;S2IfEfBO2O4!sG%e\S2J!sG$E!sZ'foS2KfE!{3$g00hLS2L!s5,ibS2M!s5,k5S2N!s5,lJS2OfkfC!su,m^S2P!s91o0S2Q!s9010BS2R!s911TS2Sg012mS2Tfm!y7%O5!sC%4DS2Ufk!s;&!uC%15VS2V!wg$CfEO4g016kS2W!sK&3!#=I$!s$Ag018>S2XQ1Hg019DS2Yfkfjfifhfgfffbfaf`f_f^f]f\f[fZfYfXfWfIg01:`S2Z!t;$FO3flQ1@Q1Ff0fofnfIfHg01<3S2[fGfCfBO3!{Z%O9i212m'pB0121OFg01=_S2\g01>fS2]fLg01?mS2^Q1;!#EG+hO!#EG$O2!te$efdfcQ!sJ$fEO2S2_fR!s5%Q1}fFO1O2!sD&B!s0+AO2fQfPfOfNfM!sS'qO2S2`!s4%g01@SS2aQ2aQ2E!zN$5!#4|$qO2O2S2bfKfJ!u}0VfUfTfSOOfk!sx'!#4@4!#A'-!#A@7!#A'$2cO1S2!#DR%S2e!s/'f!}P42S2gfjg01A0S2hQ1<O1S2iflg01ARS2jQ1HO1O7O3f>Q2:Q2=Q2>fmfIfFfH!~$-Q2?fFO1fJ!}{/G!}{-Q2@fGQ!}n6GQ!}V%!}K%Q2FfoQ2GfHO1!{5&Q2HfnfGfFQ2IfHfE!}7&Q2J!s=$H!sK&KfH!#9:$2L!s0+M!s0+N!s0+Ofn!u2$!s\%P!s40Q!s40R!s40SQ2TfpfHfGfF!|X$Q2Ufn!s6&!t_%VfJfG!sY$4Q2W!sA&!|IH!vE-?fGO1fK!vf/H!vf2H!vf7H!vf4pQ2GfIO1fF!vf+ofHfGQ2IfIfF!vf-ofHfI!vf+I!vf+!s0'M!s0+N!s0+OfofG!s\+P!s40Q!s40R!s40!vf$qfIfHfG!vf+o!s6&!vf'K!v[$I!vf%!sA%!vfFQ2XQ1HQ2Yfofnfmflfkfj!~@'!#4,3MQ2Z!t&$JO3fp!#3x'sfrfMfLQ2[fK!x/%fJfIfHO9!#3m&Q2\Q2]fPQ!#3^1l!#3^+!#5M'!#36%IO2S2kfV!#3^+J!#3^,FO2Q2_!~]%fRfQQ2`Q2bfOfN!#6-6OOfoQ2gfnQ2ifpQ!}Y/0!y[,IO1fM!y[/K!y[2K!y[7K!y[4sQ2GfLO1!x-+HfrfKfJQ2IfLfI!y[-rfKfL!y[+L!y[+!s0'M!s0+N!s0+OfrfJ!s\+P!s40Q!s40R!s40!y[$tfLfKfJ!y[+r!s6&!y['NfK!sY$!y[$!sA%!y[G!vP+L!vP2L!vP7L!vP4tQ2GfM!#5b,HfsfLfKQ2IfMfJ!vP-sfL!wj+KfM!vP+!s0'M!s0+N!s0+OfsfK!s\+P!s40Q!s40R!s40!vP$ufMfLfK!vP+s!s6&!vP'O!vE$M!vP%!sA%!vPD!}',sfrfqfp!}3$!#>4+!}31QQ2Z!t$$NO3ft!}'+wfvfQfPQ2[fO!wo%fNfMfL!}'4T!}'3p!}',!~S+!|e&MO2S2lfZ!}',N!}'-JO2Q2k!#<j+!}'&SfR!#346OOfsQ2gfrQ2ift!}'2!yE%N!yE2O!yE7O!yE4wQ2GfP!}d-HfvfOfNQ2IfPfM!yE-vfOfP!yE+P!yE+!s0'M!s0+N!s0+OfvfN!s\+P!s40Q!s40R!s40!yE$x!#@p$!yE+v!s6&!yE'RfO!sY$!yE$!sA%!yEE!vA/P!vA7P!vA4xQ2GfQO1fN!vA+wfPfOQ2IfQfN!vA-wfPfQ!vA+Q!vA+!s0'M!s0+N!s0+OfwfO!s\+P!s40Q!s40R!s40!vA$y!#D5$!vA+w!s6&!vA'S!v6$Q!vA%!sA%!vAB!|^,wfvfuft!|f$!#:m+!|f1UQ2Z!s~$RO3fx!|^+{fzfUfTQ2[fS!w^%fRfQfP!|^4X!|^3t!|^,!~-+!|@&QO2S2mf^!|^,R!|^-NO2Q2l!#:I+!|^&WfV!~g7OOfwQ2gfvQ2ifx!#:c8@fR!y67S!y64{Q2GfTO1!wa+HfzfSfRQ2IfTfQ!y6-zfSfT!y6+T!y6+!s0'M!s0+N!s0+OfzfR!s\+P!s40Q!s40R!s40!y6$|!#=j$!y6+z!s6&!y6'VfS!sY$!y6$!sA%!y6C!v#+T!v#4|Q2GfUO1fR!v#+{fTfSQ2IfUfR!v#-{fTfU!v#+U!v#+!s0'M!s0+N!s0+Of{fS!s\+P!s40Q!s40R!s40!v#$}!#LL%!v#'{!s6&!v#'!ut%U!v#%!sA%!v#@!|5,{fzfyfx!|=$!#9w+!|=1YQ2Z!s|$VO3f|!|5'p+01@f~fYfXQ2[fW!wE%!#NG$!|84\!|83x!|8,!}`+!{r&UO2S2nfb!|8,V!|8-RO2Q2m!#9V+!|8&[fZ!~A7OOf{Q2gfzQ2if|!|83!xw$V!xw3!uO$Q2GfXO1!wM+Hf~fWfVQ2IfXfU!xz-~fWfX!xz+X!xz+!s0'M!s0+N!s0+Of~fV!s\+P!s40Q!s40R!s40SQ2Tp+01A!#<e$!x}+~!s6&!x}'ZfW!s\$!x}$!sA%!x}A!un+AQ2GfYO1fV!un'!xU%XfWQ2IfYfV!uq,!s@'Y!ut+Y!ut+!s0'M!s0+N!s0+O!s_%W!s_+P!s73Q!s73R!s73!v$'B!#IL%!v$&!sM%!s9%!v''[!ux$Y!v'%!sA%!v'>!|$+!{E'}f|!|3$!#9D+!|31]Q2!#Jy$ZO3!v`%!|--Dp+01Cf!{f$[f[!wP%!#KQ$!|14`!|13|!|1,!}\+!{k&YO2S2off!|1,Z!|1-VO2Q2n!#9%+!|1&_f^!~=7O!wV%Q2gf~Q2i!xt&!#C%0!y2$CQ2Gf[O1!zM+!y2$Cf[fZQ2If\fY!y21Cf[f\!y2+\!y2+!s0'M!s0+N!s0+!tZ$CfZ!s_+P!s73Q!s73R!s73!y2'E!#<;$!y2/C!s9&!y2'^f[!s_$!y2$!sA%!y2?!uk+Df\f[Q2If]fZ!uk1Df\f]!uk+]!uk+!s0'M!s0+N!s0+!uk$Df[!s_+P!s73Q!s73R!s73!uk'F!#H@%!uk-D!s9&!uk'_!u`$]!uk%!sA%!uk<!{u0!{4%p+01Bp+01Ap!|1&!#98+!|11aQ2Z!t/$^!|%%E!|%/!vf$Gfaf`Q2[f_!wB%!#JO$!|%4d!|%2!tL$!|++p!}`/!{i&]O2S2pfj!|/,^!|/-ZO2Q2o!#8x+!|/&cfb!~A7!|/%DQ2g!uv$!|2&E!|23!uG$F!#:1$If_f\!y/1Gf_f`!y/+`!y/+!s0'M!s0+N!s0+!tG$Gf^!s_+P!s73Q!s73R!s73!y/'I!#;w$!y//G!s9&!y/'!#3%$`!y/%!sA%!y/=!uO+Hf`fa!uO+a!uO+!s0'M!s0+N!s0+!uO$Hf_!s_+P!s73Q!s73R!s73!uO'J!#G:%!uO-H!s9&!uO'c!uD$a!uO%!sA%!uO:!{V0!za%p+01Fp+01Ep!#7x+!#8f+!{a1eQ2Z!t0$b!{Y%I!{Y/Lp+01KfefdQ2[fc!w#%!#IJ$!{Y4h!{Y6E!{Y0!}D8!{G&aO2S2qfn!{e,b!{e-^O2Q2p!#8T+!{e&gff!}}7!{e%H!{e&G!{e&I!{e3!xz$Jfbfc!xz+d!xz+!s0'M!s0+N!s0+!t,$Kfbfd!xz/!s7/Q!s73R!s73!xz'M!#;9$!xz/K!s9&!xz'f!~E$d!xz%!sA%!xz;!u<%e!u<+!s0'M!s0+N!s0+!u<$Lfcfe!u</!s7/Q!s73R!s73!u<'N!#F:%!u<-L!s9&!u<'g!u1$e!u<%!sA%!u<8!{60!z>%!wn$p+01Ip!{J0!#8#5!{J1iQ2Z!t:$f!{B%M!{B/!ue$OfifhQ2[fg!vv%!#HT$!{B4l!{B6I!{B0!}08!z|&eO2S2rfr!{B,f!{B-bO2Q2q!#7g+!{B&kfj!}f7!{B%L!{B&K!{B&M!{B3Kfg!xs+h!xs+!s0'N!s0+!st$Offfh!xs/!s7/Q!s73R!s73!xs'Q!#:;$!xs/O!s9&!xs'j!}i$h!xs%!sA%!xs9!u0%i!u0+!s0'N!s0+!u0$Pfgfi!u0/!s7/Q!s73R!s73!u0'R!#E-%!u0-P!s9&!u0'k!t}$i!u0%!sA%!u06!z{0!vi%p+01N!wj$p!{70!#7L7p!{7:mQ2Z!tD$j!{/%Q!{//!u9$SfmflQ2[fk!vt%!#GR$!{/4p!{/6M!{/0!}%8!zi&iO2S2sfv!{/,j!{/-fO2Q2r!#71+!{/&ofnp!}Y<!{5%P!{5&O!{5&Q!{53Lfk!xy+l!xy+l!xy/Sfjfl!xy/!s7/Q!s73R!s73!xy'U!#9Y$!xy/S!s9&!xy'n!}R$l!xy%!sA%!xy7!t|%m!t|+m!t|/Tfkfm!t|/!s7/Q!s73R!s73!t|'V!#Cv%!t|-T!s9&!t|'o!tq$m!t|%!sA%3!zu@!ye%p+01!tE$!|T%p!{1'!#73;!{1CqQ2Z!tN$n!{%%U!{%/Xp+01WfqfpQ2[fo!vr%!#FL$!{%4t!{%6Q!{%0!}/8!zc&mO2S2tfz!{%,n!{%-jO2Q2s!#6p+!{%&sfrp!}_H!{5%T!{5&S!{5&U!{53Mfo!y,+p!y,/Wfnfp!y,/!s7/Q!s73R!s73!y,'Y!#9B$!y,/W!s9&!y,'rfo!s_$!y,$!sA%3!{%8Nfq!tp/Xfofq!tp/!s7/Q!s73R!s73!tp'Z!#C0%!tp-X!s9&!tp's!te$q!tp%!sA%3!zu>!yY%p+01V!w:$p!{10!#7,;!{1BfuQ2!tz%r!zu%Y!zu/\p+01[fuftQ2[fs!vd%!#E\$!zu4x!zu6U!zu0!}/8!zW&qO2S2uf~!zu,r!zu-nO2Q2t!#6X+!zu&wfvp!}_T!{%%X!{%&W!{%&Y!{%3Nfs!y,/[frft!y,/!s7/Q!s73R!s73!y,']!#92$!y,/[!s9&!y,'vfs!s_$!y,$!sA%3!zu6!td$\fsfu!td/!s7/Q!s73R!s73!td'^!#BY%!td-\!s9&!td'w!tY$u!td%!sA%3!zi<!yM%p+01Z!vz$p!z}0!#6y;!z}BfyQ2Z!tJ$v!zi%]!zi/`p+01_fyfxQ2[fw!vV%!#E'$!zi4|!zi6Y!zi0!|{8!zK&uO2S2!z7$C!zl,v!zl-rO2Q2up!#6@4!zu&{fzp!}_T!zu%\!zu&[!zu&]!zu3!sL$^fufw!y,/_fvfx!y,/!s7/R!s73!y,'a!#8t$!y,/_!s9&!y,'zfw!s_$!y,$!sA%3!zi4!tQ$`fwfy!tQ/!s7/R!s73!tQ'b!#A|%!tQ-`!s9&!tQ'{!tF$y!tQ%!sA%3!zV:!y:%!v@$!v[$p!zj0!#6Z;!zjBf}Q2Z!tH$z!zV%a!zV/dp+01cf}f|Q2[f{!vA%!#DL$!zV3p!#ff$!zY4]!zY0!|k8!z8&yO2S2wp!#Uk$!zY'z!zY-vO2Q!zz%!#5|7!z_%p!zn%p!}XT!zb%`!zb&_!zb&a!zb3!sv$bfyf{!x~/cfzf|!x~/!s7/!x~'e!#8P$!x~/c!s9&!x~'~f{!s_$!x~$!sA%3!zO2!t>$df{f}!t>/!s7/!t>'f!#A,%!t>-d!s9&!t>&p!vK$|!sb$!tA$!sD%3!z?8!x{%!uu$!v8$p!zS0!#60;!zSFBQ2Z!tI$~!zB%e!zB/hp+01!wZ$!#4?$Q2!t9$@!v;%!#Cb$!zK7E!zK6a!zK0!|`8!z&&}O2S2xp!#Tt$!zK'~!zK-zO2Q!zl%!#5R7!zK,!z`,!}PQ!zN%d!zN&c!zN&e!zN3!sg$ff}p+01@!y$/g!{k%A!y'2!#qG$!sT$f~!y1/g!s?0!y7-Cp!|a,A!y=$!sP03!z\0!tI$!wy$@p+01B!tL2jp!#@^1!tO-h!sB3!tR-D!s=,!s}%!tU'!sV/3!zs6!yT,fp+01ep!{/0!#6M;!{/FFQ2!sL$!tP,C!z|%i!z|/lp+01kp!#4b'!z|&!uF$@!{V'!#Cl,!{07I!{06e!{00!}Q8!s\%!t%$O2S2yp!#Tr$!{3&!tF$!{6-~O2Q!{W%!#5~7!{6,!{K,!~GQ!{6%h!{6&g!{6&i!{63!sX$!y=,D!yW2mp!#8H0!yW/k!sB3!yW-Gp!}A0E!yW+!sV/3!{/-!t?'np!#@Y1!t?-l!sB3!t?-H!t'1F!t?+!sV/3!zn4!yF,!uz$!vB$!{&,!#6|;!{&FJ!zn&!tN,G!z<%m!zn-2!zs$op!#5,'!zn&!#zD$p!{K,!#Ch,!zq7M!zq6i!zq0!}O8!zq,FO2S2zp!#TV$!zq-G!zq,!t\%2Q!{@%!#6L7!zt,!{1,!~HQ!zt%l!zt&k!zt&m!zt3!yD&2!#z%,p!u<$!yD-!vt$!#8v,!yD/K!s^1I!yD+!sV/3!z[+U!t:+!#@O-!sv-L!sb1J!sv+!sV/3!z:1!xj-!{[$!|y$!zN,!#6C;!zNFN!z:&!tL,K!y]$21!z:/4p+02!yt$!#41$!z:&!uB$!uy'p!#C@0!z:7Q!z:6m!z:0!|s8!yk,JO2S2{p!#Sg$!z:-K!z:1GO2Q!za%!#5P7!z:,!zO,!}lQ!z:$20!z:&o!z:%21!z:3!x{$!#gD2!x{/O!sB1M!x{+!#83,!x{$!sX+P!sD1N!sX+!#@--3!yS0!x'+!tY$21!yg1!#5$;!ygFR!yS&!tJ,O!yS%5!yS/8p+027p!~h+!yS&!u@$!uY'p!#BE0!yS7U!yS521!yS/!|49!y+,N!yy%[!yP0O!yP1KO2Q!yw%!#4+7!yP,!ye,!}&Q!yP%4!yP%23!yP&5!yP3!xZ$!vM$!v4,P!xZ+!#6K,!sU%Wp!#=h13Q1wQ!$F@%LQ1!%,Q'2|g01B`S2!us$S!us$1NQ!s5+!$xJ'!sd+x!vG&!sR+!s5+Q!$yk$!sR/g01D>S2~!t'1!s5'Q1OQ18O1S30!s_6E`S31!s_,21Q!s5+!$s\%30O2S3!#>G'!s_'G@S33!t@-!$I-%Q!s;+g01HeS34!sJ+g01JFS35!s[4xg01L0S36!s@1!sC,MRS37!ts17!ts1!$}0%AQ2cO1S3!ue$9O1S3:O2S3;!u3-!t4+g01O5S3<!tC1!$N[%Q!}?%Q!wb&!$Nc+!sF+k!sF9`Q1!$_H%p+01R!x'&J!s3$g01PZS3=O2S3>!${=%!sE$!$}2C!s%1!$oa'3?!$oX3!s$+S3@!tP&!uq,>!vL1bO1S3AO1S3BO2S3C!sO&!u9,g01QkS3D!ua&!uC'Q!s8+!%4l&1S9S3E!vh+O2S3F!uW-3@!sY,!t^/FQ!tC6!wA,!t>+!wS-!%62+Q!#6>$!t?&O2S3G!tA1!sn-!tA,G!tA9k!tA4k!tA8l!tA2H!tA2k!tA6HQ!vy9TYS3I!vy4I!vy3UlS3J!vy0K!vy2I!tC6K!tC,!|V,WQS3L!sq+!sN$!s5'Q!{o-O!}P0Y5S3M!s[1!s5'!|[,O2!s$O!#;o/9!#:L/26p+025p!#<0&!#Bb@!#<0@W!#;o%!#N8+T!#;o$:!#;o-=p+02!us$!#9d&[p!#@M&!#7~&p!#@Y0!#;o6Z!#;o56O!#;o-!uK,!#>U,!#;K+SO2S3Np!#Q`+!#8B%TO!#;r/P!s3/O!#<K$!#As7!#;|+!#<>+!#?XP!#;|$9!#;|%8!#;|%:!$TT2!yA$2|!#:m%UO!#:|/U!#:|>VO!#:|/V!#:|7!#:h%!sR+!s5+Q!#:o4!#:[%!$W6%1!s5,Q!#:_1!#:E%!s{&!#:Z0!sU$4!sE,!#:P$!sQ0x!{`&!s;,!s>+7!tO1!s5'Q!#9{5V!},+!sn,!#9v0T!#9vAT!#9vAUO!#9v,UQ!#9q$O!#3E/!sM&!ti,O!#5x7!#7f$TO!#4X,!s8'!#5r%!#8N$!u@$O2S3P!#8N6T!#3e/3P!#8N=!t9/!v'-!#8N3!t?&O2S3Q!#8N6!tA2Q!#8N=!tA0k!tA8l!tA2R!#8N6!tA2R!vo9I!vo4I!vo2J!vo0S!#8D6!t92S!#8D3!#80%!|L+!s5+!z8/O!{?/M!sV1!s5'!{X/!s$O!t[0!~F%WO!~U0W!~U?!sR+!s5+!~U=!sR%!~U+W!~U<!s{&!~U1W!~U+!sE%!~U%!sQ0!~U'!s;,!~U1!tO,!s5'!~U7W!wC+!sn,!~U1U!~UBU!~UBVO!~U-V!~U&T!~U4V!ti/T!~U>UO!~U3U!~U2W!zd'U!~U7U!zd1U!~U>!t9/!v'-!~U4!t?&O2S3V!~U7!tA2V!~U>!tA0k!tA8l!tA2W!~U7!tA2W!~U>!vo0I!vo2J!vo0X!~U7!t92X!~U;!|L+!s5+!z8/O!{?/M!sV1!s5'!{X/!s$M!#Cg/!#B?'2;p+02:p!#C{/!#Xv@!#C{@[!#Cg%!#c'+X!#Cg$>!#Cg-Ap+02!{W$!#\?$!#Cg%Yp+!#c['!~_$!#Vp,!#Cg6^!#Cg5:O!#Cg-!#FH7!#C3+WO2S3!#y0$!#Cg/X!w;$!sM+TO2Q!#D6$!#X$7!#C]+!#Cr+!#GAP!#C]$=!#C]%<!#C]%>!#C]7!#7Z'YO!#7Z/Y!#7Z>ZO!#7Z/Z!#7Z>!$j6%1!s5,!#7Z9!s{&!#7Z0Z!#7Z'!sE%!#7Z$!sQ0!#7Z&!s;,!#7Z0!tO,!s5'!#7Z6Z!|H+!sn,!#7Z0X!#7ZAX!#7ZAYO!#7Z,Y!#7Z%Z!#7Z3Y!ti/Z!#7Z=XO!#7Z2X!#7Z1!u@$O2S3[!#7Z6X!#3$/3[!#7Z=!t9/!v'-!#7Z3!t?&O2S3\!#7Z6!tA2\!#7Z=!tA0k!tA8l!tA2]!#7Z6!tA2]!#7Z=!vo0I!vo2J!vo0^!#7Z6!t92^!#7Z:!|L+!s5+!z8/O!{?/M!sV1!s5'!{X/!s$M!tY0!}p%[O!~#0[!~#?!sR%!~#+[!~#<!s{&!~#1[!~#+!sE%!~#%!sQ0!~#'!s;,!~#1!tO,!s5'!~#7[!vm+!sn,!~#1Y!~#BY!~#BZO!~#-Z!~#&_!~#4Z!ti/_!~#>YO!~#3Y!~#2[!z6'`!~#7Y!z61`!~#>!t9/!v'-!~#4!t?&O2S3a!~#7!tA2a!~#>!tA0k!tA8l!tA2b!~#7!tA2b!~#>!vo0I!vo2J!vo0c!~#7!t92c!~#;!|L+!s5+!z8/O!{?/M!sV1!s5'!{X/!s$K!#BY/!#A1'2?p+02>p!#Bm/!#_[;!#BmE_!#BY%!#wJ+\!#BY$B!#BY-Ep+02!zD$!#]9$!#BY%]p+!#wz'!~]$!#x=,!#BY6b!#BY5>O!#BY-!#E:7!#B2+[O2S3dp!#zu+!#@U%\!w9$!sM+XO2Q!#C$$!#^X7!#BY+!#Bn'!#F3Q!#BY$A!#BY%@!#BY%B!#BY:!#6u$]O!#7+/]!#7+>!$|4%1!s5,!#7+9!sO%1!#7+0^!#7+'!sE%!#7+$!sQ0!#7+&!s;,!#7+0!tO,!s5'!#7+6^!{r+!sn,!#7+0\!#7+A\!#7+A]O!#7+,]!#7+%e!#7+3]!ti/e!#7+=\O!#7+2\!#7+1^!#3;&f!#7+6\!#3;0f!#7+=!t9/!v'-!#7+3!t?&O2S3g!#7+6!tA2g!#7+=!tA0k!tA8l!tA2h!#7+6!tA2h!#7+=!vo0I!vo2J!vo0i!#7+6!t92i!#7+:!yw&N!s5,!z8/O!{?/M!sV1!s5'!{X/!s$K!tW1!}B$_O!}Q0_!}Q<!sO%1!}Q1_!}Q+!sE%!}Q%!sQ0!}Q'!s;,!}Q1!tO,!s5'!}Q7_!v?+!sn,!}Q1]!}QB]!}QB^O!}Q-^!}Q&j!}Q4^!ti/j!}Q>]O!}Q3]!}Q2_!y`'k!}Q7]!y`1k!}Q>!t9/!v'-!}Q4!t?&O2S3l!}Q7!tA2l!}Q>!tA0k!tA8l!tA2m!}Q7!tA2m!}Q>!vo0I!vo2J!vo0n!}Q7!t92n!}Q;!yw&N!s5,!z8/O!{?/M!sV1!s5'!{X/!s$I!#AU/!#@,'2Cp+02Bp!#Ai/!#]I;!#AiD1c!#AU%!#w@+`!#AU$F!#AU-Ip+0!%9N$!#[1$!#AU%a!vc$p+!#B2&!$4B-!#AU6f!#AU5BO!#AU-!#D67!#A-+_O2S3op!$6w+!#AU%`!w7$!sM+\O2Q!#A|$!#@a,p!#\P'!#AU+!#Aj'!#E/Q!#AU$E!#AU%D!#AU%F!#AU:!#6G$aO!#6V/a!#6V;!%5y$1!#6V0b!#6V'!sE%!#6V$!sQ0!#6V&!s;,!#6V0bO!#6V/b!#6V8b!{D+!sn,!#6V0`!#6VA`!#6VAaO!#6V,a!#6V%p!#6V3a!ti/p!#6V=`O!#6V2`!#6V1b!~e'q!#6V6`!~e1q!#6V=!t9/!v'-!#6V3!t?&O2S3r!#6V6!tA2r!#6V=!tA0k!tA8l!tA2s!#6V6!tA2s!#6V=!vo0I!vo2J!vo0t!#6V6!t92t!#6V:!yw&N!s5,!z8/O!{?/M!sV1!s5'!{X/!s$I!sz-!|f$cO!|{6c!|{+!sE%!|{%!sQ0!|{'!s;,!|{1!s>%!|{+c!|{9c!ui+!sn,!|{1a!|{Ba!|{BbO!|{-b!|{&u!|{4b!ti/u!|{>aO!|{3a!|{2c!y2'v!|{7a!y21v!|{>!t9/!v'-!|{4!t?&O2S3w!|{7!tA2w!|{>!tA0k!tA8l!tA2x!|{7!tA2x!|{>!vo0I!vo2J!vo0y!|{7!t92y!|{;!yw&N!s5,!z8/O!{?/M!sV1!s5'!{X/!s$G!#@Q/!#?%'2Gp+02Fp!#@e/!#[A;!#@eD1g!#@Q%!#t4+d!#@Q$J!#@Q-Mp+02!up$!#Y%$!#@Q%e!va$p+!#A-&!$8j-!#@Q6j!#@Q5FO!#@Q-!#C27!#@&+cO2S3zp!$U6$!#@Q,d!w5$!sM+`O2Q!#@x$!#ZH7!#@Q+!#@f'!#D'Q!#@Q$I!#@Q%H!#@Q%J!#@Q2!#6$,eO!#6$5f!#6$'!%F{$!#6$$fO!#6$5!s;,!#6$0!%G\%1!s5,!#6$6f!zn+!sn,!#6$0d!#6$Ad!#6$AeO!#6$,e!#6$%{!#6$3e!ti/{!#6$=dO!#6$2d!#6$1f!~7'|!#6$6d!~71|!#6$=!t9/!v'-!#6$3!t?&O2S3}!#6$6!tA2}!#6$=!tA0k!tA8l!tA2~!#6$6!tA2~!#6$=!vo0I!vo2J!vo/40!#6$6!t9140!#6$:!yw&N!s5,!z8/O!#6$3!sV,!s5'!{X/!s$G!sx'!|d'g!|d+gO!|d,!s2%1!|d1!s;,!|d1!s>%!|d+g!|d9g!uR+!sn,!|d1e!|dBe!|dBfO!|d-f!|d%41!|d4f!ti-41!|d>eO!|d3e!|d2g!xs'2!|d7e!xs12!|d>!t9/!v'-!|d4!t?&O2S43!|d7!tA23!|d>!tA0k!tA8l!tA24!|d7!tA24!|d>!vo0I!vo2J!vo05!|d7!t925!|d;!yw&N!s5,!z8/O!|d4!sV,!s5'!{X/!s$E!#?d/!#><'2Kp+02Jp!#?x/!#YP;!#?xD1k!#?d%!#q?+h!#?d$N!#?d-Qp+0!%2`$!we$j!#?d%i!v_$p+!#@A&!$4q-!#?d6n!#?d5JO!#?d-!#BE7!#?=+gO2S46p!$gJ$!#?d,h!w3$!sM+dO2Q!#@3$!#XW7!#?d+!#?y'!#C>Q!#?d$M!#?d%L!#?d%N!#?d5!#5i&i!#5i'iO!#5i+!s2%1!#5i0jO!#5i8!%W|%1!s5,!#5i6j!zW+!sn,!#5i0h!#5iAh!#5iAiO!#5i,i!#5i%7!#5i3i!ti-47!#5i=hO!#5i2h!#5i1j!}x'8!#5i6h!}x18!#5i=!t9/!v'-!#5i3!t?&O2S49!#5i6!tA29!#5i=!tA0k!tA8l!tA2:!#5i6!tA2:!#5i=!vo0I!vo2J!vo0;!#5i6!t92;!#5i:!yw&N!s5,!z8/O!#5i3!sV,!s5'!{X/!s$E!sv-!s]$kO!|79!s>%!|7+k!|79k!t}+!sn,!|71i!|7Bi!|7BjO!|7-j!|7&<!|74j!ti-4<!|7>iO!|73i!|72k!xF'=!|77i!xF1=!|7>!t9/!v'-!|74k!zt,>!|77!tA2>!|7>!tA0k!tA8l!tA2?!|77!tA2?!|7>!vo0I!vo2J!vo0@!|77!t92@!|7;!yw&N!s5,!z8/O!|74!sV,!s5'!{X/!s$C!#>x/!#=P'2Op+02Np!#?4/!#Ww;!#?4D1o!#>x%!#>P$p+01l!#>x$R!#>x-Up+0!%9G$!#U_$!#>x%m!v]$p+!#?U&!$18-!#>x522!#>x5NO!#>x-!#AY7!#>Q+kO2S4!uB$8!#>x/l!w1$!sM+hO2Q!#?G$!#V~7!#>x'!#?5+!#BRQ!#>x$Q!#>x%P!#>x%R!#W^8!xb$mO!#5<8!%gH%1!s5,!#5<6n!z&+nO!#5<8l!#5<Al!#5<AmO!#5<,m!#5<%B!#5<3m!ti-4B!#5<=lO!#5<2l!#5<1n!}K'C!#5<6l!}K1C!#5<=!t9/!v'-!#5<3!t?&O2S4D!#5<6!tA2D!#5<=!tA0k!tA8l!tA2E!#5<6!tA2E!#5<=!vo0I!vo2J!vo0F!#5<6!t92F!#5<:!yw&N!s5,!z8/O!#5<3!sV,!s5'!zr,O!#5:AO!{x7oO!{x0o!{x9o!tf+!sV%1!{x4m!{xBm!{xBnO!{x-n!{x&G!{x4n!ti-4G!{x>mO!{x3m!{x2o!x/'H!{x7m!x/1H!{x>!t9/!v'-!{x4o!z],I!{x7!tA2I!{x>!tA0k!tA8l!tA2J!{x7!tA2J!{x>!vo0I!vo2J!vo0!%'J7!t92K!{x;oO!{x0!z82O!{x4!sV,!s5'!zr,O!{vC!#>4-!#<d'2Sp+02Rp!#>H/!#VG;!#>HE3!#>4%!#lE'20!#>4$V!#>4-!tS$Xp!#T/'!#>4$!$1%$!#Sz$!s[%!$,o,!#>466!#>45RO!#>4-!#@m7!#=e+oO2S4!ue$<!#>4-20!w/$!sM+lO2Q!#>[$!#UN7!#>4+!#>I+!#AfP!#>4$U!#>4%T!#>4%V!$0?;7p+021O!#4}-21!#4}722!yk'22O!#4}720!#4}@!sF6!#4}/2!|:+!s3$!#4}%M!#4}22!{y0M!#4}<!wC&!#4},!tP%!#4}+!u@%O2S4N!#4}5!sf%!t9,N!#4}<!t90!v'-!#4}2!t?'O2S4O!#4}5!tA3O!#4}<!tA1k!tA8l!tA2P!#4}5!tA3P!#4}<!vo1I!vo2J!vo0Q!#4}5!t93Q!#4}9!yw'N!s5,!z8/O!#4}2!sV-!s5'!zr,O!#4}B!{J/3!t8+3O!{J91!{JB1!{JB!v1&!{J%2!{J&R!{J4!ti/4R!{J>1O!{J31!{J23!wY'S!{J71!wY1S!{J>!t9/!v'-!{J43!z/,T!{J7!tA2T!{J>!tA0k!tA8l!tA2U!{J7!tA2U!{J>!vo0I!vo2J!vo0V!{J7!t92V!{J;3O!{J0!z82O!{J4!sV,!s5'!zr,O!{HA!#=G-!#;w+Wp+02Vp!#=[/!#Tn;!#=[E7!#=G$!#j$,4!#<j$Z!#=G-]p+02\p!#RV'!#=G%5p+!#RI&!s[%!$&e,!#=G6:!#=G5VO!#=G-!#@$7!#<x'23O2S4!uy$@!#=G/4!w,$!sM+0O2Q!#=n$!#Su7!#=G+!#=\+!#@yP!#=G$Y!#=G%X!#=G%Z!#TU4!x[%5!y=+!'@n%!#4O34!#4OA4!#4OA5O!#4O,5!#4O%X!#4O35O!{K-X!#4O=4O!#4O24!#4O16!|^'Y!#4O64!|^1Y!#4O=!t9/!v'-!#4O36!#34+Z!#4O6!tA2Z!#4O=!tA0k!tA8l!tA2[!#4O6!tA2[!#4O=!vo0I!vo2J!vo0\!#4O6!t92\!#4O:6O!#4O/6!z8+6O!#4O7!sV,!s5'!zr&!ur+!s$;Q!{+55!{+B5!{+B6O!{+-6!{+&]!{+46!u?-4]!{+>5!{+45!{+27!w;'^!{+75!w;1^!{+>5!{+45!{+87!yi,_!{+7!tA2_!{+>5!{+45!{+8!tA-`!{+7!tA2`!{+>5!{+45!{+2!vo+a!{+7!t92a!{+;7!{+17!{++7!{+97!{+17!{++7!{+A!#<S/!#;'+[p+0!#;]$!#<g+!#S5;!#<gE;!#<S%!#g[+8!#;v$^!#<S-ap+02`p!#Pu'!#<S%9p+!#Ph&!s[%!$#T,!#<S6>!#<S5ZO!#<S-!#?47!#<++7O2S4bp!$ZY$!#<S,8O!#<S/4O2Q!#<z$!#R<7!#<S+!#<h+!#@,P!#<S$]!#<S%\!#<S%^!#<S2!#4107!#41A8!#41A9O!#41,9!#41%c!#4139!zD-4c!#41=8O!#4128!#411!'r{%S4d!#4168!|@1d!#41=!t9/!s8+!#415:!~n,e!#416!tA2e!#41=!tA0k!tA8l!tA2f!#416!tA2f!#41=!vo0I!vo2J!vo0g!#416!t92g!#41::O!#41/:!#41':O!#417!sV,!s5'!#41%!ur+!s$9Q!zb59!zbB:O!zb-:!zb&h!zb4:!u^/h!zb>9!zb49!zb2!'yh%S4i!zb79!vq1i!zb>9!zb49!zb8;!yG,j!zb7!tA2j!zb>9!zb49!zb8!tA-k!zb7!tA2k!zb>9!zb49!zb2!vo+l!zb7!t92l!zb;;!zb1;!zb+;!zb9;!zb1;!zb+;!zb?!#;k/!#:C+_p+02^p!#<#/!#QY;!#<#E?!#;k%!#e:+<!#;6$b!#;k-ep+02dp!#OA'!#;k%=p+!#O4&!s[%!#|G,!#;k6B!#;k5^O!#;k-!#>L7!#;D+;O2S4mp!$Us$!#;k,<O!#;k/8O2Q!#<:$!#P`7!#;k+!#<$+!#?EP!#;k$a!#;k%`!#;k%b!#;k;!{1$;!#3gA=O!#3g,=!#3g%n!#3g3=!zc/n!#3g=<O!#3g2<!#3g1>!{v'o!#3g6<!{v1o!#3g=!t9/!s8+!#3g5>!~L,p!#3g6!tA2p!#3g=!tA0k!tA8l!tA2q!#3g6!tA2q!#3g=!vo0I!vo2J!vo0r!#3g6!t92r!#3g:>O!#3g/>!#3g'>O!#3g7!sV,!s5'!#3g%!ur+!s$7Q!z@5!+6e&!uB%!z@&s!z@4>!u</s!z@>=!z@4=!z@2?!vO't!z@7=!vO1t!z@>=!z@4=!z@8?!x},u!z@7!tA2u!z@>=!z@4=!z@8!tA-v!z@7!tA2v!z@>=!z@4=!z@2!vo+w!z@7!t92w!z@;?!z@1?!z@+?!z@9?!z@1?!z@+?!z@=!#;#/!#9W+cp+0!#7C$!#;;+!#P,;!#;;EC!#;#%!#br+@!#:J$f!#;#-ip+02hp!#Mm'!#;#%Ap!#;+&!#;\%!#y:,!#;#6F!#;#5bO!#;#-!#=`7!#:X+?O2S4!}B$L!#;#/@O!#;#/<O2Q!#;N$!#O47!#;#+!#;<+!#>YP!#;#$e!#;#%d!#;#%f!#;#2!#3E0!+A+&!t]$@Q3=O2!#3B3@!yU/!sO$A!sO%!#3L<@O!#3L2@!#3L1B!{['y!#3L6@!{[1y!#3L=!t9/!s8+!#3L5B!~1,z!#3L6!tA2z!#3L=!tA0k!tA8l!tA2{!#3L6!tA2{!#3L=!vo0I!vo2J!vo0|!#3L6!t92|!#3L:BO!#3L/B!#3L'BO!#3L7!sV,!s5'!#3L%!ur+!s$5!ya0B!yaCA!ya4A!ya2!+<K%S4}!ya7A!up1}!ya>A!ya4A!ya8C!xF,~!ya7!tA2~!ya>A!ya4A!ya8!tA,50!ya7!tA150!ya>A!ya4A!ya2!vo'51!ya7!t921!ya;C!ya1C!ya+C!ya9C!ya1C!ya+C!ya;!#:,/!#8]+gp+02!wO$!#:A+!#NG;!#:AEG!#:,%!#`L+D!#9P$j!#:,-mp+02!wr$!#L/$!#:,%!z`$!#Kz$!s[%D!sq,!#:,6J!#:,5fO!#:,-!#<f7!#9^+CO2S5!sO$P!#:,/DO!#:,/@O2Q!#:T$!#MN7!#:,+!#:B+!#=_P!#:,$i!#:,%h!#:,%j!$eq6p+02D!~fCDO!~f3D!~f2F!zu'3!~f7!+Fa053!~f>!t9/!s8+!~f6F!}K,4!~f7!tA24!~f>!tA0k!tA8l!tA25!~f7!tA25!~f>!vo0I!vo2J!vo06!~f7!t926!~f;FO!~f0F!~f+FO!~f8!sV,!s5'!~f&!ur+!s$3!yG9E!yG4E!yG2G!uV'7!yG7E!uV17!yG>E!yG4E!yG8G!x+,8!yG7!tA28!yG>E!yG4E!yG8!tA-9!yG7!tA29!yG>E!yG4E!yG2!vo+:!yG7!t92:!yG;G!yG1G!yG+G!yG9G!yG1G!yG+G!yG9!#9,/!#7]+!v,$!wm$!#9A+!#LM;!#9AEK!#9,%!#]f+H!#8P$n!#9,,31p+030p!#J5'!#9,%!vO%p!#9b+!#rR,!#9,6N!#9,5jO!#9,-!#;f7!#8^+GO2S5!s0$T!#9,/HO!#9,/DO2Q!#9T$!#KT7!#9,+!#9B+!#<_P!#9,$m!#9,%l!#9,%n!#L4<!}d&GO!~L3G!~L2I!yT&!~I6!yo2!sh'H!sh2J!sM&!~g=HO!~g3H!~g8J!}L,<!~g7H!|91<!~g>!tA0k!tA8l!tA2=!~g7!tA2=!~g>!tA/!s8+!~g0!t;&S5>!~g7!t92>!~g;JO!~g0J!~g+JO!~g8!sV,!s5'!~g&!ur+!s$1!x^3I!x^2K!x^DI!x^4I!x^8K!wC,?!x^7I!v01?!x^>I!x^4I!x^8!tA-@!x^7!tA2@!x^>I!x^4I!x^2!t;&S5A!x^7!t92A!x^;K!x^1K!x^+K!x^9K!x^1K!x^+K!x^7!#8E-!#6u,op+02np!#8Y/!#Je;!#8YEO!#8E%!#[++LO3p+032!#8E-5p+034p!#HM'!#8E%!u>$!|2&3p!#o+0!#8E6R!#8E5nO!#8E-!#:~7!#7v+KO2S5Bp!$B:$!#8E,LO!#8E/HO2Q!#8l$!#Il7!#8E+!#8Z+!#;wPOO!w\$!#8E$30!#8E$32!%1?8!}c$K!}c2M!}cDL!}c4L!}c8N!|H,C!}c7L!{51C!}c>L!}c4L!}c8!tA-D!}c7!tA2D!}c>L!}c4L!}c2!t;&S5E!}c7!t92E!}c;N!}c1N!}c+N!}c9N!}c1N!}c+N!}c8!x08M!x04M!x08O!vm,F!x07M!uZ1F!x0>M!x04M!x08!tA-G!x07!tA2G!x0>M!x04M!x02!t;&S5H!x07!t92H!x0;O!x01O!x0+O!x09O!x01O!x0+O!x05!#6k/!#5C'3!#5_$!#7#0!#HK;!#7#ES!#6k%!#Wj+!&mS$36!#6k-9p+038p!#F3'!#6k%Qp!#E~'!#6k$!#jp,!#6k6V!#6k43!vE$!#6k&!#9L8!#6D+OO2S5!wi$\!#6k/PO!#6k/LO2Q!#7:$!#GR7!#6k+!#7$+!#:EP!#6k$5!#6k%4!#6k%6!#H2=!|E%O!}54O!}58!&uq%!#H:2!sk-!ys,!sp'P!sp8R!sp+!}X=P!}X4P!}X8!sr+S5!$tf6!sn%!|E,!$tf=!tA0!s8+!}X0!t;&S5!$tf6!t93!$tf:!sl%!}X,R!}X+R!}X9R!}X1R!}X+R!}X6!wG2!&~+72S!wGF!&}]32!&}]7!sr,S5L!wG7!&|@05L!wG>!&}X32Q!wG2!&}S&5M!wG7!t92M!wG;!&}N02!&}N'2S!wG9!&}I02!&}I'2!&}I3!#5w/!#4O'37!}@$p!#63/!#E};!#63E!&}%%!#T\,!&_c$3!&}%-3=p+0!uN%!#Ce$!#5w%Up!#CX'!#5w$!#fb,!#5w6!&}%53!&}%/!#8X8!#5P+SO2S5Np!$6^$!#5w,!&}%02PO2Q!#6F$!#E+7!#5w+!#64+!#9QP!#5w$!&|w%3!&|w%3:!#Ed7!|L%S!|L8U!|LF!&u[32!&u[72!&u[+5O!|L7!&tH05O!|L>!&u[32!&u[1!t;'S5P!|L7!t92P!|L;!&u[02!&u['2!&u[82!&u[02!&u['2!&u[3!vi9!&mo32!&mo72!&mo+5Q!vi7!&l\05Q!vi>!&mo32!&mo1!t;'S5R!vi7!t92R!vi;!&mo02!&mo'2!&mo82!&mo02!&mo'2!&mo1!#45/!~e+3!}q$:p!#4I/!#CG;!#4IE!&mO%!#PL,!&Q?$3!&mO-3Ap+0!$,I$!#A/$!#45%!}|$!#@z$!#45$!#aj,!#456!&mO53!&mO/!#6n8!#3f+WO2S5Sp!$/l$!#45,!&mO02TO2Q!#4\$!#BN7!#45+!#4J+!#7gP!#45$!&mO%3!&mO%3>!#C->!sx$W!{n4W!{n8!&YO%!#C-3!sk,!yo,!sp'!&fu72!&d%'!|9>!&fN32!&fN1!sl'S5T!|97!&fN05T!|9;!&fN02!&fN'2!&fN82!&fN02!&fN'2!&fN1!v$3!&^v72[!v$F!&^O32!&^O1!sl'S5U!v$7!&^O05U!v$;!&^O02!&^O'2!&^O82!&^O02!&^O'2!&^O/!#39/!}i+3?!zZ$p!#3M/!#@a;!#3ME!&^/%!#Lr,!&B{$3!&^/-3Ep+0!#[V$!#>I$!#39%!}$$!#><$!#39$!#\^,!#396!&^/53!&^//!#5r8!~j,[O2S5Vp!$$x$!#39,!&^/02XO2Q!#3`$!#?h7!#39+!#3N'!#6kQ!#39$!&^/%3!&^/%3B!#@H8!s^$[!{,8]!{,F!&VP32!&VP12!&VP&5W!{,7!&VP05W!{,;!&VP02!&VP'2!&VP82!&VP02!&VP'2!&VP/!uJ9!&NI32!&NI12!&NI&5!'+W62!&NI05!'+W:2!&NI02!&NI'2!&NI82!&NI02!&NI'2!&NI,!}O0!|#+3C!xp$p!}c0!#={;!}cE2!&N%%!#HJ,!&3y$3!&N%-!v+$3Hp!#;c'!}O&!{>$!#;V$!}O%!#WB,!}O7!&N%53!&N%/!#408!}$,_O2S5!~h$!&N%/2!&N%02\O2Q!}v%!#=&7!}O,!}d+!#5%Q!}O%!&N%%3!&N%%3F!#zv>!yg$_!zO4_!zO2!&<#&!zL6!yc2!sh'!&G+12!&E}&!zj:!&F]02!&F]'2!&F]82!&F]02!&F]'2!&F],!ta3!&>j12c!taA!&>C02!&>C'2!&>C82!&>C02!&>C'!sV'!|K2!z{+3G!wl$p!|_0!#;5;!|_E2!&={%!#D`,!%|`$3!&={-!ts$!uP%!#8u$!|K&!z:$!#8h$!|K%!#Qn,!|K7!&={53!&={/!#3+8!{|,c!sL%!&=x/2!&=x02`O2Q!|o%!#:97!|H,!|]+!#3zQ!|H%!&=x%3!&=x%3J!#ry8!yc$c!yc2e!ycA!&5~02!&5~'2!&5~82!&5~02!&5~'!sV'!vS$1gQ!#h&$!+^$%!sj&zg01ZUS5!xs$!%x-'!s5+Q1OQ38O1S5[!tH+!s_$2Ag01\5S5\!s_1!s5'!&tP-!$hQ$8!s@'!'ay$!t@-!$}E,g01]XS5]!sR+a!s_-!,U='!$}v/2!s~2\!s~:_8S5^!s~/2!s~?g01`[S5_!sJ&g01b?S5`Q1J!uZ-!$jh$O!,Up,5a!sl3b\S5b!tq12a!sj/!tK+!uM0!x_%!%}h+!u|+O2S5c!sP/!yo&E!wN,!sF7!#[F$!&-M%!sr+!sM5l!sM-2!sM<!{,%!xd&!,u=$6O1S5dQ!ub+O2S5eO3!uE'5!uE'5e!+S@4O!#>o6Np!#4#-3K!|s$p!#5c&!#?5@!#5c?2l!#5J%!#R=+i!#5J$O!#5J-Rp+03Qp!#3?,[p!#<x&!#Rm%3p!#=+0!#5J6o!#5J5K!#5J/!uK,!#80,!#4~+hO2S5fp!#Uh+!#5M%!%yZ$!sM+e!s3/d!t$%!#>F7!#5W+!#5q'!#93Q!#5W$N!#5W%M!#5W%O!%\c8z!~H&j!#3b0jO1Q!#3Z4!{~&k!#3U0k!#3U;k!#3U1k!~|3!#3P$k!#3P-k!#3P@k!#3P1!sy5^!sy/2!sy@!#3F$kO1Q!#3A-k!#3A&!#341!|K&k!#3/4k!#3/Bk!#3/1!u+$S5g!#3/:!w$%!sF7!#3/$k!#3/,k!#3/<k!#3/,k!#3/<!x>&gQ!#3#'!tn&h!#3#1!vH$h!#3#=!yB5l!yB1l!yB<l!yB2l!yB9l!yB/l!yBAl!yB2l!yB9l!yB/l!yBAl!yB2l!yBAl!yB5l!yBCl!yB2!u+$S5i!yB;!w$%!sF7!yB%l!yB-l!yB=l!yB-l!yB=l!yB4!tn&j!yB2!vH$j!yB;!#9A/!#7q'3Pp+03!#4m$p!#9U&!#H'@!#9U@0!#9A%!#XE+m!#9A$S!#9A-Vp+03Up!#ND'!#9A%np!#Xu+3p!#E}0!#9A533!#9A5O!#9A/!#;z7!#8e+lO2S5kp!#[p+!#9A%!%te$!sM+iO2Q!#9h$!#G57!#97'!#9L,!#<sP!#97$R!#97%Q!#97%S!#977!~G+n!~G1n!~G<o!~G2o!~G9o!~G/o!~GAo!~G2o!~G9o!~G/o!~GAo!~G2o!~GAo!~G5o!~GCo!~G2!u+$S5l!~G;!%xt$!sF7!~G%o!~G-o!~G=o!~G-o!~G=o!~G4!tn&m!~G2!vH$m!~G<!xl130!xl130!xl8!sM%a!sZ-!xl=!sy/\!sy9^!sy/2!sy@!xl$!sE$!xl-30!xl@!tP-!xl'!t/2!xl530!xl1!u+%S5n!xl:!sF%Q!sF7!xl$!sF&!sr,!xl9!sM'2!sM<!#Fn$0!xl3!tn'o!xl1!vH%o!xl9!#83/!#6c+Tp+03Sp!#8G/!#Jg;!#8GE4!#83$!#_%+31!#83$W!#83-!sI$!tX$!#HE$!#83$3!{m$!#_Y%!s[$!#_t,!#8367!#835S!#83/!#:l7!#7d'30O2S5pp!#bT+!#83$3!%~4%!#83&mO2Q!#8Z$!#Id7!#83+!#8H+!#;eP!#83$V!#83%U!#83%W!%?F8!yl$2!}q22!}q93!}q/3!}qA3!}q23!}q93!}q/3!}qA3!}q23!}qA3!}q53!}qC3!}q2!u+$S5q!}q;!%s2$!sF7!}q%3!}q-3!}q=3!}q-3!}q=3!}q4!tn&r!}q2!vH$r!}q:!xC24!xC/4!xCA4!xC24!xC94!xC/4!xCA4!xC24!xCA4!xC54!xCC4!xC2!u+$S5s!xC;!%lf$!sF7!xC%4!xC-4!xC=4!xC-4!xC=4!xC4!tn&t!xC2!vH$t!xC7!#74/!#5d+Xp+03Wp!#7H/!#HZ;!#7HE8!#74%!#X'+5!#6W$[!#74-!xp$!yp$!#FB$!#74%6p!#fE+!sb%!sq,!#746;!#745W!#74/!#9m7!#74+4O2S5up!#i=+!#74%!y=$!sM,!xY$pp!#Ga:!#74+!#7I+!#:fP!#74$Z!#74%Y!#74%[!#747!}H%6!}H/6!}HA7!}H27!}H97!}H/7!}HA7!}H27!}HA7!}H57!}HC7!}H2!u+$S5v!}H;!%mB$!sF7!}H%7!}H-7!}H=7!}H-7!}H=7!}H4!tn&w!}H2!vH$w!}H8!wm28!wm28!wm98!wm/8!wmA8!wm28!wmA8!wm58!wmC8!wm2!u+$S5x!wm;!%ff$!sF7!wm%8!wm-8!wm=8!wm-8!wm=8!wm4!tn&y!wm2!vH$y!wm5!#65/!#4e+!v:$[p!#6I/!#F\;!#6IE<!#65%!z\%p+039!#5X$_!#65-!u7$ap!#DD'!#65%:p!#D7'!s[%!#g9,!#656?!#655[!#65/!#8n7!#5f+8O2S5zp!$$0$!#65,!%dN$!sM+5O2Q!#6\$!#Ec7!#65+!#6J+!#9gP!#65$^!#65%]!#65%_!#FC8!uO$:!|r2:!|r9;!|r/;!|rA;!|r2;!|rA;!|r5;!|rC;!|r2;!{&%{!|r;!%g6$!sF7!|r%;!|r-;!|r=;!|r-;!|r=;!|r4!tn&|!|r2!vH$|!|r6!wD2<!wD/<!wDA<!wD2<!wDA<!wD5<!wDC<!wD2<!uT%}!wD;!%`S$!sF7!wD%<!wD-<!wD=<!wD-<!wD=<!wD4!tn&~!wD2!vH$~!wD3!#56/!#3f+`p+03!w#$!#5J+!#D^;!#5JE@!#56%!#R++=!#4Y$c!#56-fp+03ep!#BF'!#56%!~}$!#B9$!s[%!#c8,!#566C!#565_!#56/!#7o7!#4g+<O2S6!$9N$!#56/!%^[$!sM+9O2Q!#5]$!#Ce7!#56+!#5K+!#8hP!#56$b!#56%a!#56%c!#DE8!uJ$>!|I/>!|IA?!|I2?!|IA?!|I5?!|IC?!|I2?!zY$61!|I;!%`t$!sF7!|I%?!|I-?!|I=?!|I-?!|I=?!|I4!tn&2!|I2?O1Q62!|I4!vn2@!vn2@!vnA@!vn5@!vnC@!vn2@!t~%3!vn;!%Y~$!sF7!vn%@!vn-@!vn=@!vn-@!vn=@!vn4!tn&4!vn2@O1Q64!vn1!#47/!~g,dp+03cp!#4K/!#B`;!#4KED!#47%!#O/+A!#3Z$g!#47-!v;$!|{$!#@H$!#47%!}~$!#@;$!s[%!#_<,!#476G!#475c!#47/!#6p7!#3h+@O2S6!vQ$M!#47/A!#470=O2Q!#4^$!#Ag7!#47+!#4L+!#7iP!#47$f!#47%e!#47%g!#478!u;$B!{s2B!{sAC!{s5C!{sCC!{s2C!z'%6!{s;!%ZP$!sF7!{s%C!{s-C!{s=C!{s-C!{s=C!{s4!tn&7!{s2CO1Q67!{s2!v=2D!v=5D!v=CD!v=2D!tM%8!v=;!%Sg$!sF7!v=%D!v=-D!v==D!v=-D!v==D!v=4!tn&9!v=2DO1Q69!v=/!#30/!}`,hp+03!z^$!#3D+!#@Z;!#3DEH!#30%!#L&+E!~S%k!#30-np+03mp!#>B'!#30%!|w$!#>5$!s[%!#[8,!#306K!#305g!#30/!#5i7!~a,DO2S6:p!#}G$!#30,E!#300AO2Q!#3W$!#?a7!#30+!#3E+!#6bP!#30$j!#30%i!#30%k!#308!#4B$!{B5F!{BCG!{B2G!yR%;!{B;!%N,$!sF7!{B%G!{B-G!{B=G!{B-G!{B=G!{B4!tn&<!{B2GO1Q6<!{B0!u_2H!u_2H!so%=!u_;!sF$Q!sF7!u_%H!u_-H!u_=H!u_-H!u_=H!u_4!tn&>!u_2HO1Q6>!u_,!}y0!|Q,!tJ$kp!~50!#>D;!~5FL!}y&!#Hm+I!}D%o!}y-42p+041p!#<+'!}y&!uX$!#;w$!s[%!#V|,!}y7O!}y6k!}y0!#4Z7!}R,HO2S6?p!#w5$!}y-I!}y1EO2Q!~H%!#=K7!}y,!~6,!#5SP!}y%n!}y&m!}y&o!}y8!zd%J!zd2!%Qw$!za:!%Lu%!sU-K!sU9!zp%K!zp-K!zp=K!zp-K!zp=K!zp4!s8$S6@!zp2KO1Q6@!zp-!uB8L!uB4L!uB?L!uB-L!uB=L!uB-L!uB=L!uB4!s8$S6A!uB2LO1Q6A!uB'!}2/!{b,40p+03op!}F0!#<F;!}FFP!}2&!#Eh+M!|U$43!}2/6p+04!#:-,!}2&!zy$!#9y$!}2%!#Rx,!}27S!}26o!}20!#3k7!|c,LO2S6Bp!#q3$!}2-M!}21IO2Q!}Y%!#;M7!}2,!}G,!#4dP!}2$42!}2%41!}2%43!}28!zG/N!zG4N!zG?O!zG-O!zG=O!zG-O!zG=O!zG4!s8$S6C!zG2OO1Q6!,[>/!ti5P!ti-P!ti=P!ti-P!ti=P!ti4!s8$S6D!ti2PO1Q6!,[h5!z`,44!wQ$!#9$0!#:U;!|DFT!|0&!#Bh+Q!|0%7!|0/:p+049p!#8='!|0&!yw$!#80$!|0%!#Nq,!|07W!|0543!|0/!~i9!{a,PO2S6!z&$]!|00Q!|01MO2Q!|W%!#9\7!|0,!|E,!#3bP!|0%6!|0&5!|0&7!|0>!yn%R!yn-R!yn=S!yn-S!yn=S!yn4!s8$S6F!yn2SO1Q6!/47%!t@9T!t@-T!t@=T!t@4!s8$S6G!t@2TO1Q6GO!,\\1!y^,48!vO$p!{B0!#8Q;!{BFX!{-&!#?u+U!{-%;!{-/>p+04=p!#69'!{-&!xu$!#6+$!{-%!#Jo,!{-7[!{-67!{-0!}g8!z_,TO2S6Hp!#d~$!{--U!{-1QO2Q!{U%!#7X7!{-,!{C,!~`Q!{-%:!{-&9!{-&;!{-?!wR$V!yE-V!yE=W!yE4!s8$S6I!yE2WO1Q6IO3!#@q5!so$X!so4!s8$S6J!so2XO1Q!s;$!z4/!xd+4<!uU$p!zH0!#6U:!zHG\!z4&!#<w+Y!z4%?!z4/Bp+04Ap!#4='!z4&!s`$!#40$!z4%!#G&,!z47_!z46;!z40!|m8!ye,X!#?l$e!z10Y!z11UO2Q!zX%!#5Y7!z1,!zF,!}cQ!z1%>!z1&=!z1&?!#?C>!xq$Z!xq4!%9b$!xn1!%1P%!sJ+!%7+$3g01dA!u++!wD,\p+02<O5!%j>$3ZO1!tE-!#9^$!y~%K!s>$!|R$\!sK&gQ!%L$03!%#`'1!%3,$3^!sP6!v<$!%$M%S6L!t7$Ip+03`!tJ0!ui$!$}X%!$vJ$!/e4%p+03fQ1OQ3?O1S6MO2S6Np!#fQ&!sH'c!&W;$6!#d`$!#8E'!sj$6Nf7!sR'f7f6O2S6P!sN9!'1/'f5f4O2S6Q!sN93!sN+3f!uN$R!sN91!sN+1f0O2S6S!sN7O!tn'!te%c!sE4!te&!t\%!sE5!t\&!tS%!sE5!tS&!tJ%!sE3P!t',f7!sB4!t$+!sB6!s}+!sB4Q!s^-5!sB4!s^,!sB&!s?%R!s?-!$6u5!s$1i222BnpB2122i231B!s1$3i242H!s=%4i251H!s1$5i262P!s=%6i271P!s1$7i282W!s=%8i291W!s1$9!z;3_Q!z3%Tp!{r$!z3-\!z3&U!sM$O!u_1T!|q&!%Af'!%tC&!}i$6KO2S6V!s_9!},%!s_/!s8+!}<6!%<t'S6W!sv:k!sv4k!sv8l!sv2X!uO:I!uO4!s8'!~,0!sp&S6Y!sn7U!v?3!v,%\!sM4!v,2!u\%!sM6!u\1!u3%!sM5!u32!tj%!sM3V!tC5!t|/!sR3!tH3!sR>!tM4!sR<W!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$?!#?H/C!#=}/4@p+04?p!#?a&!#Ft@!#?a@a!#?H%!#TR+!-zg$4D!#?H-Gp+04Fp!#==,[p!#D_&!#U&%3p!#Dk0!#?H6!-{&54@O!#?H-!uK,!#B-,!#>|+]O2S6!t~$j!#?K/!+|`%!sM'Z!s3/Y!#?|$!#F,7!#?U+!#?o'!#C1Q!#?U$C!#?U%B!#?U%D!%?&5!#4u&aQ6M!$0o%O!#54,!+rc$!sG$O!z+0!sE%b!#5m%[!{#&!%Gw'!#5>'^O!#?@0!+^h%S6!xD$b!s{16[!zo&!sn/!s8+!#5M5!st&O2S6]!sv:k!sv4k!sv8l!sv2^!sv9!|H%!u^0I!u^2J!u^0_!sn6!#9J&!#90$`!v[3!v:%!#6%2`!v:3!ui%!sM6!ui1!u@%!sM5!u@2!tw%!sM3\!tC5!t|/!sR3!tH3!sR>!tM4!sR<]!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$?!x63c!{k&a!u8&!%HW/!s8'!{k0!#G0'!~C%!s{16a!u$&!sn/!s8+!{k6!st&O2S6c!sv:k!sv4!s8'Q6LO2S6d!s_9!vB%!%Jx33!%Jx1!uG,e!sn6!vD%`!{T&f!vD3!u{%`!tJ2f!u{3!uR%!sM6!uR1!u@%!sM5!u@2!tw%!sM3b!tC5!t|/!sR3!tH3!sR>!tM4!sR<c!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$=!#>-/!#<^'4Ep+04Dp!#>B/!#Vn@!#>B?3e!#>-%!#bP+!/1<$4H!#>--Kp+04!yc$!#Zp$!#>-%!y/$!#c$%!st$!#Th,!#>-6!/1W54DO!#>--!#@g7!#=R+aO2S6gp!#e{+!#>-%!+ye%!sM'^O2Q!#>U$!#Ux7!#=|+!#>9'!#A`Q!#=|$G!#=|%F!#=|%H!#=|=eQ6MO2!z:&!+o?33!+o?1!#T9$!#Y5%O!z91N!z#&bO!#4S2b!#4S7!+\y%O2S6hp!#S,6!zN&!sv0k!sv8l!sv2i!sv9!{X%!sv/!s8+!#4j/!sp&S6j!sn7O!v9&b!vK4b!vK2!sn+!u+$!#T03!vN3!u}%!sM6!u}1!uT%!sM5!uT2!u3%!sM3k!tC5!uE/!sR3!tH3!sR>!tM4!sR<h!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$=!t;,!{w%g!#=R%l!t6&!%[E'!{5+c!{58!%V#%O2S6!~;$g!t'16l!t]&!sv0k!sv8l!sv2n!sv9!ug%!sv/!s8+!{50!sp&S6o!sn6!uk%d!#<y%p!w{&!s{0D!s{2E!s{0q!sf$!tk2p!v[3!v2%!sM6!v21!ua%!sM5!ua2!u@%!sM3q!tC5!uE/!sR3!tH3!sR>!tM4!sR<m!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$;!#=@/!#;p'4Ip+04Hp!#=T/!#Ta;!#=TD3i!#=@%!#pb+!/?:$4L!#=@-Op+04Np!#R?'!#=@%g!u<$p!}]$3p!#qU0!#=@6!/?U54HO!#=@-!#?y7!#<q+eO2S6rp!#t5+!#=@%!+w$%!sM'bO2Q6!$'}$p!#S^5!#=@+!#=U'!#@rQ!#=@$K!#=@%J!#=@%L!#=@=i!#=@$!y8%!+k^33!+k^73!+gO'!sh$O!~Y6j!#5F%s!yi&fO!#4N2f!#4N7!+[#%O2S6t!sn$!t'16s!zs&!sv/!s8+!#4N/!sp&S6u!sn6!#7;&!#4N$v!}/&!s{0D!s{2E!s{0wp!#6;5v!vS&f!ve4f!ve8!uc-x!sv:!v[1!v2%!sM5!v22!ui%!sM3w!tl36x!un/!sR3!tH3!sR>!tM4!sR<x!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$;!x|3k!zq&y!sc&gO!zq3g!zq8i!x4,z!sn$!u>2y!tm&!sv/!s8+!zq0!sp&S6{!sn6!ts%h!zq&|!w%&!s{0D!s{2E!s{0}!sf$!tk2|!vq&!uc0f!uc8j!uc2~!sv:!v[1!v2%!sM5!v22!ui%!sM3}!tl36~!un/!sR3!tH3!sR>!tM4!sR<~!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$9!#<h/!#;@'4Mp+04Lp!#<|/!#SC;!#<|D3m!#<h%!#gY+!/Ls$4P!#<h-Sp+04Rp!#Q''!#<h%!u:%p!}2$3p!$$40!#<h540!#<h5LO!#<h-!#?I7!#<A+iO2S7!$DV$!#<h/!/M?,!t\%2Q!#=7$!#RJ7!#<h+!#<}'!#@BQ!#<h$O!#<h%N!#<h%P!#<h=m!#<h%!vQ$!+h133!+h173!+e='!sh$O!#3$5n!#T%%I!u|,!#3z-j!#3z1!+Y9%S71!sc$!sx7k!#3z$7!#T~&!s{0D!s{2E!s{0!xq$!#4w17!#?T&!sn/!s8+!#3z5!st&O2S74!sv:k!sv4k!sv8l!sv25!sv9!v[2!v:%!sM33!u=374!v?/!sR3!tq175!sR>!tM4!sR<4!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$9!yK3o!zE/kO!zE3k!zE2!+W^%S76!sc$!sx7l!zE&7!v+&!s{0D!s{2E!s{08!sf$!v-27!ut&!sn/!s8+!zE6!st&O2S79!sv:k!sv4k!sv8l!sv2:!sv9!v[2!v:%!sM38!u=379!v?/!sR3!tq17:!sR>!tM4!sR<9!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$7!#;h/!#:@'4Qp+04Pp!#;|/!#9H2p!#;|M1!#;h%!#eE+!/YZ$4T!#;h-Wp+04Vp!#OS'!#;h%o!u8$p!|\$3p!#|B0!#;h64!#;h5PO!#;h-!#>I7!#;A+mO2S7!#:R$!#;h/!/Y~,!t\%2Q!#<7$!#Pr7!#;h'!#;},!#?BP!#;h$S!#;h%R!#;h%T!#;h<41!#3J-!+dH33!+dH13!+bi%!s`$O!#4A7!#3G$<!{-&nO!#3G2n!#3G04!+V}%S7=p!#4D47<!zv&!sn/!s8+!#3G4!st'O2S7>!sv:k!sv4k!sv8l!sv2?!sv9!vF%n!vX4n!vX1!u^,@!sn7=!u^37>!v`/!sR3!u:17?!sR>!tn27@!sR<>!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$7!yj240!yj&A!u0&oO!yj3o!yj2!+UE%S7!|B$0!u22A!tx&!sn/!s8+!yj6!st&O2S7C!sv:k!sv4k!sv8l!sv2D!sv9!vQ%!u^0I!u^2J!u^0E!sn7B!u^37C!v`/!sR3!u:17D!sR>!tn27E!sR<C!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$5!#:R/!#9&+Up+04Tp!#:f/!#OU;!#:fE5!#:R$!#bW+42!#:R$X!#:R-[p+04!sN$!#M=$!#:R$!#|&$!#M0$O!#xp2!#:R68!#:R5TO!#:R-!#=37!#:''41O2S7!u=$>!#:R-4!+f6$!#:R'nO2Q!#:y$!#N\7!#:R+!#:g+!#>+P!#:R$W!#:R%V!#:R%X!#:R=!+ex$!z2%4!+eB34!+eB14!+_r%!s`$O!#3f53!#3f%G!z+%42O!~v242!~v8!+Tb%O2S7!uh$3!{62G!zS%!sv1k!sv8l!sv2I!sv9!{]$!sv0!s8+!~v0!sp&S7J!sn6!vF+2!vF2!s\+K!v#37H!sY,!tc2K!u[37I!sR>!u727J!sR<H!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$5!yA34!yA&L!t-&3O!yA33!yA8!%/h&2S7M!sn$!u82L!tU&!sv0k!sv8l!sv2N!sv9!u_%!sv/!s8+!yA0!sp&S7O!sn6!yA+3!yA2!s\+P!v#37M!sY,!tc2P!u[37N!sR>!u727O!sR<M!s~6!td-!sR2!s~5!sR2`!ti'!sO5!t5,!s$3!#9X/!#80+!s5$Xp!#9l/!#ME;!#9lE9!#9X%!#_G+6!#8{$\!#9X-_p+04^p!#K,'!#9X%7p+!#Jx&!s[%!#u0,!#9X6<!#9X5XO!#9X-!#<97!#9X+5O2S7!u`$B!#9X/!+bs$!sM+2O2Q!#:#$!#LL7!#9X+!#9m+!#=2P!#9X$[!#9X%Z!#9X%\!#9X=!+b{$!y0&5O!~C3!+a274!+\{'!sh$O!#3E57!#3E%R!ya&6O!~M36!~M8!+R3%O2S7S!t8%!{<1R!zk&!sv/!s8+!~M0!sp&S7T!sn6!~M+6!~M2!s\+!$Yr%!u/1f!u/8j!u/2V!t&,!u42U!v+37S!sR>!u`27T!sR<V!s~6!u5-!sR2!s~5!sR2`!ti'!sO5!t5,!s$3!xp38!xp&!$Zj%47O!xp37!xp89!vg,X!vw%!u61!$[6%!sv0!s8+!xp0!sp&S7Y!sn6!xp+7!xp2!s\+Z!v5&!u/0f!u/8j!u/2[!t&,!u42Z!v+37X!sR>!u`27Y!sR<[!s~6!u5-!sR2!s~5!sR2`!ti'!sO5!t5,!s$1!#8f/!#7>+]p+04\p!#8z/!#KY;!#8zE=!#8f%!#\E+:!#81$`!#8f-cp+04bp!#IA'!#8f%;p+!#I4&!s[%!#q-,!#8f6@!#8f5!1\o&!#5S$!#;G7!#8?+9O2S7!ut$F!#8f/!+_J$!sM+6O2Q!#95$!#J`7!#8f+!#8{+!#<@P!#8f$_!#8f%^!#8f%`!#8f=!+_t$!x]&!+\h34!+\h74!+Yt'!sh$O!~t6;!#L?%!tj$:O!}y3:!}y2!+OE%S7!wU$;O!}y9:!}y2!s\+!$Y$%!t70!s8+!}y6!s_&O2S7_!t&,!tD17^!uy&:!v34:!v38!s{-`!s{>!v127]!sR<_!tO37`!u^/!sR2!s~5!sR2!sO%`!sO7!t5,!s$1!xD3<!xD/;O!xD3;!xD2!+MI%S7a!v>%!xD9;!xD2!s\+!$WV%!t70!s8+!xD6!1az'S7c!t&,!vG2!$X#%!s{1k!s{8l!s{2d!s{>!v127a!sR<c!tO37d!u^/!sR2!s~5!sR2!sO%d!sO7!t5,O!#7f:!#6>+!wi$`p!#7z/!#Ig;!#7zEA!#7f%!#YY+>!#71$d!#7f-gp+04!uG$!#GO$!#7f%?p+!#GB&!s[%!#m+,!#7f6D!#7f5`O!#7f-!#:G7!#7?+=O2S7ep!$@L$!#7f,!+[e$!sM+:O2Q!#85$!#6r,p!#Hn'!#7f+!#7{+!#;@P!#7f$c!#7f%b!#7f%d!#7f=>!}I/!+X234!+X214!+VS%!s`$O!}F9>!}F2!+Ky%S7!$c;%4>O!}F3>!}F8@!|I,g!t&,!{I2!$ci%!s{1k!s{8l!s{2h!s{>!ut%>!v-4>!v-2!uS+i!ss<g!tp37h!v#/!sR2!tG27i!sR3!sO%h!sO7!t5,O!#7'9!ts&?!wi2!+J%%S7!$VO%4?!wi4?!wi8A!vl,k!t&,!uK2!$V{%!s{1k!s{8l!s{2l!s{>!uw%?!wi4?!wi2!uS+m!ss<k!tp37l!v#/!sR2!tG27m!sR3!sO%l!sO7!t5,O!#6P8!#5$+ep+04dp!#6d/!#GQ;!#6dEE!#6P%!#VQ+B!#5s$h!#6P-!to$!xJ$!#E9$!#6P%Cp+!#E+&!s[%!#i&,!#6P6H!#6P5dO!#6P-!#917!#6%+AO2S7np!$:4$!#6P,!+WO$!sM+>O2Q!#6w$!#FX7!#6P+!#6e+!#:&P!#6P$g!#6P%f!#6P%h!#6P9!yx&!+X$14!+S0'!#:I$O!|k3!+WE7!s\'!#lF'A!zJ3!t>+B!t>2!+II%S7!$Xj%4BO!}13B!}18!s_&O2S7p!t&,!{h2o!{?&!s{/!s8+!}10!tV+q!ss;!uy+B!uy8!t^-r!uA37p!sa,!tp2r!tp37q!sR3!sO%p!sO7!t5,O!#6C>C!w;2!+G=%S7!$V<%4C!w;4C!w;8E!u[,t!t&,!uI2!$VA%!s{0!s8+!w;0!tV+u!ss;!w;+C!w;8!t^-v!uA37t!sa,!tp2v!tp37u!sR3!sO%t!sO7!t5,O!#5m6!#4E+!}6%p!#6%/!#EX;!#6%EI!#5m%!#SX+F!#58$l!#5m-op+04np!#C@'!#5m%Gp+!#C3&!s[%!#e?,!#5m6L!#5m5hO!#5m-!#8N7!#5F+EO2S7wp!$49$!#5m,!1mg,!t\%2Q!#6<$!#D_7!#5m+!#6&+!#9GP!#5m$k!#5m%j!#5m%l!#5m@!+Tf14!+H}'k!sD&!|=2!+Rh7!s\'!#5m'E!{E6!s@%F!t>2H!sP&!z=%F!|X4F!|X2!sV&S7x!sw,!|X:F!|X8H!|X,!$Z>%!tD0!s8+!u\6!sa-z!t2,!tL17y!uA37x!sR3!sO%z!sO7!t^,O!#5<<!+N<14I!vb0G!vb4G!vb2!sV&S7{!sw,!vb:G!vb8I!v#,!$ZE%!tD0!s8+!vb6!sa-}!t2,!vb2|!uA37{!sR3!sO%}!sO7!t^,O!#4c4!#3;+mp+04!tb$!#4w+!~C3p!#4wMM!#4c%!#4;$p+04JO3p+050!#4c,5!s8$2p!#AS'!#4c%!~R$!#AF$!#4c$!#a<,!#4c6P!#4c5!1nT+p!#7D:!#4<+IO2S7~p!$-J$!#4c,!1nl,!t\%2Q!#52$!#Br7!#4c+!#4x+!#8=P!#4c$o!#4c%n!#4c$50!#4c@!+P[14K!{g0!+Mi34!+Mi1!sV,!st'!{d:J!{d8L!{%+80!z+&J!{d4J!{d8!sa-1!t2,!tL180!u+&J!u>4J!u>2!su&S82!ss3!sp%1!sp382!u#/O2!un:K!un8M!u3,!$W+%4K!un4K!un8!sa-4!t2,!un2!$WU%!s{0!s8+!un0!su&S85!ss3!sp%4!sp385!u#/O!~s2!}K,51!z<$p!#3//!#@q;!#3/EQ!~s&!#Lx+N!~s%4!~s/7p+056p!#>Y'!~s&!|%$!#>L$!~s%!#\I,!~s7T!~s550!~s0!#5T7!~L,MO2S8!tV$Z!~s0!1p\,!t\%2Q!#3B$!#?x7!~s,!#30+!#6MP!~s$53!~s%52!~s&4!~s;!xr%!+Ku74!+Gf'!xo&!+K:34!+K:7!s^/!t+'!|;:N!tF8P!sf+!zI%N!{;4N!{;2!sX&S87!t#,!{;-!t~+N!t~8!t><87!s^,O!~O;!+EB74Q!sz2O!u:4O!u:2!sX&S88!t#,!u:7O!u:8!t><88!s^,O!}s3!|K+55!y<$!~/0!#>%<!~/FU!}s&!#H~+R!}s%8!}s/!|u$:p!#;i'!}s&!{b$!#;\$!}s%!#Wl,!}s7X!}s64!}s/!#4T8!}L,QO2S89p!#xr$!}s-!1qq,!t\%2Q!~B%!#=07!}s,!~0,!#5MP!}s%7!}s&6!}s&8!}sA!+GH74S!y#2!+Eq34!+Eq1!sX'!s|,!z<7R!z<8T!t;2R!t;4R!t;2!+=B'!s|'!|l&g01eZS8:Q1H!y7'4TQ3=!0Yn$!s>,!#?f%SO!#@\0!+:V$!sR3!uH%!+AB7!sX&!sZ6k!sZ8l!sZ?!ua%S!ua2!tb'!sO-2?!sO'6MO4O!#?4&!}Q/!|%+59!xr$p!}e0!#<_;!}eFY!}Q&!#El+V!}Q%<!}Q/?p+05>p!#:G'!}Q&!{@$!#::$!}Q%!#SP,!}Q7\!}Q68!}Q0!#427!}&,UO2S8!s0$b!}Q0V!}Q1RO2Q!}x%!#;f7!}Q,!}f,!#5'P!}Q%;!}Q&:!}Q&<!}Q/p+039!xU,=p+04V!zz5!$`F%4V!zz2X!zz6>!zz&V!zz8X!zF8!$`4%!sZ5l!sZ?!zz%V!zz2X!zz3>!zz&V!zz3!st/!$bL%4W!uX2Y!uX6!$ax%4W!uX8Y!t|8?!uX&!+>}7!sZ<!uX%W!uX2Y!uX3?!uX&W!uX0!}R0!|&+!xR$5<p!}f0!#<>:!}fG]!}R&!#DK+!%nT$5@!}R/Cp+05Bp!#9~'!}R&!}W,!~/%!#P?-!}R7`!}R6<!}R0!#437!}',YO2S8<p!#m_$!}R-Z!}R1VO2Q!}y%!#;E7!}R,!}g+!#5+Q!}R%?!}R&>!}R&@!#;}1!xP+!$gM%4!/|-14[!z]6!$dQ%4Z!z]8\!z%8!$dY%!sZ5l!sZ?!z]%Z!z]2\!z]3B!z]&Z!z]1!sr/C!u&&!%~;74]!tN8!$e]%4!%}w7!sZ<!u&%!%}[1!sT&!u&-C!u&&[!u&-!|_0!{7+5A!x$$p!|s0!#;L;!|sF!%xj%!#C7,!%a,$5!%xj-5Gp+05Fp!#94'!|_&!zN$!#9#$!|_%!#N',!|_7!%xj55!%xj/!#3@8!|8,]O2S8=p!#hQ$!|_-^!|_1ZO2Q!}-%!#:S7!|_,!|t+!#49Q!|_%!%x`%5!%x`%5D!|_;!$kL%4!/i{74_!yS8F!z/&!%vY74`!sZ:!z/%!%v=1!sT&!z/-F!z/&^!z//!sp/!$eP&_!tL8a!tL8!$e4&!%o51!sT&!tL-G!tL&_!tL+!{S0!z'+5E!vt$p!{g0!#9M;!{gE4!%j7%!#A9,!%S@$5!%j7-5Kp+05!u0$!#75$!{S&!yB$!#7$$!{S%!#Kc,!{S7!%j755!%j7/!~49!{+,aO2S8>p!#cA$!{S-b!{S1^O2Q!{z%!#8T7!{S,!{h+!#3,Q!{S%!%j7%5!%j7%5H!{S;I!yQ&!/W`74c!yQ8!#Lt&!%gt14d!yQ3J!yQ&b!yQ,!sn/!$j>&!%`U14e!sn3K!sn&c!sn&!z?0!xo+5I!u`$p!zS0!#7,;!zSE4!%[6%!#=~,!%Do$5!%[6-5!w6$Np!#4m'!z?&!x-$!#4`$!z?%!#HQ,!z?7!%[655!%[6/!|x9!yp,e!sL%2!z<0f!z<1bO2Q!zc$!#618!z<,!zQ+!}nR!z<%!%[3%5!%[3%5L!z<;!$hm&!/Ds14g!xp3N!xp&f!xp&g01faQ1N!,j?$4lO2S8?Q1!+Fm&!v`+!+4C&!2@w%!&G?$!ws$mf0O2Q21f0!sW0LO2S8@!w<&!zn%1{Q1|Q1?g01g<!t^&Qg01h9S8Af1O1O3Q2hQ1>O1O3O1g01i=S8BQ1>!s%$!sa&iW!sa&RQ8Af2O1O3g01j\Q1>f0O2O3i2:1b!y-$:!x`$!2xc%;1apB112;!#f6$`O3Q8?g01k>!u$,!uo'xQ8@!uK$Q8@g01l1Q1!$IX%g01lZp!#EH33JO4!#Xb'!s@$Q!/X$$qO!#dI'qQ1!0|x4BO1S8C!0|B%8D!s,%EO2S8F!sm$!tB&n:S8G!w=$!#3[,!+&'%1!xL,S!#43%!%?{'f0O2S8HO4i2<1z!v3$<f8!&V=$4lO1p+01FO6!sh,!$h0&!%H++!sR+!y_%!tT4!%7b%1!#[Y2lO1Q8H!|Z%!#[=&!y3'PO2!sL,!wk%012<p!$:{$2!s}&p+01GO6!t#3k!ti2!%BJ%p!#ka&!t6-O!t6+!%?f&!u65n!u6/!+hh/4!-xr34m!uK&!+hQ5!tV+!uA'2E!to&n!uA%H!uA&!t21l!t24l!uV2!%5/&!tA6l!uL<o!uL+!t$-n!u4'3C!tv/B!t7&o!tv%IO6!uj4!t^/!%/{&3C!tH750!x~3!s;$!{u&k!tj-!t1-o!yB-0!vc,fd!tA%50!th%J!x{-!s]$!s|/!%<H34n!u/1!th%!#ql%!vU951!{35f!sa&!#FA452O1O2S8IO!#c9'!ut'!tT,!sa$!w;$!sp+!uW-Q!ti&1!uW%K!{T0f!v9'!tH5!%7q'!vq@!us/!-hX'f!x2/!ux%8IQ!#3L-!$i6%51!u0%4!tz&B!&j\$52!tz%P!#3=-X!vF4!sR+!#3=4!u8$3!w0:2!xy-!&X{&!~,'V!vd+2O!#3=1f!t?&3!tk%Q!vg451!ti23!x|+56!t62U!t6+1O!|o6!u6$4O!#3=6f!uQ-!tJ-3!#3=8f!tV/!}E+S!to&4!uA%R!#3=2!uw,!vW4!uV/!-`h&!tA62!uL<5O!#3=0f!sp&!#3=6P!t7&5!tv%S!#3=+!uj+!t^/!%+%%!#3=5!tH$6O!#3=56!~?&f!tj-!t1-5!yB-6!|d-n!tA&6!th%T!#3=055!s|/4!s|4!'wq1!th%!t3%5!vU:7!{3:6!~Z+k!uZ-!~{-6!}\2!-PT'f!tH/!uL%5!t^&7!uL%U!{I55!u02!$t/'kp!v^3k!sV22!sV0!w6,!#?d$VS8JQ1!'d%'Z!ty+S8!&eu$!+<{$!sD$1zO2S8Lf!#<z$f0!s['[O2S8MO2O2S8N!uI%g01o4S8OQ1NQ8LQ8K!tn%8KQ8M!tG$oOS8P!s{%!tD,Q1_g0206S8QO1Q1DQ8QO1g020bS8RQ11!s3$1@S8S!s3+^S8Tg022BS8U!s;'2mS8Vg023LS8WQ8Wg023lS8Xg024LS8YQ11g0257S8Z!uY$xO2S8[g025ZS8\Q!s<&hO2S8]O4g026AS8^O7g026aQ!t6&Q8XO2S8_g027CS8`f0f2g0285S8ag028OS8bg028oS8cO2S8dQ1|Q!s9$9Of0f!z+$cO3dg02:!3V0$xf1O3S8eO4S8fi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?!#3H&!u'$gf0i2@7__arith!sG$@S8hg02:ZS8i!{$-!sV%j!yQ$x!zY/!s8'!sF$k!s4&!-^q&5!'s3&!3A3,000S8lg02;KS8m!z7$!'C:%59O!'C:/S8nQ8g!sy'!sK':!sK/S8o!#Hr$1x!'D/15!'j0/S8p!tS5qQ8kg02<3S8rg02<OS8s!si0!'fU/S8tf1O3pB0000i2A2Ha!{$$AS8uQ8kQ8r!tx'!tV$8tO2S8v!3C|/AS8wQ!uj&CO2S8x!uV-C!u?,D!s\'S8y!s/'z!t2&!tq&C!tZ,!tT'{!tT1DO2S8|!tL1}Q8!#tJ&AO2S8~!sS%p!#lL&!s`%AO2S9!/O0&2@p!#jW$A!v_491!uC&3BO2S92!uC,3B!uC+!#8~$!sV%3!s/'4!uC03B!uC495!uC03CO2S96!uC097!tL&!wr%!'[m$98!tS,!s>%!'X5%!y8-!s>%!$W\%!uG19!tf0!sO%C!3IE$!tm1:!x`6!sU+!s~0!sU$;!ty&1PO2S9<!tr,!1Ab$!tk%E!vG,=!s/'>!t_01P!tX5?!tX1EO2S9@!tL1A!wm':O2S9B!wm-:!wm,;!tL,C!s/'D!wm1:!tL5E!wm1;O2S9F!tL1G!tL'0O2S9H!tL-0!tL,!vP+S9I!s/'J!tL10!tL5K!tL12O2S9L!tL1M!y;'Zp+05H!y;%N!y;-!s>$I!y;5!s>$J!y;7O!y;1!sO$K!y;7P!y;7!sU'!y;5QQ8!$nX%5H!#6p&9R!y?'!s>'O2Q!#6e/k!tv&!#6e69Sg02=3S9TQ!'_'&5K!t%+UQ5aO2S9V!st&9!1Bi&x!s?&W!s4'!'_j+5M!se+X!sL&Y!tC3Zg02=dS9[!s\,LO!'`H,S9\!#[M&1Q5aQ1xO3S9]O1S9^!s<&9XQ1JQ1gQ5aQ9YO2Q2@Q!t?&O2O!#3M'_g02>ES9`!sC'S9a!x4&!s4%b!#Zk+2@!t],N!u;+c!sO&d!xm%9d!t2&!t0'eg02>lS9fQ!sQ+gQ2!u,'2S9h!#Hc%5a!t00O!t0+i!s]&!/jp%9j!s_$!t0,kg02?SS9lQ!sQ+mQ9]!v='!wA-P!sz+n!sO$!vW$!sm'og02@9S9pQ!sD&S9q!sm,!ti/!1[W&S9r!sm%9r!sm,sg02@_S9tg02A;S9uQ!sL&S9veS9wQ9vQ9!%:x%!t_-x!x?,1h!x?&yO1S9z!s<'k!tI+J!#EE%5`!s</!&28$!{7+!s:,!tj,{Q9!sY3S9|!~%$w!{w3R!sG+}!xH&}!|/0S9~Q9f!sS3:!38Y$!u8$2S:1!#N/&h!t#,!1d9&S:!#Mg%:2!x?1:3Q9l!sS44Q9y!xA-!sD$!1M0/!sd'5Q9p!sF2S:6!sd,!tW+!1B?+!s5'!sk,7Q9tQ9u!sP2S:8eS:9Q:8Q9[p+05W!#>%$::!x+,2A!x+%:;O1S:<!s<%p!#U3$!x#$2AQ5`!s7%!#>P$!#>_%!s5%S:=!wx-:>Q9!sR-S:!#ES&!s4%@!w~/p+05Y!s?&!s'$BQ21Q:A!#?^/S:CQ9f!sQ/DQ2!u''2S:E!ww&2A!sx&Z!sM&F!wr&F!wr2GQ9l!sN/HQ:;!wm+p+05[!34o+!sZ'IQ9p!sA,S:J!sZ,!tC%\!s?$!s0$!s\,K!wY%!sF,S:LeS:MQ:L!|_$!uL$!0sx&S:NQ!|I,!sA$]!|I3!s<,!|I,!s:0S:O!wR/P!|L$!sH2Q!|L4!sG$^!sG+R!|L%:R!|L1:S!|L$!sS2TQ!|A3!sG$_!sG+!#9W%:U!wM2V!|A$!sS2W!|A1!sD$`!|A7X!|A$!sF0S:Y!|A1!sD$!0Sw+!s5'!sk,Z!|A'!sP0S:[eS:\Q:[f4Q8ag02BLS:]g02C2S:^Q!#Lg%O2S:_Q8geS:`O1S:a!vr6b!sy+b!vr&b!sb+cf;Q8aQ:]Q!sz%!{Z%S:dQ:@eS:eO1S:f!|<3d!y]&g!su&g!s]+hfBQ!tW%i!#5q5!0Gs&S:jO2S:k!sc$j!tZ+lfI!tZ0!#;V$S:mQ9beS:nO1S:o!#<E8g!t$+p!#9&$:q!tj&q!sm+rf4Q8rQ8kfPf0f1O!#X#$;S:s!#@e,!#A`,j!#A`'!sL$tfQ!uQ&uQ!#CG-j!#CG9k!#BG-S:vf7!tL&U!tL1wQ8kQ9L!t5'xfV!t5&yQ9If:!s[&Z!s[1z!s[$F!s['{f[!s[&|Q9Cf=!s[&_!s[1}!s[$@!s['~f`!s[%;0Q9=f@!s[&d!s[0;1!v;4\p+066O1O2S;2O2S;3!sx&;4fe!sx&5!vA'!sS,Q!#Lw367!sk%6!vD+;7fC!tU&i!tU18!u2$6!t8'9fj!t8&:Q93fF!s[&o!s[1;Q8kQ8|!s['<fp!s[&=Q8yfI!s[&t!s[1>!ug3!#TB&6!+2N/S;?!y4-;@fu!t&&A!sc&;?O!#Uu86!+/N2!ut+B!#76'6>!{7';C!#761!tU%!#7626!+4m&!#76,!s:+S;D!#76,;E!#76'!sH-F!#7676!+1|&S;G!uE%;G!}f';H!sw'I!#79'!sV-J!#7976!3w3&S;!#_U%;K!#790;L!#79'!sS-M!#7946!+&s'!#79,;N!#79'!sF+S;O!#7946C!sD+P!s8,!sn,Q!t6,!sP,R!sh0D!s>+SQ11!#@h$6F!#5r$;TQ!#@R,6G!#@R16!3iF$!#@R&!s5&S;U!wn/V!#@R$!sC+WQ!#@G36!3fN$S;X!wd&X!#@D0;Y!#@D$!sN+ZQ!#@936I!sB&[!wW&[!wW2\!#@9$!sN+]!#@916J!#@93;^!#@9$!sA&S;_!#@916!3az$S;!sg$K!s_,a!sz&!sF'b!sY,!3_'$S;c!w4%!#9K$6!#OG&S;dQ!#Ik06MO!#Ik56M!|81!s:2!tX,e!#Ik'!sE+S;f!#Ik76!#O=';!#;Z%;g!sv&!st'h!#Ik'!sS-iQ!#I`66!#O%';!#Ny%;!#Ny1;k!#I`'!sS-l!#I`46P!|27m!#I`'!sF+S;n!#I`46!2'H+!s5'!sk,o!t3,!#M&';p!se0!#LL';q!wy'!#=G%6!#Jb'5aO2S;rQ!#T/'!sI+V!sd+s!#TA+5`Q;s!#=i%Q2@!s3,!tg,tQ9!sK+S;uQ!#T996W!t-+v!sR&w!x&&w!#T90;xQ9fQ!sL+yQ!#T%96!1Wl&S;z!sR&{!x-&{!x-2|Q9lQ!sL+}!#S|76!1Mb&S;~!#S|3<0Q9pQ!s?&S<1!#Sw76Z!sh'<!w/&<3Q<!vI,<4Q5`Q!sB+5!se3[!wk0<6Q11f5Q:nO1S<7!uy$!4,p$!#BA&<8f=!#;L$<9!w:+f8!vt$f8!{w&S<:fEQ:eO1S<;!sL,!$4_$f@!#Dy&<<fM!sr&=!sL,H!sL%H!sr+>p-!4/M$_Q!#qF1CSS<?Q11f1O2S<@Q!#qF+D1S<A!#p1+VQ8W!s%$Xg02DUS<B!sB7Q8T!s=9YQ11!#qE&zO2S<Cg02E9S<Dg02E`S<E!sA$5O2S<FO4Q8^O7S<Gg02FCS<H!s{7f3O6S<IO7Q2hQ8WO1Q<GO8Q8_Q8!#pz%!#pn$!#pe$i2B4__x1pB012Bi2C4__p!s4%C!v<'!v^%zf0O2!'YB'z!#A+$1!#a>&B!s+$Cf0Q!,FG&6aO!,FG$!s5,p+03gO3!#qf$i2D3H24!s3$Di2E3H29!s3$Ei2F3H3!s@%Fi2G3H3!s@%Gi2H2r2!s2$Hi2I2q!s2%Ii2J3H4!s3%Ji2K3H41!s3$Ki2L3H40!s3$L!sk'M3H38!s3$Mi2N2r!sR%Ni2O2q!s2%Oi2P3H37!s3$Pi2Q3H36!s3$Qi2R3H35!s3$R!tr'S3H3!uN%Si2T2r!t?%Ti2U2q!s2%Ui2V3H3!tr%Vi2W3H3!t:%Wi2X3H3!sM%X!s+$Ei2Y3H2!tr%Yi2Z1r!s1$Zi2[1q!s1$[i2\3H2!tp%\i2]3H2!tp%]i2^3H2!tp%^!s+$Di2_3H2!tp%_i2`7__sat!tB&`i2a!s7%!wH&ai2b2z!#vV$bi2c!sC&!t]%ci2d!s7&!tK%d!sN'e!s=&!tH%ei2f!s7&!x9%f!sN'g!s=&!t]%gi2h!s7&!v;%!tF+i!s=&!vE%ii2j!s7&!u,%j!sN'k!s=%1!u3%ki2l!s7&!u#%l!sN'm!s=&!u,%mi2n!s7&!vV%n!sN'o!s=&!u>%oi2p!s7&!u>%p!sN'q2H!tX%qi2r2H!sl%ri2s3H1!uA%si2t3H!tV&t!|G%!#OH%dO1O2ei2u3H!un&ui2v3H!ud&vi2w3H!u`&wi2x3H!uV&x!ss%i2y3H!uA&yi2z3H!u=&zi2{3H!u3&{i2|3H!u/&|i2}3H1!w=%}!to'~3H1!tB%~i303H1!tB$30i312H!tA$31i322H!u<$32i332H!tF$!{X&ri342H!t>$34i352H!t=$35i362H!sJ$36i372H!u^$37i382H!tA$!}<&!{8%5i39!w/&!sO%9i3:!s7&!sl%:!sN$!wF%o!s+$!wz%m!s+$!xV%k!s+$!y2%i!s+$!yf%g!s+$!zB%ei3;!ya&!vR$3;!s=$!{/%c!s+$a!s+$`i3<!sO%!}b%3<O5Q!$'\$!$'Y+5[Q8hQ8jQ8lQ8nQ8qQ8uQ8wQ8xQ8zQ8{Q8}Q8~Q91Q92Q94Q95Q97Q98Q99Q9:Q9;Q9<Q9>Q9?Q9AQ9BQ9DQ9EQ9GQ9HQ9JQ9KQ9MQ9NQ9OQ9PQ9QQ9RQ9SQ9VQ9ZQ9\Q9_Q9aQ9eQ9gQ9kQ9mQ9oQ9qQ9sQ!#ip%xQ9{Q9|Q9~Q:0Q:3Q:4Q:5Q:6Q:7Q!#e1$::Q:>Q:?Q:CQ:DQ:GQ:HQ:IQ:JQ:KQ!#a#$:NQ:PQ:QQ:SQ:TQ:VQ:WQ:XQ:YQ:ZQ:\Q:[Q:aQ:cQ:fQ:hQ:iQ:lQ:oQ!#Y5&:sQ:tQ:uQ!#Wx&:wQ:xQ!#WT,:zQ:{Q!#W0,:}Q:~Q!#Vd,;1Q;4Q;5Q!#UF&;8Q;9Q!#Tz,;;Q;<Q!#TV,;>Q;@Q;AQ;BQ;CQ;EQ;FQ;IQ;JQ;LQ;MQ;NQ;OQ;QQ!#Nc$!#NQ$;TQ;VQ;WQ;YQ;ZQ;\Q;]Q;^Q;_Q;aQ!#Jz$!#Jm$;dQ;eQ;fQ;hQ;iQ;kQ;lQ;mQ;nQ;oQ!#FV$!#FD$;rQ;tQ;uQ;xQ;yQ;|Q;}Q<0Q<1Q<4Q!#A{$<6!s+$7Q<8Q<9Q<:Q<;Q<<Q<=Q!#@@:Q!#@1+Q!#@+8Q!#@#9<I!#@&@<FQ<D!#@0%5[!$@^$^O7S<J!#?G-J!#?G<!#??$!#?71f1!$5u$!,]~&Nf!t+%!#?7:!#64&6!'GY$!#?78!s+$D!s+$E!s+$F!s+$G!s+$!'nC$I!s+$J!s+$K!s+$L!sJ-M!s+$N!s+$O!s+$!'nb$Q!s+$R!sz-S!s+$T!s+$U!s+$V!s+$!'n{$!#=Z%!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#=4%!s+$_!s+$`!s+$!#4+$b!s+$!#4>$d!s8-e!s+$f!s8-!#53$h!s8-!#5Q$j!s8-!#5o$l!s8-!#65$n!s8-!#6S$p!s8-!#7A$!#?d$s!s+$t!#Ch'5d!#Ch%!t_%u!s+$v!s+$w!s+$!#:I%!s+$y!s+$z!s+${!s+$|!s+$}!t%-~pB21!#?{$!#6n%!#8W$!#9^%!s2$!#9R%!s+$!#7c$!#:&$!#9@/!s8$!#:Z$!#9&kp!#8w?p!#8l%O4!$?f%8!z\$26!4EB%NQ8L!s@,!#Gk$!s5+Q!$>Z$Q!$?O/\p!$8h$O2S<!$?O32AO2S<Lf0O2S<M!|[%!1NY$S<!$?G%Q!$?B$<LQ<!#^k%<K!sJ$!#:_%!,V=&59O1Q8hQ!$;='!,3V&S<O!#RW%!s>+!$'K2f!sf'1!$'K4<P!$-A%8oO2S<Q!$-:+8p!#cc'!$8w/!s\$R!$,|/!$:1'=O!#dm-<S!$-43<T!$-45<S!te0!sN$U!#=/0!$4N$zO2S<V!$4N,z!tq,L!#T$'<W!s/'X!tt01z!t]5Y!t]08LO2S<Z!tX1[!$1Z&[O2S<\!$1S,[!tL,M!tL,]!s/'^!$1@0[!tL5_!tL1MO2S<`!tL1a!$;Z%!#zI$S<b!sS%!s9$O2Q!$;O1C!#aQ/!tW'c!#@a/!$:5-E!wn%d!$:52F!#l<85GO!$3x4<e!u^1!sO$H!$3x5<f!xj6!sU+!xq5g!#BPG!$6?-M!uE%h!$6?2NO!#qv8O!uE7iQ!$6?4P!uE7jQ!$6?:P!uE7k!$6?+!#bJ'<l!{0'!s>'!$6?7O!}r:mQ9T!$0`'<n!s]&9nO2Q!$5u7!#`;'<o!sZ&p!sy3qQ9[!$0d'<!#`B,<o!#`0+<!~y$@Q!sm&!#`$,<sQ9`!s>'S<t!#`$:!$-;+<u!sR&v!wi%<v!#`$0<wQ9fQ!sL+x!#`$:!$-O+<y!sR&z!#6O%z!#`$0<{Q9lQ!sL+|!$4~8!$-V'<}!#`$4~Q9pQ!s?&S=0!$4y8!#cc'=1!sh%=!#e1+=2!#~P%!sB&S=3eS=4Q=3!$4o+!tP+=5!#il1!t%%!$4Y3!t?'!#il,!s:-!tJ,6!$4Y+!tr,7!$4Y8!#dp'=!#`r$Q=8!zI0S=9!$4Y+!sS,:!#il75!#dl'=!4lA$Q=;!wb1=<!$4N+!sS,=!$4N5!23L/!sd'>!$4N+!#e0'=?!$4N5!#dd&!s5,!sk,@!$4N/!#e6'=AeS=BQ=A!$4N%!$07%=C!#rd-5]Q!$481]!#79%!#7H%!s5%S=!#wT-=E!$48%!sC'F!#rd45^!sB&!#wJ%=G!#89/S=H!$4&%!sN'I!#rd45_!sB&J!wC&J!wC2K!$3w%!sN'L!$3w2`!s?$!w90M!$3w%!sA%S=N!$3w2a!s?$!s0$!s\,O!$3w+!sF%S=PeS=QQ=P!$3w+!$/N'=R!$3w2bO!$3w6b!{g,:b!w#/S!$3e+!$/P'=T!$3e8c!sG+U!w1&U!{X2V!$3e+!sS,W!$3e8!$/6'=X!w;&X!w;2Y!$3e+!sS,Z!$3e5e!{X7[!$3e+!sF'S=\!$3e5f!sD+]!s8,!sn,^!$3h/!sS,_eS=`Q=_Q!$3=7!$0b'=a!vJ&a!vJ&S=bQ!$2t4i!xZ&c!sT&c!{'&S=dQ!$2m7!12$&S=e!sY&e!t/+fQ!$2I:!-#[&S=g!#6\%h!sd&h!#o-&=i!#X:'!$287oO!$28-=jQ!$211o!#?9860!#>9-S=k!#Y7^!$0d7;!tg1lQ!$0W1;!#CA86<!tg1m!#Z4<8kQ<`!t-'nQ;=Q<]!#Z@'8kQ<Z!sC'oQ;AQ<WfLQ!$05$y!$05/=pQ;<fz!#r@$=qQ8yfO!sO&~!sO1rQ!$0^:JO!#Jo-=s!uq/tp+01@!t,&!wd'=s!ut2!sq+KO!$0a8=v!$0a+I!yO+w!$0a2!tX$!$0a3!$R9+!{{+!s:+S=x!#42-y!$0a+!sH,z!$0a8!$Re'={!zw&{!t5&!st'|!$0^+!sS,}!$0^8!$%u'=~!#42%~!#420>0!$0^+!sS+>1!$0^5!#F8&!#42->2!$0^+!#FX'>3!$0^5!$%L&!s5,!sk,4!t3,!$%s'>5!se0!$%='>6Q!$0['Q!#3Y$>7!$0[/R!#<u16R!#<u/!s5+!tN,8!$0X%!s@%S>9!$0X5S!sB&!$]/%>:!#<r0>;!$0X%!sN'<!$0X5T!sB&!030%>=!wQ2>!$0X%!sN'?!$0X2U!#<r3>@!$0X%!sA%S>A!$0X2V!#<r&6V!s\,B!sw&!sC%S>C!sV,!$N:%>DQ!$0U-!#Ce'>E!$0U2XO!$0U6X!|+1!s:0S>F!wE/G!$0X+!sH,H!$0X8!#Ca'>I!wO&I!|+1>J!$0X+!sS,K!$0X8!#Cg'>L!wY&L!wY2M!$0X+!sS,N!$0X5[!|+7O!$0X+!sF'S>P!$0X5!2Bp+!s5'!sk,Q!t3,!$NE'>R!se0!$MN'>!$9a%!$'k+!$K_'5aO2S>T!$0X5!#BJ'>UQ!$0X->!$_n$!x0%!s3+!tg,VQ9!sK+S>W!$0X;!#BU'>!$^J%>Y!x&&Y!#OV0>ZQ9fQ!sL+[!$0X;!#BY'>\!sR&!2F1%>]!x-2^Q9lQ!sL+_!$0X8!#BZ'>`!#OV3>aQ9pQ!s?&S>b!$0X8!#B^'>!$_s$Q>c!sh,d!vk$!$`4%>e!sb3f!wh1fQ!#mr~!#mr0!$-sE!~k%gQ<DQ!$-^+>hQ!$->/>h!#muQQ1NQ2A!$---2A!$--?!vH$!-F_&!s5,!'=o&B!#mu~!#mu~!#mu-i3=!#zi%!#ja$=i3>!s7&!#|L$!vp%bi3?!s=&!#kC$?!s+$<!sC%!s+$!#nb~!#nbm!#iW'iO1!#nb~!#nb~!#nbup!xC,!x`$3=i3@!x`&!tc%@!$$s+!v^$9!|#$Q8hQ<OQ<PQ<QQ<RQ<TQ!#jj1<VQ<XQ<YQ<[Q<\Q<^Q<_Q<aQ<bQ!#gP1<dQ<eQ<fQ!#eaI<hQ<iQ<jQ<kQ<lQ<mQ<nQ<qQ<rQ<sQ<tQ<wQ<xQ<{Q<|Q<~Q=0Q=2Q!#^4$=5Q=6Q=7Q=9Q=:Q=<Q==Q=>Q=?Q=@Q!#Yn$=CQ=EQ=FQ=HQ=IQ=KQ=LQ=MQ=NQ=OQ!#V;$=RQ=SQ=TQ=VQ=WQ=YQ=ZQ=[Q=\Q=^Q!#R%'!#QT$!#Q+$!#PW$!#Ow,!#OT$!#Nz`!#NW$!#M}>!#Mq3!#Me0=pQ;<Q!#MM,=rQ=tQ=uQ=vQ=wQ=yQ=zQ=|Q=}Q>0Q>1Q>2Q>3Q>4Q!#G]$!#GK$>7Q>8Q>9Q>;Q><Q>>Q>?Q>@Q>AQ>BQ!#Cz$!#Cm$>EQ>GQ>HQ>JQ>KQ>MQ>NQ>OQ>PQ>QQ!#?S$!#?A$>TQ>VQ>WQ>ZQ>[Q>^Q>_Q>aQ>bQ>dQ!#:{$!#:a~!#:a3!$%UN30!$%U+>i!#:^-i!$%UY!-ND&Nf!t+%!#:^:!#5@&6!-VO%!#:^~!#:^~!#:^?pB213!vZ$!#:H&pB!#:=~!#:=~!#?['5i!#?[%!#:=~!#:=~!#:=~!#:=%!s+$@!$&9$2!#:-%!1I`$!$&9&<L!s@,!#Cv%!s5'!$%L%!~v[g02FgS>j!#Ful[Q8\!#Fj-k!#Fj$!#GRE3@O2S>l!#GR1m!#3o-k!#3oHS>n!v/'!%M3+f0O2S>o!#GX&3@!s7%!$'2'f1O2S>q!#424S>rf!/8w/5!'6Q+!wN%!'+9&27!#Q:&59!5^<$!tj$@!#_=%!s@%!$/E$>nQ!s}/fp!%@P&!%Hq,!'5s&>!0\s$!sL,f7!t$3f!y4-1!s%-!$Tg3GKS>tQ11Q!s+%!$Ts$4O2S>uf2Q!%GJ%O4f!sA'3O2S>vO4S>w!#9YB!y\:!xh?g02GiS>x!tY$!$Ty$!-{W%2S>yg02HLS>z!y9$]!sG'6O2S>{O3S>|O3!yC2}!y~A!t7&FQ!sz34!tC+~O3S?0O3S?1Q<DQ>y!t&'?2!zG/!ua9?2Q>}O7!zcCi3A4__x2pB013Ai3B4__x3!s4$Bi3C4__x4!s4$C!x;1!%O7%f!,NK%!wb$?!s'$4!{2$?!#iF$Jf0!sG&1O2S?6O2S?7f2O2S?8O!&B<+f!z'&!s@%9O2S?:!sy%;!sG&3!sG&4O2S?<O2S?=!sy%>!#=A43A!s+$!s2%Cf0!{%&=O!#s~&;O!-5>%!s:%k!s:&f5O!$NH$@!%Qg,k!{t22!{t-!{l,!#WZ%s!sV,!sF%!{c:!{X0!uj$?f1Q!{B$?@!{Bv!z+,!$]V%eO2S?AO3S?B!yq$~!yq&!slG>~!zr,>yO3S?CO3S?D!{f0O7S?E!zb+?E!#6'F3A!z6%S?F!z$6!%eq$S?G!#64&?:f0O!v[$H!y_0eO2!vr%I!sL$4f!$1=2!y;0S?Jf0!xE&>!x|+<O1!y5$f=O4!y%2!sE$!%fO,5!'>:35;!yE2!'>4%!t#%!#;h,!y-;!x|$!#5V'S?K!y%Z!#H7:!$bj84O6S?L!xpA!#48$!#\>%7O2S?M!x_+Q!#;f0!zdV!t+/1qO2S?N!#5I'O!zYG?N!sd&8EO2O3S?P!#7;0?QO7S?R!zKM2CS?S!wu-`Q1wf!z<%!0J|'>p!#4x'?:!u-&TQ1NQ8F!#4Q$U!z<;2CS?Vf0!#=%/!-6:%!yC$?!zN+=O1f@!zI4!zk,!z,0!'8k'!%w{%8F!sO,!s?$?SQ!tF/f!s[+!#6$%@!#6$'>O1f;!tF6f!tc&!#>b/?!tF6f!{f-g02HoS?Wp+05!s>$?Q1e!|`&?!%yk0!5h<$dO1O1S?X!3w3'?YO2S?ZQ5dfX!$G'+!%%y'?[!tn$!uI1!$G'4!%$I&!w]-000S?\Q!%[21AO!%[20?]!$?:+!sK+B!sK1!#zU75!-'k2!tH2!$DS0!s\+!-%2/S?_!$?d3?`!$?d5?_!#5F1AS?a!#\'G8!&2Y&AO2S?!$E;,H!$E;4J!#v4/!u?'c!va'!sh$dQ8gQ9!y~'<!$Hk+?e!s/'f!up1A!uY5g!uY0<LO2S?h!uT1i!$FY;N!vX%j!$FY2!,fp%!$FY3!$C:2!tr$k!$FY5Q!$D:5?l!$FY;Q!s~2!sU$m!$ak0!#`&9!$FY-V!uE%n!$FY2WO!$-F75X!uE7o!$FY5Y!uE7p!$FY;Y!uE7q!$FY+!$?7'?!sd'!s>+!}H/=;!tj3sQ!%U^-!#xD'?t!#pa$?!$+O&?t!$F\:!#wD'?!$}]%?w!t33x!#vU-!$>C+!sT%y!#vU+?v!#vC+?w!#v;$!s|&!#v;,?zQ9`!s>'S?{!$Fk;!#xA'?|!sR&!%O^%?}!#v;0?~Q9fQ!sL'@0!$Fk;!#x{'@!$Dn%@!#]Y$Q@!%OW1@3Q9lQ!sL+4!$Fk8!%GL'@5!#v;3@6Q9pQ!s?&S@7!$Fk8!%G@'@8!sh%@8!sh,9!$9S%!sB&S@:eS@;Q@:!$Fk+!tP,<!$Fk2!t%$!$Fk3!t?'!$$&,!s:-!tJ,=!$Fk+!tr,>!$Fk8!%Ho'@!%=/%@?!#8}/S@@!$Fk+!sS,A!$Fk8!#}%'@B!wb&B!wb2C!$Fk+!sS,D!$Fk5!#|l&!w^0E!$Fk+!#}4'@F!$Fk5!#|X&!s5,!sk,G!$Fk/!#}&'@HeS@IQ@H!$Fk%e!#7~$@J!$Fk/fQ!$Fk1f!#8i%!#8x%!s5'!t=,K!$Fh%!s@%S@L!$Fh5!%JI$S@MO2S@N!wM$M!#9i/S@O!$Fk%!sQ'P!$Fk5!#:%%@Q!wC&Q!wC2R!$Fk%!sN'S!$Fk2!$@;$!w90T!$Fk%!$@V%@U!$Fk2j!s?$!s0$!s\,V!$Fk+!sF%S@WeS@XQ@W!$Fk+j!wA+Y!$Fk2kO!$Fk6k!{g1!s:2!tL,Z!$Fz+!sE'S@[!$Fz8!$Ao'@\!{g&\!{g2]!$Fz+!sS,^!$Fz8!275&S@_!wJ&_!wJ2`!$Fz+!sS,a!$Fz5n!{g7b!$Fz+!sF'S@c!$Fz5!/9R'!s5+!sk,d!$Fw/!sP'S@eeS@fQ@e!$Fw76!/4^&S@!%=c%@g!vG&S@h!$Fw462!xf&i!sT&!yW%O2S@j!$Fw762!t/+k!sY&k!t/+l!$Fw:6!1gM&S@m!#6h%n!sd&!$[k$O2S@o!$Fw?68!#=w'12;S@p!$Fw1!sF%!#?W469!#>W-S@q!#v{+{Q:yQ9C!#v{+~Q:|Q9=!#v{+xQ;0Q9I!$Fw@D!tg1r!$Fw2D!#C_86E!tg1s!#wx98kfn!$El/@tQ8kQ?h!t?'ufo!$EB$@vQ?e!#xD+nQ;AQ<]!#xD'=oQ=qQ<W!#xD';<Q=uQ8yfR!t6%p+01D!t91w!$G#;VO!#J#-@x!uy/yp+01E!tc&z!sf&@x!#KP9!$=U$!$G#5@{!$G#+!$\b'@|!$G#2!$\b3!s<,!$G#1!#D2'@}!#47-~!$G#+!sH+A0!$G#8!$?Q'A!xC&A!t5'!st&A2!$G#+!sS,3!$G#8!$?8'A4!#47$A4!#470A5!$G#+!sS,6!$G#5!$\e6A7!$G#+!#F7'A8!$G#5!$\e+!s5'!sk,9!t3,!$?L'A:!se0!#F`'A;Q!$G#'!$[{%A<!$G#/^!#=116^!#=1/!s5+!tN,=!$G#%!$\/%A>!$G#5!$[_%A!#AU%A?!#=-0A@!$G#%!sN'A!$G#5!$[o%A!#AK%A!#AK1AC!$G#%!sN'D!$G#2a!#=-3AE!$G#%!$\:%AF!$G#2b!#=-&6b!s\,G!sw&!sC%SAH!sV,!$W?$SAIQ!$G#-!#AU'AJ!$G#2dO!$G#6d!|+1!s:2!tX,K!$F|+!$?n'AL!$F|8!$?M'AM!wL&M!|%2N!$F|+!sS,O!$F|8!$[0'AP!wV&P!wV2Q!$F|+!sS,R!$F|5g!|%7S!$F|+!$[s'AT!$F|5!/mf+!s5'!sk,U!t3,!sM'SAV!se0!$[o'AWQ!$F|1!/\1/SAX!$F|5!#?c'AYQ!$F|-A!$Es&Q2@!s3,!tg,ZQ9!sK+SA[!$F|;!#@,'A!$E\%A]!x&&]!#Og0A^Q9fQ!sL+_!$F|;!#@7'A!$El%A!3L+%Aa!x-2bQ9lQ!sL+c!#Og77!#@^'Ad!#Og3AeQ9pQ!s?&SAf!#Og771!sh+!$_Z$QAg!sh,!{y$!s?&SAi!sb32!wh1jQ!$3A<Q1!$#F?!$2eE!#ow1?YO2SAkO3SAl!#oq'!#gI>!tP$Nf0!#nX$!se%m!#='%Bf0p+077O!%BI$!$Ed~!$Ed~!$Ed,D!$?Z%!$-@$!s=$3!uM%!$27$!$2IXdp!$,z+!$2I~!$2INp+061!#hb$6!y,'n!$2Q~!$2Q~!$2Q~!$2Q1!s+$Di3E!y@&!u%%EQ?[Q?\Q?]Q?^Q?`Q!#hWI?bQ?cQ?dQ?fQ?gQ!#f_1?jQ?kQ?lQ!#dpI?nQ?oQ?pQ?qQ?rQ?sQ?uQ?xQ?yQ?zQ?{Q?~Q@0Q@3Q@4Q@6Q@7Q@9Q!#]1$@<Q@=Q@>Q@@Q@AQ@CQ@DQ@EQ@FQ@GQ!#Xk$@JQ@KQ@LQ@OQ@PQ@RQ@SQ@TQ@UQ@VQ!#U8$@YQ@ZQ@[Q@]Q@^Q@`Q@aQ@bQ@cQ@dQ!#Pr'!#PE$!#Ou$!#OH$!#Nh,!#NE$!#Mk`!#MH$!#Ln;@tQ@uQ!#LJ`@wQ@yQ@zQ@{Q@|Q@~QA0QA2QA3QA5QA6QA7QA8QA9Q!#FW$!#FE$A<QA=QA>QA@QAAQACQADQAEQAFQAGQ!#Bt$!#Bg$AJQAKQALQANQAOQAQQARQASQATQAUQ!#>P$!#>>$AXQAZQA[QA^QA_QAbQAcQAeQAfQAhQ!#9x$!#9^{!#9X$Al!%Gw&dO2SAoO3SApQ<DQ?B!#9^MQ1JQAm!sj$Q?G!#9]~!#9]~!#9]ApB!#9R~!#9R~!#9RI!x4$n!x4%!#9X&!3No$!#9U~!#9U~!#9U~!#9U5!s+$E!}H4!$/P%!}MI8[Q<DQAo!}4B!#\C&dO2f!%`#$@O!'Kc,fQ?ZQ5dO4g02JFp+05g!$$W%@Q?Y!sZ$!$R<Z!$1BQ!$RSA!$7F$!$0to!#4n%M!$8AHl!w5$!#G{&!$?7Dp!$Se/`!$Sh&Q?G!$0>51J!$7Z$!#C-$q!#6c%!1}I$Q!&lx$Aq!#Lu+!$0N+2C!$-}&p!%G&$p!'1l%31O!$Ee%O4Q8BQ1E!s%$Q!xf&h!xT&A!tA$!70Z,Y!&g-$!7#k'AsO4i3F2bspB013FO2!st6i!st&B!st%As!&t2$3F!'3v/h!yu$p!$/[&ep+05dp+05cp+05_p+05^p+05]p+0!#w,$[p+0!#}?%p+05Xp+05Wp+05Vp+05Up+05Tp!'7S$!sL$!'4b+!5A=$5!5Ib-5lp+05kp!'2j'!'3v$!'2m$@p+05?!s[%!':N,!'3v55!5Ie55!5Ie/!uK-bp+05ap!%8_$!'3R%5B!sL%!5Ib/!&\y$!sJ,?!s3/>!sW%Np+05Mp+05Lp!'7e'!'4$'!'7f,!vKASp+05Rp+05Qp+05!5Io$5!5Io%5!5Io%5!5Io2!x]/k!x]&D!x],Q?FQ!$?#$8!tU$O!#rL&E!$?#$F!$7\5!sE$!&r9-!/2B%!$6X,!/4B1!%NH$!v+%EO!$6H$K!w[$mp!xE-Ip!v$'DO2SAtp+04WO5g02M0SAug02N8SAv!s^$!tV&FQ1OQ8DO1SAwO2Q1YQ28QAtO1!s]$O!sJ$n!s}+F!t2&H!tW&SAxp+04XO5QAuQ!t$%n!t$&G!$7w,A!55P$Ay!$7m%Az!t:&2QAx!t:&P`p+05o!t,+G!t:&!s'$F!'%D$Y!t7/o!t7&H!$90/38!$8{'A{O2Q1!+\~%5G!t6&R1p+060!t%+H!t6&!u'%!t6%Z!t6-60!t6&I!,X9%!%<#&H!sw&SBp+061!sj+I!sw&!zf$HO2SA|p+04[!sz%!y`$!#QX&5J!$;<6!s+%c!u>,}!s1,~!vW%1~QA|!tN&T^SB0!s~&!#?~%5KQAwO2SB!/z2%5LO1f4!$;w+!%4$'B!z5%x!s>,!$;w7!%2l&!#7-,000SB3!$;w2MO!$;w0B4!$;w5N!sK/SB5!#oP9!%RN$!sN,6!tN57!$;}8P!s_18!$503B9!$505B8O2SB:!#9b/ASB;!$<$M!%1d%B<!t#%!s9$!$<$4V!#k5/!uB'=!#S5;!$:n-Z!uI%>!$:n2[!#v585\O!$8O4B?!$:n5]!$8O5B@!$:n;!-c:$BA!vL3B!$:qSb!sp%C!$:q2cO!$:q8d!uH7D!$:q5e!uH7E!$:q;e!tV%F!uH3G!$:t+!$0n'BH!|E'!s>'!|E%:k!te1I!$:l/!#l4'BJ!#dQ$BK!sm&BJ!$:l1!&QS&BL!u`3M!$:Z/!#l9'BN!sW&O!#j6+:p!#i|+BLO2Q:q!#il,BPQ9!t7-Q!$:U;!#kr'BR!sR&S!w_%BS!#il0BTQ9fQ!sL+U!$:U;!#lT'BV!sR&W!#;F$BW!#il0BXQ9lQ!sL+Y!$:U8!$0B'BZ!sO&[!#io-B\Q9pQ!sB+]!$:X8!$/{'B^!sO&_QB^!sk,`!$,7%!sE+aeSBbQBa!$:[+!tV,c!$:[2!$1r3kp!$1r4!s:0SBd!ws/!&E9+!sH-!&E98!$1H+B!$-T%Bg!#7d/SB!&E9+!sS-!&E98!$1H+B!&E9%B!&E91B!&E9+!sS-!&E95!$1U+Bm!wg0n!$:a+!sI,o!$:a5!#p='Bp!s8,!sn,q!$:d/!sS,reSBsQBr!#|Y%!%4x%Bt!#|Y/2Q!#|Y12!#|Y&@i!wP/u!#|O%!$2&%Bv!#|O53!sB&!&DU%Bw!#|O0Bx!#|O%!sN'y!#|O54!sB&!%cE%B!%cE1B{!#|O%!sN'|!#|O25!s?&}!w20~!#|R%!sD&C0!#|R26!s?&!v3$6!s_+C2!$:]'!sI+3eSC4QC3!$,O+!'0T'C5!$,O27O!$,O67!{i1!s:2!tL,6!$,L+!%uI'C7!$,L8!'1F&SC!%c3%C!%c31C9!$,L+!sS,:!$,L8!%v0&SC!%c3%C!%c31C<!$,L+!sS,=!$,L5:!sD+>!wZ/C?!$,O+!sI,@!$,O5!/v1&SCA!s8,!sn,B!$:c-!sS-CeSCDQCC!$:c8!/rh&SCE!vM&E!vM&SCF!$:c5!'05$SC!%ba%C!%ba&SCH!$:c8!$Z='CIO2SCJ!s\$!%Hz&SCK!$:f;!&Zs'CL!#6s$C!$%b%CM!#9p%SCN!$:f@!$8}0CO!$:f2D!#?L8!$8}$SCP!xT,Q!$:isP!tj1R!$:i2P!#CZ86Q!tj%S!tj,T!#l|~!$:4<bO!#H6-CU!uD/VQ!$:&'CU!#IX9!$0X$!sg,WO2SCX!uM,Y!#3_+!$M/'CZ!#3_2!%g'76!%g',!{P+!s:,!|B,[!#3_+!#Ce'C\!#3_8!$2W'C!$'~%C]!sv&!st'^!#3_+!sS,_!#3_8!$2A'C`!#3_%`!#3_1a!#3_+!sS,b!#3_5!#E0'Cc!#3_/d!#3_+!sI,e!#3_5!#Dv'Cf!s8,!sn,g!t9,!sP,h!sh0!$25'CiQ!$:3'!$M7%Cj!#<X/j!#<X2j!#<X&!#3g$!s5'!tN,k!#<b%!$MN%Cl!#<b5k!sB&m!wa&m!#<b0Cn!#<b%!sN'o!#<b5l!sB&p!wW&p!wW2q!#<b%!sN'r!#<b2!tC%SCs!wM0t!#<b%!sD'u!#<b2n!s?&v!s3$!s_,w!s}&!sF'x!sY,o!s9&yQ!$:9-!#A&'Cz!#EY1!$2:$!#EY2!$2P'!#EY,!s:-!tX,!'-V+!$3'+C!'-V8!$2b+C!$]v%C!'-V1C!'-V+!sS,D0!#EV7!$2t'SD!#^c%D1!w\1D2!#EV'!sS-3!#EV47!0QZ&SD4!wf/D!'-N+!sI-!'-N57!0L~&SD7!s8,!sn,8!t9,!sP,9!sh0!$NY'D:Q!$:?07!0>r/SD;!$:?47!#?E'D<Q!$:?-D<!#;V%Q2@!s3,!tg,=Q9!sK+SD>!#OQ:7!#?d'D?!sR&!'m4%D@!#OQ0DAQ9fQ!sL+B!#OQ:7!#?k'DC!sR&D!x4&D!x42EQ9lQ!sL+F!$:?8!#@:'DG!sO&H!x80IQ9pQ!sB+J!$:B8=!sk+K!sO&LQD!&mo+DM!vq$!sB'N!se3!#@]'DO!sI&PQ!$#h[!#sJ:k!#r@'!#ucE!$:j1AwO2O3SDQ!#qj&8!$$1D>o!x}&1Jf!sh%SDR!wc'!$$<-Cp+06dO!&Wl$!$$A~!$$A~!$$A~!$$A~!$$AVx!$$9%=!xD&S!$$<~!$$<~!$$<~!$$<>B2QB3QB4QB7QB9Q!#g7IB<Q!#fQ=B>QB?QB@QBB!#dS0!#dk-!#d_,BCQBDQBEQBGQBHQBIQBKQBMQBOQBPQBQQBTQBUQBXQBYQB\QB]QB`Q!#]6$BcQBeQBfQBhQBiQBkQBlQBnQBoQBqQ!#Xg$BtQBuQBvQBxQByQB{QB|QB~QC0QC2Q!#U;$C5QC6QC7QC9QC:QC<QC=QC?QC@QCBQ!#Po'!#PB$!#Or$!#OB$!#Nb,!#N?$!#Mb?xQ:|Q9I!%YJ<!#M?$!#Lb~Q@wQ!#L/$CYQCZQC[QC\QC^QC_QCaQCbQCdQCeQCgQ!#G+$!#Fr$CjQCkQClQCnQCoQCqQCrQCtQCuQCwQ!#CC$!#C6$CzQC{QC|QC~QD0QD2QD3QD5QD6QD8Q!#>q$!#>_$D;QD=QD>QDAQDBQDEQDFQDIQDJQDMQ!#:;$!#9vu!%>JGg02V7SDTQ!%=a$13Q1oO1O3!%FH$!s>,;O3SDU!%6A&DV!#:yH!t4%DQQAo!sw&U!#:nM1!%>1%!7K:'SD!#j}$JQDR!$7$$!'\z+!#:~3\!#:~~!#:~~!#:~~!#:~~!#:~]JQDS!x?,!#:y~!#:y~!#:y~!#:y;O7Q1m!#~x'B!8Cj%g02VZSD!+m'&!$##'O2O1!$57+O4Q!$#\'3!$#\%LQAzO2SDY!%?-%M!$#\0!&3h'DZ!#@$&!s>'!$#\7!'6%+!}]+000SD!&YA&B5O2SD!&YA,B6!#\W'!#}^/!s\$]!#~j8QO!#\q-D^!#y%3D_!#y%5D^O2SD`!#3G/ASD!%;lN!&0t%D!%;l,U!#~j4W!#Wl/!uB'c!#~jG[!uI%!&Z53\!#b6,!#}X/!t&$!&Y~6^!#|95D!&Y~<^!tG%g!v=3h!#~[Sc!sp%i!#~[2d!u9/F!u93j!#~L5f!u97k!#~L;f!tG%l!u93m!#~L+!#`o'D!&Y%&!s>+!&Yu7e!{5:oQ9TQ!#}V&Dp!{2'N!#~Q1!#|F&Dq!sg3rQ9[!#}_'Ds!#V6+BR!#U|+DqO2QBS!#Ul-tQ9!s}-!':]0BW!v~%BW!#UO1vQ9f!#}$'Dw!#UO2!#|U&Dx!#U=%x!#U=1yQ9l!sL,z!#U=/!#|J&D{!#U'/|Q9p!sB,!':a,=hQ=!$h,+D~!&X[&!$h0%E0eSE1QE0!#}9+!#|&'E2!#}92lO!#}96!#{e&O2QBg!v[-E3!#}#+!#|1'E4!#^O/Bj!vb&j!xf0SE5!#|m+!#{w'E6!#|m8!#{W'E!$FQ%E7!vp1E8!#|m+!sS,9!#|m5!#aS'E:!v~/E;!#|m+!sI,<!$qS5!#a0'E=!s8,!sn,>!#|m-!sS-?eSE@QE?!#g;%!#|#%EA!#g;/3!#g;23!#g;&Bw!w>/B!#g1%!#|%%EC!#g1/B!&l9%Bz!#f|0ED!#f|%!#{t%EE!#f|5!#{Y%E!'dw%E!'dw1E!'dw%!sN+!'dw2!#{^&EI!v}0J!#f|%!sD'K!#f|27!s?&L!s3$!s_,M!#|`+!sI'NeSEOQEN!#p#+!#{T'EP!#p#28O!#p#6!+-++QC8!vx/Q!#op+!#{['ER!{80C;!#fO%;!{82!'dY+!#{I+E!'dY8!#{%+E!'dY%E!'dY1E!'dY+!sS-!'dY5!#{%+EX!w90Y!#o^+!sI,!&X[,C!+eH%6<!z~/[!#|,/!#bI'E\eSE]QE\!#|,8!#b+'E^!v;%E^!v;&SE_!#|,5!%%c$SE`!sT&!%$o$O2SEa!#|,8!'Y0'E!'e'%E!'e''Ec!#|&;!'W9'E!$wX%E!&XI%Ee!#7x%SEf!#|&4!#{8%12;SEg!#{s2EO!#{s8FO1O2SEh!x0,i!#{sg!#{%%!t[$j!#{d2Q!#{d9R!t[%k!t[,l!#{d~!#{d,!#zY%!t}$m!#{E,W!tv2!#{E'dO!#ER-EnO2SEo!u-,p!~D,!#z9'Eq!~D3c!~D8c!~D-]!~D/r!~D,!#@O'Es!~D1!zY&C`!~D2t!~D,!#z-'Eu!~D9!#yf'Ev!~D&v!~D2w!~D,!sS,x!}[-h!~20y!~2,!#yz'Ez!sU-!#K,%6g!~2/{!v1,!#z@'E!#:t'!s>$!$@-'E}Q!#zX'!#y`%E~!#:C/k!#:C2k!#:C&Cm!w'-F0!#:C%!#yb%F1!#:C/C!%}=%Cp!#:C0F2!#:C%!#yU%F3!#:C5!#y:%F!%9y%F!%9y1F5!#:C%!sN'6!#9d+Cx!vo/F7!#:6%!#yS%F8!sP-yp+06o!sR,9!uf&!#yl%F:!#:\'70!s9&!%9B%!#4c$!#xs+F!%T72!#x@$!#z#31!zo-!%>--F!%T$+!#xz+F!%T$0D!~h&D1!zo1F?!#y^+!#xh'F@!#y^8!#xH'FA!vy&A!vy2B!#y^+!sS,C!z@,D9!v~0D!#yL+!#x\'FE!sU-:!sD&5!zo-FF!v1,!#xz'FGQ!#y:-!$;k'FH!w:&!#x%&FI!#Is+D?!#xq0!#wR$O2QD@!v}/JQ9!sC+SFK!#I{/DD!vv&D!#I{0FLQ9f!#wR'FM!#I{2!#w#&FN!vh&N!vh2OQ9l!sL,P!#IH+DN!va0QQ9p!#w0'FR!sN-PQDO!sN,S!uX$!#w5%FTQ!#wX1!#<0'F!&V`%FVQ!#wX~!#wXTzO2O3SFW!#wX\zO2SF!$5R'!#cX-D!#6`$!#wX~!#wX~!#wX~!#wX~!#wXd>!xD&Y!#wX~!#wX~!#wX~!#wX>DZQD[QD\QD]QD_Q!#_}IDbQ!#_?=DdQDeQDfQDh!#wXGDiQDjQDkQDmQDnQDoQDpQDrQDsQDtQDuQDvQDwQDyQDzQD|QD}QD~Q!#WU$E2QE3QE4QE5QE6QE8QE9QE;QE<QE>Q!#SR$EAQEBQECQEDQEEQEGQEHQEJQEKQEMQ!#P3$EPQEQQERQESQETQEVQEWQEYQEZQE[Q!#LB'!#Km$!#KE$!#Jp$!#J8,!#I|$!#IG?!#wXC!#I3$!#HV~Q@wQ!#HB$EpQEqQErQEsQEtQEuQEwQExQEyQEzQE{Q!#D+$!#Cr$E~QF0QF1QF2QF3QF5QF6QF7QF8QF9Q!#@t$!#@g$F<QF=QF>QF?QF@QFBQFCQFDQFEQFFQ!#=7$!#<}$FIQFJQFKQFLQFMQFOQFPQFQQFRQFSQ!#:;$!#9vu!#vUPFW!#vUX!#vC'FX!#vC>Dp+06]!#9i~!#9i~!#9i~!#9i~!#9i]JQFY!#vC~!#vC~!#vC~!#vCQ3QDY!%+B%!#v>+!#ua&!#v>2g02WdSFZ!sb&4!#vC%MQA{O2SF!#i%&!$vy1!'&7'F\!#>k&!s>'!#vC7!'%<&!}]-000SF]!#vC&6O2SF^!#vC,8!#WU'!#u7/!s\$_!#vC8RO!#Wo-F`!#px3Fa!#px5F`O2SFb!#3G/ASFc!#vCM!'#[%Fd!t#%p!+{B%!#vC':=!u83e!#v9G\!u?%f!#v92]!#\c,!#u6/!t&$g!#v95_!#s~5Fh!#v9;_!tG%i!v33j!#v9Sd!sp%k!#v92e!u9/l!u93l!#v95g!u97m!#v9;g!tG%n!u93o!#v9+!#\+'F!#uE&!s>+!#v97f!{':qQ9T!#uP'F!t[':p!#v92!#t]%Fs!sg3tQ9[!#uY'Fu!#v9,V!#SD+FsO2QBW!#S<-vQ9!s}-w!#S<0!%pI%Dx!#S<1xQ9f!#uQ'F!+1S0B!%zz%B!%zz1FzQ9l!#uS'F{!#v-/!#u?%!#S9/|Q9p!#uX'F}!$t[8!#s|'F!+1M%G0QF~!sk+G1!#j$%!sE+2eSG3QG2!#vH+!#uK'G4!#vH2!t+$!#vH3!tB'O2QBj!vj-G5!#vH+!tf+G6!#[#/E7!#i2%7!#[#0G7!#vH+!#uR'G8!#[#/B!$Z'%B!$Z'1G9!#v6+!#uM'G:!#v64!#tx'!w-/G!#v3+!#u@+G!#v36!#]K'G=!s8,!sn,!#v30!sS,?eSG@QG!#v3&!#uE%G!#v304!#bn24!#bn&Bz!w%/!#v3&!#uT%G!#v30EF!v|&F!#bn0G!#v3&!#uG%G!#v30C!$YF%C!$YF1GF!#ba%!#uG%GG!#u~2!#t|$!vm0H!#bk%!#u?%GI!#u{28!s?&J!s3$!s_,!+[z+!sI+LeSGMQG!+[z+!#t~+G!+[z2!#t]$!#j]3!'hu+QC;!vh/O!#j]+!#u?'GP!zk1!$h}%E!'No1GQ!#j]+!#u,'GR!zk0C!#bZ%C!#bZ1GS!#jK+!#u$'GT!#ui5<!zk7U!#jZ+!#u,'GV!sd,E!-sx%6=!zY/W!#uf/!#u>'GXeSGYQGX!#uf8!$X,'GZ!u~%GZ!u~&SG[!#uf5!+<6$SG!&2I%G!'Ww$O2SG]!#uf8!+Nw'G!#vo%G!#vo'G_!#uf;!+M1'G!%o&%G!'P:%Ga!#7M%SGb!#uf4!#u'%12;SGc!#uf2F!#uf9!1Dt$Gd!x,,e!#ufg!#u'%!t[$f!#uf2R!#uf9!1%f$G!#@;'SGh!#uf~!#uf,!#tz%!t}$i!#uf+En!tv2!#uf'eO!#Du-GjO2SG!#wn+Gl!~/,!#ti'Gm!~/3d!~/8!%|1,C`!~//n!~/,!#?|'Go!~/1!'g:%Ev!~/2p!~/,!#tp'Gq!~/1!5xo%Cf!~/2r!~/,!#t}'Gs!}I-|!}x0t!}x,!#tv'Gu!sU-!-Jp%!%{8/Gv!uw,!#u<'GwQ!#uT-!%5b'GxQ!#uT'!#tf%Gy!#9d/l!#9d2l!#9d&Cp!vq/z!#9d%!#tu%G{!#9d/F!9P[%F4!#9d1|!#9d%!#th%G}!#9d0!#y=%C!#y=1G~!#9d%!#tu%H!%,g,F!$4V/H1!#9Z%!#ts%H2!sP-;!#tc$!sR+3!uY%!#u4&H4!#:$'7!%1u%H5Q!#uG-!#=P'H6!#uG22O!#uG62!zP,D1!v]-H7!#uG+!#tc'H8!zP0FA!vb&A!zP1H!'i|+!#tQ+H!%,o0D!$8V%D!$8V1H;!#u5+!#t^'H!#@`,FG!vl0=!#u5+!#tW'H>!sU-!/OG%76!zP-H?!uw,!#tu'H@Q!#u5-!$4@'HA!w$&!#tM&HB!#u5,C!#u50!#t;$O2QD!'iJ-HCQ9!sC+SHD!#Hw/FN!vd&N!#Hw0HEQ9f!#tM'HF!#Hw/D!'N]%D!'N]1HGQ9l!#tZ'HH!#HG+FT!vV0!$my$!#tZ%H!$my,FVQFU!sN,KQ5`Q!#t_&HLQ!#u&1!#;L'H!%-J$SHNQ!#u&~!#u&T{O2O3SHO!#u&\{O2SH!%/i'!#b?-E!#66$!#u&~!#u&~!#u&~!#u&~!#u&d?!xD&Q!#u&~!#u&~!#u&~!#u&>F\QF]QF^QF_QFaQ!#^dIFdQ!#^0=FfQFgQFhQFj!#u&GFkQFlQFmQFoQFpQFqQFrQFtQFuQFvQFwQFxQFyQFzQF{QF|QF}QG1Q!#V7$G4QG5QG6QG7QG8QG9QG:QG;QG<QG>Q!#RI$GAQGBQGCQGDQGEQGFQGGQGHQGIQGKQ!#O:$GNQGOQGPQGQQGRQGSQGTQGUQGVQGWQ!#K^'!#K1$!#Ja$!#J4$!#IT,!#I@$!#Hc?!#u&C!#HO$!#Gr~Q@wQ!#G^$GlQGmQGnQGoQGpQGqQGrQGsQGtQGuQGvQ!#CZ$!#CH$GyQGzQG{QG|QG}QG~QH0QH1QH2QH3Q!#@W$!#@J$H6QH7QH8QH9QH:QH;QH<QH=QH>QH?Q!#=+$!#<r$HBQHCQHDQHEQHFQHGQHHQHIQHJQHKQ!#:;$!#9vu!#u&PHOQ>g!#u&^H!9H8%!#u&8Ep+06^!#9i~!#9i~!#9i~!#9i~!#9i]JQHQ!x?,!#u&~!#u&~!#u&~!#u&G4QF[!:13'!%v9&kp!$lB9!#t}'5!#t}%N!0U#$HR!#P~$!$lB2!'wP'HS!#>f&!s>'!#t}7!+?&9HT!#t}&8O2SHU!#o[+D^!#Vl'!#sq/!s\$V!#t}8SO!#W--HW!#od3HX!#od5HWO2SH!,Nh-!sQ$Z!#t}M!'uG%H!'+u%!s9$!#t}$:B!u01\!#tuG!%jD$H]!#tu2^!#[r,!#sr/!t&$^!#tu5`!#rb5H_!#tu;`!tG%!$oG2Ha!#tuS!%j5$Hb!#tu2f!u9/n!u93c!#tu5h!u97d!#tu;!3A3$He!u93f!#tu+!#[;'H!tj'!s>+!#tu7g!z{:hQ9T!#t4'Hi!s]&BR!#tu-B[!s\3jQ9[!#t2'Hk!#tj,Z!#Ry+B[O2QDx!#Rq-lQ9`!#t5'Hm!$k}0_!vs%B_!#Rq1nQ9f!#t5'Ho!#Rq/=h!#Rq$=h!#Rq1pQ9l!#t:'Hq!#tj/F!+~h4HrQ9p!#sz'Hs!#tj8!#rF'H!'&r%HuQHt!sk,v!#i+%!sE+weSHxQHw!#tj+!#sm'Hy!#tj2!t+$!#ZJ&BmO2QE7!v[/z!#t[+!tW,{!$k}0!$TM%Bp!#Z;1|!#t[+!#sw'H!+/S0E!+&n%E!+&n1H~!#Z;'!#su+I0!#t[5!#\v&!vw/I1!#t[+!#]>'I2!sd,@!/JP%62!#ZJ,I3!#tI/!#\z'I4eSI5QI4!#ac%!#s[%I6!#ac/5!#ac+B}O2QE!+&F-I7!#aY%!#s`%I8!$X/0!~9&C1!#aY0I9!#aY%!#s`%I:!#aY/E!#Z9%E!#Z91I;!#aY%!#sc%I<!#t?2!#s@$!vQ0=!#ac%!#s[%I>!#t?29!s?&?!s3$!s_,@!#t?+!sI'AeSIBQIA!#i6+!#sB'I!,A'3:!z@/C>O2QE!,;r-ID!#i#+!#sL'IE!$_g0!#aU%C!#aU1IF!#i#+!#sL'IG!#i#0E!#e>%E!vc2H!#i#+!#sJ'II!#t05=!z@7J!#i6+!#sO'IK!sd,G!/s}%6>!z@/L!#t0/!#s`'IMeSINQIM!#t0/;!$Vl%;D!ul&SIO!#sv5!+\q%I!,m'%I!#Ik$O2SIQ!#sv8!%g+'I!,TW%I!,TW&SIS!#sv;!,Ai'IT!#46$I!#xe%I!+-<&SIV!#sv4!#s;%12;SIW!#sv2G!#sv9!,k8$I!%c@+IY!#svg!#s;%!t[$Z!#sv2S!#sv9!1uD$I!#:M'SI\!#sv~!#sv,G!#uu+I]!#sv+Gj!tv2!#sv'fO!#Cn-I^O2SI_!u-,`!}f,!#ry'Ia!}f3e!}f0cO2QEv!}f/b!}f,!#>n'Ic!}f1f!}f&f!}f2d!}f,!#s''Ie!}f1!6^m%Ci!}f2f!}f,!#s8'Ig!}$-w!}W0h!}W,!#s1'Ii!sU-!#Hh%6i!}W/j!~U,!#sO'IkQ!#sg-!&#|'IlQ!#sg'!#ry%Im!#9&/m!#9&+CsO2QF4!vg/n!#9&%!#r~%Io!#9&0!#wK%Cv!#9&1p!#9&%!#r~%Iq!#s]0y!v]&y!v]2r!#9&%!#s3%Is!#8N+H!%`L/I!%e4%!#s1&I!%e4,H5!#ry$!sR+v!#s]%!#sJ%Iw!#9F'7!%$e%I!#w,%!#os%!#<d+!#@92!#r?$!z7'D4O2QFA!vN/!#@9+!#rj+I!#@90D!$5n%D!$5n1I!#@9+!#rj+I!#@90D!5\t%D:!vX2!#@9+!#rw+J!#@9,H@!v]/J!#@&+!#rp+J!#@&,H!0SD%77!z7-J3!#sN+!#s6'J!#wK%!s>&!$1k'J!#wP&!#rf&J6!#sN,G!#GS+DHO2QFN!vc-J7Q9`!#ri'J8!$=?0L!v\&L!#GS0J9Q9f!#ri'J:!#sF0!&{#%D!&{#1J;Q9l!#rv'J<!#F{+HL!vN0=Q9p!#rv'J>!sN-NQHM!sN,?Q5`Q!#r{&J!#va'!#sF&!#:t'JA!sI&BQ!#sF~!#sFS6MO2O3SJC!#sF[6MO2SJ!-1^'!#`[-F!#5m$!#sF~!#sF~!#sF~!#sF~!#sFd@!xD&!#``~!#``~!#``~!#``>QHSQHTQHUQHVQHXQ!#],IH[Q!#\Y=H]QH^QH_QHa!#sFGHbQHcQHdQHfQHgQHhQHiQHjQHkQHlQHmQHnQHoQHpQHqQHrQHsQHvQ!#Tk$HyQHzQH{QH|QH}QH~QI0QI1QI2QI3Q!#QF$I6QI7QI8QI9QI:QI;QI<QI=QI>QI@Q!#NA$ICQIDQIEQIFQIGQIHQIIQIJQIKQILQ!#Jt'!#JY$!#J1$!#I\$!#H|,!#Hh$!#H3?!#sFC!#Gw$!#GB~Q@wQ!#G-$I`QIaQIbQIcQIdQIeQIfQIgQIhQIiQIjQ!#C9$!#C#$ImQInQIoQIpQIqQIrQIsQItQIuQIvQ!#@@$!#@3$IyQIzQI{QI|QI}QI~QJ0QJ1QJ2QJ3Q!#<|$!#<j$J6QJ7QJ8QJ9QJ:QJ;QJ<QJ=QJ>QJ?Q!#:;$!#9vu!#sFPJC!#sFaJD!#VE$!#sF8Fp+06_!#9i~!#9i~!#9i~!#9i~!#9i]JQJE!x?,!#sF~!#sF~!#sF~!#sFG5QHR!#sF3fp!$iJ8!%`b+6!#sF%OQA~O2SJFQ1~p!,42%!#sF,!+k''JG!#>f&!s>'!#sF7!,lt&!}X-000SJH!#n3%D^O2SJI!#n++F`!#V<'H!-A|2JJ!#sF8TO!#VV-JK!#n53JL!#n55JK!te0!sN$M!#sCM!-7g%JN!s|%!s9$!$iB/!%]>2JO!#sKG!%_4$JP!#sK2_!#[G,H!$lX2JQ!#sK5a!#q85JR!#sK;!/1=%!v01S!#sHS!%_1$JT!#sH2g!u6/e!u63U!#sH5i!u67V!#sH;i!u67W!#sE+!#Zq'JX!zz'!s>'!#sE7h!zz:YQ9T!#rg'J!%iR&BV!#sE-D{!s\3[Q9[!#re'J\!#sE,^!#Rp,{O2QB_!#Rp-]Q9!%^h+J^Q9bQ=i!sC'_Q9f!#rP'J`!#RX/G!-xC%G0!#RX1aQ9l!#rU'Jb!#s,/!#q|&J!&DG/JdQ9p!sB,e!#s08!#ps'Jf!sO&gQJf!sk,h!#h+%!sE+ieSJjQJi!#s0+!#rB'Jk!#s02!t+$!#Yu&E:O2QB!$Q|-Jl!#s0+!tW,m!$Uo0=O2SJnQ21QE=!#Yx0Jo!#Yx'!#rO+Jp!#Yx/G!#s3%G!#s31Jq!#s3+!#rM'Jr!#s35!#\L'J!&Cw/Jt!#s6+!sI,u!$hk5!#\G'Jv!s8,!sn,w!#sH/!sS,xeSJyQJx!#aD%!#rd%Jz!#aD/6!#aD+EIO2QC!$RD-J{!#aD%!#ri%J|!$ha0!#Z9%EL!#aD0J}!#aD%!#ri%J~!#aD/G!,8a%G!,8a1K0!#aD%!#rl%K1!#sH2!#rI%K!#o\/K3!#sK%!sD'4!#sK2!+|i$SK5!s3$!s_,6!#sK+!sI'7eSK8QK7!#hc+!#r]'K9!#hc2;!z[0XO2QC!#aR-K:!#hc+!#rg'K;Q8gQC!-[`%SK<!#hK+!#rO'K=!#zM0!2=U%E^!vN2>!#hK+!#rM'K?!#s35!#r2'K!#aL/KA!#h]+!sI,B!sg,;!12D%6?!z--KC!#s6/!%HE'KDeSKEQKDQ:aQ;H!#rs5B!w'&!$o0%K!$o0&SKG!#rs8!%]u'K!,}?$QK!,}@'KI!#rs;E!s\+!&pP%KK!sd&!#ac$O2SKL!#rs4I!%Zw+KM!#rs2H!#rs9I!#9t-SKN!#rpg!#r5%!tX$O!#rp2T!#rp9U!tX1P!#rm~!#rm,!#r%%!tz$Q!#rm+I^!#rm:gO!'mp8KR!}&,!#qy'KS!}&3f!}&/ChO2QCf!}&/T!}&,!#>8'KU!#rg0!'vW%Ci!yc&!sb'!,BJ+!#r'+K!,BJ0E}!}B&}!}B2X!}B,!#r8'K!-N9,Ik!}00Z!}0,!#r1'K[!sU-!ss'j!}0/\!~1,!#rO'K]Q!#rg-!%uR'K^Q!#rg'!#r'%K_!#8I/n!#rg,xO2QC!#vP-K`!#8I%!#r0%Ka!#rg0y!vb&y!#8I0Kb!#8I%!#r0%Kc!#8I/F!&j<%F!&j<1Kd!#8I$!#r=&Ke!#7j+I!#vA/Kf!#rg%!#r;%Kg!sP-x!#r'$!sR+h!#rg%!#rT%Ki!#8b'7!$}A%KjQ!#rg-!#<''K!#?p2!#qX$!#rg'9O2QD!$3z-K!#?p+!#r'+K!#?p0D!,7r%D:!z72n!#rg+!#r''Ko!z70FH!vX&H!vX2p!#rg+!#r8'Kq!y`,J!#vF/Kr!#rg+!#r1'K!$o8,J!0,_%78!z7/t!#rg+!#rO'KuQ!#rg-!$0;'Kv!vq&!#r/&Kw!#rg,K!#Fu,NO2QDL!vc/xQ9!&S[+Ky!#rg0!$+z%DP!#7l%!s['zQ9f!#r2'K{!#G5/F!8|L%FV!vU2|Q9l!#r?'K!%0P,J!#;i0~Q9p!#r?'L!,Yt,JBQJA!sN+L1Q5`Q!#rD&L2Q!#rg1!#:h'L3!sI&4Q!$g/~!$g/T~O2O3SL5!$g/\~O2SL!-SC'!#_|-G!#5m$!#rg~!#rg~!#rg~!#rg~!#rgdA!xD&7!#rg~!#rg~!#rg~!#rg>JGQJHQJIQJJQJLQ!#\QIJNQ!#[u=JPQJQQJRQJS!#rgGJTQJUQJVQJWQJXQJYQJZQJ[QJ\QJ]QJ^QJ_QJ`QJaQJbQJdQJeQJhQ!#TJ$JkQJlQJmQJoQJpQJqQJrQJtQJuQJwQ!#Pe$JzQJ{QJ|QJ}QJ~QK0QK1QK3QK4QK6Q!#M]$K9QK:QK;QK<QK=QK>QK?QKAQKBQKCQ!#JM1!#I}$!#IP$!#Hp,!#H\$!#H&?!#rgC!#Gn$!#G<~Q@wQ!#G$$KRQKSQKTQKUQKVQKWQKXQKYQKZQK[QK\Q!#C9$!#C#$K_QK`QKaQKbQKcQKdQKeQKfQKgQKhQ!#@@$!#@3$KkQKlQKmQKnQKoQKpQKqQKrQKsQKtQ!#<|$!#<j$KwQKxQKyQKzQK{QK|QK}QK~QL0QL1Q!#:;$!#9vu!#rgPL5!%]3aL6!%]3>Gp+06`!#9i~!#9i~!#9i~!#9i~!#9i]JQL7!%]3~!%]3~!%]3~!%]3Q6QJF!%]32!#r2'!#rg3!/ZQ4!0?h%1g02Y=SL8!s}&!0Ev%!#r8%Q1Wf0!;`5&!s]$!0>Z$7!}]$<p!1/q$2!sv&p+01kO6Q!ss+!&{]%!$gM%Q1W!sR,!s{0!+cU$7!/P05!0@I%1!sz,9!#R^$!//6%!to0!sX$S!to3F!&WZ%R!-6T$0!to/!0IS%!ud,!sR,!s{0!ul&g02ZF!tS&!+p<&!tV$g!#XH%!uU%!$i#0L9O2O2SL:!ui0SO1QL9O3SL;!so5!sl'O2f1QL9!#wF+Q!#J|'!'Uj%!s>,!#wF7!-%G&!#67,000SL=!#r1%JKO2SL!'UU,!#vs'U!u:/!#[%95!+Jf/!t45?!#wv8!+JQ/SL@!#rc3LA!#rc5L@!t/0!sN$B!#wvM!/-:%LC!s|%!s9$!#wv-=D!u53D!#wvGa!u<%E!#wv2!/|f%!#`M2!&Uf$!t93F!#x,5d!#uu5LG!#x,;!'Wo2!sU$H!#x,Si!uE%IQ8gQ:v!tn'J!#we5l!tn7K!#we;l!tn7L!#we+!#^\'LM!{A'!s>'!{A/Bd!vZ3NQ9T!#u{'L!-?^&=g!#wV-Jc!s\3PQ9[!#u|'LQ!#W_+Ht!#W_+JcO2QHu!#W_,LRQ9!#vE+LS!#W_/J!'S#%Jg!#W_0LTQ9f!#un'L!'Wp;!#tI+L!#yu%L!'Wp%L!'Wp1LXQ9lQ!sL+!'Wp8!#t\+L!#z6$!#X>-L[Q9pQ!s?&SL\!#xB7!#t]+L!+E%$QL]!sh,!,}t&!sB&SL_eSL`QL_!#_M'!tP-a!#_M16!%Gm/JsO2Q@k!w//b!#_M'!tT-!$ZG0J!$Vc%J!%O01Ld!#x<+!#`w'Le!&>#76!#`R'L!%OB%L!%OB1Lg!#xN+!sS,h!#xN5!7G6/!sd'i!#xK+!#a%'Lj!#xK5!#`c&!s5,!sk,k!#xH/!#a5'LleSLmQLl!#f}%!#vN%Ln!#f}/9!#f}+K2O2QI?!w-/o!#f}%!#vS%Lp!#f}/K!'jm%K5!#f}0Lq!#f}%!#vN%Lr!&Es5;!sB&s!vw&s!vw2t!#xU%!sN'u!#xU2!/Yj$!vm0v!#xR%!/Z,%Lw!#xR2=!s?$!s0$!s\,x!#xO+!sF%SLyeSLzQLy!#nK+!#vY'L{!#nK2>!zk/K@O2QGZ!vc/|!#nK+!#v^'L}Q8gQIO!sJ'~!#n3+!#vI'M!'@40;G!vH%;G!vH1M1!#n3+!%JH'M2!#xO5A!zA6M3!#nB+!$Vf'M4!zA1!sD$!/-W+!s5'!sk,5!#x[/!#cm'M6eSM7QM6!$lk0!#fA%;P!}P&SM8!#xv5!$=g$SM!;~4%M!zB%O2SM:!#xv8!#x@'M!&\i%M!&\i&SM<!#xv;!/Uq&!#4U$M=!sa&=!#7L%SM>!'UL@!/Vy+12;SM?!#y&2KO!#y&8L!#;9-SM@!'UIsW!tg1A!#y92W!#?j86!,'N/SMB!'UF~!'UF<iO!#D6-MC!uA/D!#yX+MC!#EU9!#uq$!#yX5ME!~3,!#wJ'MF!~33i!~3/IkO2QGx!~3-MG!~3,!#@''M!,~|0Il!tj%Il!zE&!sb'!/9P,!#wg'M!/9P0K!$'t%K!$'t1MK!~K,!#x3'ML!~K6l!~K7M!~K,!%w{'MN!~K6m!~K1m!~K/O!t3,!%&|'MP!se0!$72'MQQ!#yv&!#w|&MR!#9w-71!#9w+IwO2QH5!w,/S!#9w$!#x6&MT!#9w/I!%|m%Ix!#9w0MU!#9w$!#xA&MV!#9w/K!'mt%K!'mt1MW!#yv%!#xe%MX!#9j174!#9j3MY!#z$%!%&9%MZ!#9j175!#9j&75!s\,[!sw&!$6M%M\!sV,!$5|%M]Q!#z2-!#=m'M^!#z22!'id/J4O2QH!$3G-M_!#z2+!#x;'M`!#Ac0!#=`%J5!zi2a!#z2+!#xA'Mb!zi1!%f+%K!%f+1Mc!#z2+!#xe'Md!#AQ4!'Oq'!vv0e!#zA+!$6;'Mf!#AQ4!'O]'!s5,!sk,g!t3,!$6:'Mh!se0!$6-'M!'\;%!#x^'Mj!#Io,M!#Io,@O2QH!$n9-MkQ9!$l/+Ml!#Io0!/qr%JB!#Io0MmQ9f!#x{'Mn!#Io/L!&`B%L!&`B1MoQ9lQ!#y5&Mp!#IR77!%uW'Mq!#IR3MrQ9pQ!s?&SM!%6x87!%%I'M!#L<$QM!%6u+MuQ5`Q!s?&SMv!sb3!#<v+!/9i$SM!#y[$!-,3~!-,3I!'>g+=O3SMyQ!,N0/MzQ<IO7SM{!#i9'!,fIY<Dg02[fSM!vw$!,Wq+!#:o+}O3SM!,Wp&SN0!syAM~!,gD/!+FXRwQ<Mf1O2SN1!#A;,af!t`/N2O2SN3Q21QN2!,W,8!,s]'2p+07K!,jc%SN4!s8,p+02BO!+FT%!s+$!#k6~!#k6~!#k6~!#k6~!#k6M!xx,!x/%!#Gh$!y$,!#8c%N5!sE,O!+V?~!+V?~!+V?~!+V?>O2fVQL<QL=QL>QL?QLAQ!#byILCQ!#bE=LEQLFQLGQ!#`VILIQLJQLKQLLQLMQLNQLOQLPQLQQLRQLSQLTQLUQLXQLYQL[QL\QL^Q!#ZQ$LaQLbQLcQLdQLeQLgQLhQLiQLjQLkQ!#Vc$LnQLoQLpQLqQLrQLtQLuQLvQLwQLxQ!#ST$L{QL|QL}QL~QM0QM1QM2QM3QM4QM5Q!#P8'!#Ou$!#OM$!#Nx$!#NC,!#Mx$!#MF`!#L{$!#LI~Q@wQ!#Kn$MEQMFQMGQMHQMIQMJQMKQMLQMMQMNQMOQ!#Ga$!#GO$MRQMSQMTQMUQMVQMWQMXQMYQMZQM[Q!#DT$!#DG$M^QM_QM`QMaQMbQMcQMdQMeQMfQMgQ!#@r$!#@`$MjQMkQMlQMmQMnQMoQMpQMrQMsQMuQ!#=U$!#=8B!s%%Q11!s%4RQ8Qg02\ISN6g02]5SN7!s?$VO2SN8g02]^SN9g02^JSN:Q11QN8Q!sJ&ZO2SN;O3g02_3SN!2%]%!#>H$O3SN=!,h:1!s+;!,nZ$6O2SN>f6!,h\,N?!s5/!s20!,w[0!sz5!sD&f6Q>uO4SN@f3!sp0!sL4!s62!tb%5O2SNAO4O4SNBO4O4!'X\_!,~c%!,x?'4Q1nO1SNCO1SND!-3++N!,o4+!$=|D!#B=m!#B/$!,qW'SNF!,l-:8O6SNG!/7Q-!tTm!-Im%!vD%9O2SNH!t_+I!t_;9O6SNJO7SNK!tbw<C!tb,39!wp-L!t_;:O6SNMO7SNN!t_C!yJMB!tH-O!$0vH!,-A1!,vL'!#FY$>~QM}O3SNPO3O3SN!'rf+!s$,!,n~J3!s2%Ci3G4__x5!s4$Gi3H4__x6!s4$H!#FV$i3I4__p!,~G$Ii3J4__p3!s4$J!#4\>21Q1xf3O2SNRQ>q!#A8%<L!s9%Sf8O!0h<&2Af8O2SNTf:O2SNU!#Ac&z!s=%Vf<O2SNW!sx&7O2SNXQ1Nf6Q1Jf6!#~2'f7!#\r0!#Gz,!s+A!,~\7!s+$G!s+$H!#H^$!s2$I!s+$J!/X1,7K!/;G%SNYQ!-8a&!#I#$0O2SNZQN4!s;-!sZ,1fp+07IO1p+07J!#I_,!#S2$!s?%2@p!7J/&Bp!1Sp&Q!#]$$?!xI$!$6$~!$6$~!$6$~!$6$~!$6$Vkp!&LX&J!s3/!zw$N5O2SN!yV$\!$I&~!$I&~!$I&~!$I&>!#Ib~!#Ib~!#Ib~!#Ib~!#Ib~!#Ib~!#Ib~!#Ib\!#;r&!#_t1!-1L,!$HcENQQ8]O3SN]Q<DQ?1!#>R%!#>FF!tN'!+|]&!-<@%QN2O2O2SN!&Z]$Q?7!#rl%!#;l%!-5+&!#:J0O!$I-~!$I-~!$I-~!$I-~!$I-^N!,k~$!#:,6!#\l/!#:-~!#:-~!#:-~!#:-~!#:-~!#:-~!#:-~!#:-~!#:-~!#:-~!#:-x!#\j?!#\s/QN6QN:!$Q&$__SN_!s1%`H!sH$L!#iK'`!#\k&rO2SNaO3!s\+`iSNb!s1%aR!sI$hO2SNcQN;O3SNd!sO%Q!t$$Q!sn,WO2SNeO3QN8O3SNfO3O3!t[+!sK'sO2SNg!s:1]O2SNh!s4'XO2SNi!sc%9!sO1UQ!:vB$SNjQ!#_%+!s/%h!t^4\O2SNk!=F`&Q!#_<$!#_>-!#_;O7O2SNlf9!#^:,!s2-SNmf9!#^919!sf09O2!sW/O4SNnO4f2!#_R7!sa18O2SNo!t=1p!tN$!sb&u!sB1qO4!#`ZA9QNAO4!#`W/!u4;!sY->O4SNrO4!#`MF!s=9g02b;SNs!#Z\U]g02b_SNtQ8[!#YR&6SNu!#Z[KNt!#Bt%!-Yr54Q1aO1SNvO1O2O3!s@&NvO2SNw!$Zy$!$d~$!#\oA!#bN}!#ay<;O6SNx!#ayD!v?A!v&+AQ!1C9%2!vQ$!-U{'!u,Z!#bG;<O6SNy!t#]!#ag;=O6SNz!v-bNwQ!z%/SN{!xjD!#a~I!$~n$!#aW7!#a]X!#aU$!#aM$i3K4__x7!s4$Ki3L4__x8!s4$Li3M4__x9!s4$M!#aw$!#ao$!#agD!s%+9yg02cFSN!0}W%SN}!$/\$f!$6:+f9O2SN~f!&$X-O!<zk&5O2SO!#b`&2O2S!#bI'<Lf4O2f<O2!sx&;f5!4xP%NQ2Af;O2SO3!=UB$!#bc&!s:$4fA!sZ+!&tl$SO5!t0&:O2!17b&xQ1Jf9!#bq+:!#bqY!#c'Y3K!s+$L!s+$M!#c=7NYQNZQN4f=!$gk-7!$Fx$!#c,?f<!#c/;fB!#c143e!#c6/5>!#c;$!#NO$!%,$~!%,$~!%,$~!%,$~!%,$X!#bo~!#bo~!#bo~!#bo?O:!,O;'69QL:!+G_'ccSO!6EQ&L;!$r34JQ1CQ8bQ1Cg02dmSO8!,Q}%T!,OU$PO2SO9g02eJSO:p!,Q1&OO2QO:g02fmSO;!sg+hBSO<Q!sj/Q1xO2g02h`SO=!s@$~!s@/O1!sD$i>SO>!sl%!sJ2!#4s&g02j`SO?!s?&g02l>SO@!s5&n010!s#$2000!%\|$!s@$!s>1!uF&!u6&!sZ3C!,X1-6:!vh$p+068p+067p+066p+065p!,M2%!,N0$op!,P^&mp!,W@/jp+05ip!,X|4!563%!,Tq,!5-H$6!563-6>p+06=p!,UU'f!wT$!,UR,!,Ww6!55y56!55y/!u9-4p+06!tF$!,WF,TO2SOAp!/i4$!,Wz,!55y05Q!s3/!vp&`p!,[A5!,Wz+!ui$Yp!v<D!,\:1!56'$6!56'%6!56'%6!56'/i3N1dpB013Ng02m\!{#4g02n>SOB!$L~&!sE13QO9O2!zs,U!s?%QO2Q8bQ!s\2V!sC%R!55C0!wo$6<!th$p!yS5!w1-p!ySS!7KW%!,[F,XO3SOCp+06!7KZ-6Ap+06!{v$!,_R$!|\%f2Q!}l%!wA$!xM$DQO:Q!}j'Q!}e/Y!}K&Q!}`/Y!}`-Q!}[5Y!}[/Q!}V%YO1Q!}Q%Y!}Q<Y!}Q5U!}k&O2SOE!sE5!,^E,!{b7!7Mc56!7Mc+SOFp!~/;!{1,W!,a+%!{b0!5;M$O!7-++5S!sM%!,aN2p!/sh$!{X'!,d'+!~}P!7Mc$6!7Mc%6!7Mc%6!7Mc,SOGO3f1!zV0W!zV%SO3SOHg02naSOI!za~!za1!zMGODp!x3<O!;yf$5Gf0O1O2i3O1E!~/$Of0O1Q1{QOHO1g02o@!uD~!uDPE!uD<p!#7d-!tr$5^Q!z=>p!,h6:p!#6O&!y`[p+05W!{+,p!#92'!}r&X!/+c'X!#Gz&5VO!7cm%!%,A/X!6,3,!sS%!#J{'3!{s%Pp!1uk&!w/$4!3nY&!,d%%f7p+05Ff:!%,_+!-MB'OJ!#L0&!s>'!%,_7!/eK+!#Kg-SOK!%#c%!%+K'!#4A/O2SOL!%,s5ZO!%,sE[O!%,s>OM!%,s8\!s\/SON!%$q3OO!%$q5ON!t/0!sN$P!%,sM!-Ju%OQ!s|%!s9$!+`L4b!$d1/!u?'R!%,}G!%|e$OS!%,}2!%|e-!%+}-!4Rf%!t91T!%,}5!%|t6OU!%,};!%|t6OV!#nI/!#nm:!%,}-n!uE%WQ8gQ=!,]}%SOX!%,}461!tn7Y!%,}:61!tn7Z!%,}+!$im'O!-}s'!s>'!{_%Jn!vR1\Q9T!%&F'O]!s[&LZ!-s79!%$?+O!%}k%O_!wM3`Q9[!%&T'Oa!$cI+O!%~j,O_O2Q2@Q!sm&!#X?-bQ9`!s>'SOc!-J?;!%$|'O!+O[%O!+O[%Oe!$cn0OfQ9fQ!sL+g!$cn/@!9u7%@n!$cn0OhQ9lQ!-aJ&Oi!%-B8!$j3'Oj!$cn3OkQ9pQ!s?&SOl!%-B8!$j/'O!t9%QOm!sh,n!$zt%!sB&SOo!%-;+!tI,p!%-;2!,V<3k!t8/O!-S_,!,V<5Oq!%-Y+!tk,r!$kt/!sf+!$kY'O!0#&%Os!#6G/SOt!%-k+!sS,u!%-k8!$kk'O!$l@%O!$l@1Ow!%-k+!sS,x!%-k5!$l@6Oy!%-k+!$l@'Oz!%-k5!$l@0!,V6/O{!%-k/!$lC'O|!%-d%!%'H%O}!%-d/>Q!$sk'!%+k$!1^~&QCG!wC/~!%-n%!,V6%P0Q:@QEa!sE&P1!%-V%!+YN%P2!&#x0!5I5%G\!vU1P3!%-I%!'cE%P4!%-I2A!$s]3P5!%-I%!&o%%P!+Mr,KFp+06B!sR,7!%-?+!%{c%P8!${'+!%&l'P!&#a3C!zh/;RO2Q;P!v,-P!&#a,!$mi'P;!zJ0;!,k#%;S!z81P!&#y,!$mc'P=!z84!sG$!$mH'P!9+:%P>!va2?!${=+!sS,@!${=5F!z86P!&$0,!sF'SPB!${=5G!sd+!s5'!sk,!&$?0!sP'SPDf4Q:_O1SPE!}Y1!sN$!1\$'P!&$>%PF!vG&SPGf;Q:dO1SPH!s`/p!13$+P!/~m%P!13l$O2SPJfB!t=&K!~p6!,{t'P!&/|%PL!t=+MfIQ:mO1SPN!#7y8!0/Q'5aO2SPO!sh&!%oz$O2SPP!%/1@!,[k0PQfQ!tx&!1^s&!sM-Q!%/84!/3>/SPS!$'++~fV!sp&TQ9=!%`?,f[!s>&U!%`F/{f`!s>&VQ9C!%/M@\!u'1Wfe!sa&!&=?&!sM-!#AA46]!u'1Y!$+E,fj!sp&Z!$+L0fo!s>&[!$+S0fu!s>&\!$+Z0fz!s>&]!$+a0!08[%!sA$^!%/zFnO!#F=-P_!un/`!-qP%!st$!2>{%QP_!#Gf9!,Tk$!%0+5Pb!#4#+!%+K'Pc!#4#2!'0I/!}r+!#Au&O2QMQ!#46-d!#46+!#BA'Pe!#;Z3fp!,VU-P!&vh%P!&vh1Pg!#4H+!sS,h!#4H7!+\J+P!&vz%P!&vz1Pj!#4H'!sS-k!#4H4!'ft'!#4H/l!#4H'!'g<+Pm!#4H4!-bO+!s5+!sk,n!t3,!%FL'Po!se0!#Dg'PpQ!%0_'!%,S%Pq!%0_/6!#;r1!%,g%O2QM!+f\-Pr!%0i%!%--%Ps!,^#47!&<i%Pt!wQ&t!#Kk/SPu!%0v%!sN'v!%Co47!%EN%Pw!wG&w!wG2x!%1'%!sN'y!%1'29!#<L4z!%1'%!%En%P{!%1'2!%EP$!s0$!s\,|!sw&!%Em%P}!sV,!%E<%P~Q!%1'-!#@,'Q0!%1'2<O!#DS5!%,c'O2QM!,wp-Q1!%1:+!%-/'Q2!#DD7!,V2+Q3!w=%Q3!{h1Q4!%1L+!sS,5!#DD7!,VA+Q!26P%Q6!wG1Q7!%1^+!sS,8!%1^5?!{h6Q9!%1^+!%F8'Q:!%1^5!6Y1'!s5+!sk,;!t3,!%FA'Q<!se0!%Es'Q=!wj&!%-@&Q>!#M;+Mw!#M;+5`Q!%-@%O2QM!%=T-Q?Q9!sC+SQ@!,];;!#?T'Q!%1]%Q!%2'%Q!%2'1QCQ9fQ!sL+D!,];;!#?^'QE!sR&!,#%%Q!,#%1QGQ9lQ!sL+H!%2H8!#@,'QI!#MX3QJQ9pQ!s?&SQK!%2H8!0J_'Q!&{a$QQL!sh,MQ5`Q!s?&SQ!,]53!#@<'Q!&0F%QP!1B+%mO1SQQQ!1Ar$_O1SQRQ!1AY$dO1SQSQ!1A@$!s@$T!%sr[!$0r9Mz!$j1F!,Jk/8!#vt&^O7O7SQU!$0E+!$pVV}!%3_0QV!t_D8\!t_039!t_0!$0l%`f0f2Q8dQ8eO4SQ!$$<$!%ux9<!#DS'!#=}$f1O2SQXQ21f!:>;&!xT%pB!%v-$!$'K%P!$gJ$GO!$T'~!$T'~!$T'~!$T'~!$T'W!s+$!$&h~!$&h~!$&h~!$&h5f9fMp+03KQOJQOKQOLQOMQOOQ!#fLIOQQ!#ef=OSQOTQOUQOV!&0fGOWQOXQOYQOZQO[QO\QO]QO`QOaQObQOcQOfQOgQOhQOiQOkQOlQ!#]g$OoQOpQOqQOrQOtQOuQOwQOxQOyQOzQ!#YW$O|QO}QO~QP0QP1QP2QP3QP4QP5QP6Q!#Vo$P8QP9QP:QP;QP<QP=QP?QP@QPAQPBQ!#S5$PDQPEQPGQPHQPJQPKQPMQPNQ!#PX,PQQPRQ!#OT-{QPT!&0f1!#OF1~QPV!&0f-PWQPXQ!#N;/Q!#N42Q!#N,2Q!#M~2Q!#Mw2Q!#Mm0P`QPaQPbQPcQPdQPeQPgQPhQPjQPkQPlQPmQPnQ!#HH$!#H6$PqQPrQPsQPuQPvQPxQPyQPzQP{QP|Q!#Do$!#Db$Q0QQ1QQ2QQ4QQ5QQ7QQ8QQ9QQ:QQ;Q!#@Z$!#@H$Q>QQ?QQ@QQCQQDQQGQQHQQJQQKQQMQ!#<S$QP!s+$QQ<8QQRQ<:QQSQ<<Q!#;r+!$fb?!$DhV!/o6$!#9z/AO1O3SQY!#:e'Z!$DYH!sq&!&1F0!#:L<p!$g`1?!9:F$SQ[!s4$:!&1R3p!$gZ0PO!#Hc&N!#:Z$QO!%EW~!%EW~!%EW~!%EW~!%EWW!s+$!-t6~!-t6~!-t6~!-t67!#Q2$!#~p&Q1xO3SQ\!s>'!$1h+hO3SQ]f6!#uj'00!3Je${QQ\O1!sW0!so'O2!?%Y3`!298,!tC$^!sR'!si1!s='Q!2S&%30WSQ^!$4'/_O!$4'5!s;'O1O2SQ_O3f5!t@3_!t@,8JQ8bQQ^Q8b!t7%Q!t2$f0!sz0a!sz-O3pB012:Q8aQ8bQO<!sX$!sS-`!sS/!$8s,!s>'SQ`g0317!t>'`QQ^O3!tr3a!tr+!#4O$!sF3`!vT08b!t6,!t{'SQa!t$$!sf%g031R!tX2f0O4O6i3P2HNpB013P!$0J$!wL-!vI'!1C0%1x!s+$!vG,QQa!us%f!$7N$SQbO1SQc!vF+<QQ`Q8b!v~5Q^O2!2zu$!vf'8c!s;%2!vy0!s9%n0112:!$8&'B212:!tV1`!wK'!,ZK$SQ!&,q$3e!w],f0O6!u^,n20!$9#'11000!s'$!s{0!vr+^!z$7^!y+0Q8G!ya,!$6D-Ep+06Dp+06Cp+06Bp!$2{-!$4?<!$Dm1!$4N55!8Kt%!$Ay,`O3SQep+06!8Kw-6Ip+06Hp!$37'!$=e-f1!$=95!yZ$!$=91a!$=9'a!$=9;a!$<r4]!s@%\!$Cy3!$=$6!8M%56!8M%/!vX-?p!$64'!$<V+_O2SQff5f!6Me+5\O2SQ!3q1+5[O2SQhf4f3f!tb$!$5Z$!$<t+!$D~'!wEA!$8m3!$<t$!7Kk'O!-o73!>wp0!>lZ&O1O1SQi!s3,!#4h$jp+06!8Mb%6!8Mb/!#4-$g0323SQk!z#,!yz<!vH$!yzY!u[%bQ1Rg033!#DP%O2SQlg033^SQm!#B=&J!xC$!um,3A!uQ'nO2!sE51AQ!?1\+SQo!35E$_QQlO1SQp!$LM$!>7k-!z~$6Gp!$;7'!{'%p!yk'!yw&[!s,%!$Jt,!y~'SQqOF!vI~!vI'!}J%!$L@+_!uB'!tN%!{Q'e!{Q6A!{Q0!{L3p!$Cb$!{,'^O2f4f5QQ!=:|+5ZO2SQrf3f2!$Oc$!$=p$!{A,!$>s'!{<Mp+05l!{A%DQ!zT%!>:5%6!>:5,g034!tt$Gp+06Fp!#5NC!uN3p!w>b!u$3f5!u|3p+05ef4p!$ArC!/,^@!{/$!/&9;Pp+05OOhg035XSQs!#8R~!#8R%1RQQlQ!}?2_Q!},-_Q!|n&!|f'!#8kEp!v6'!#7fCf0OGg036_p!xhD!xY^5d!u_9`!u_/`!u_/SQt!}B&!u',aO3SQup!28q$!uy,Jp!u~&!y0&!uy,!y6$^!ur%!v$&!yD-!#3a+vQQvf1f0Q11g0389SQw!tK&!sU,bO3!/5v$!3:{$!#dr$k!te%1f!$#+$f!%G]+5!3DK+!$Gk$!5w3-1!sl1f!sl8f!sl28!slB!vb$bQA~!0y}%!so&!s<%!#7`-!/&k,Qx!sr@QnO2SQy!su5QoO2SQz!sa>?Y!tUC!0@b,Q{!tU+8r!uV'!s}6c!t`$f!$I5$f2!s<,o!sf0f0!wi3cO1f!#v4$f3!wi,c!wi2!+8w$Q|!wl>dO1f!+hL$f4!wl,d!wl2f!wlBe!&o`$Q}!sr/!s?%!wX@e!uv%!s[5o!s[@!wR$!s[5!w;E!#6t$O1f!%rQ$f5!ui,e!ui2g!uiBf!ui&~!sr/!s?%!ui@f!ui%!s[5!ui?f!ui%!s[5!ui5!sd6g!tA%!-1@$f6!s<,!y|>f!uz&f!'vM$f7!vH,g!vH2i!vHBi!vH%R0!28[,!s?&!vH@i!u,%!s[5!vH?i!/EN$R1!s^6{O2SR!vNFj!u#&3f!&B2$f9!s?+!u#@j!u#%!s[5!u#?j!u#&4!s^6!u#$5!u#0!sh6k!tE%!'/U$f:!s<,!xM>!sI$l!u^&6f!&D7$f;!s?+!u^@m!t?%<!s[%<!s<,!u^?m!u^&7!s^6!u^$8!u^Cn!tE%!&EP$f=!s<,!tE?n!|H%!s[5!|H1!s`6o!t=%>!s`%>!s<,!vuB60!s_%!/|x$f?!s<,!tv9An!2A5+!sQ%1!tl48O!t332!t3%!+:t$fA!s<,!tl/f1Q9tO4i3Q3_H!%gl$Q!s+$5!6pX$n2!#Vd$00012!s/&pB012qi3R3_H1!sS$R!sS'1!sS<S3_H!s3$3S!t$ET2_H!sR$T!sR=QQw!#B?2QyQQz!#B'%f1O2ei3U2Hx!sp$Ui3V1!s1%Vg039DSR9QQtQQuO2!=x0$!#B<+K!#BA&!#S`%!#B<+!/Nz$!#B5$!#BC%!#H_,!#E7,1f0i3W1X!t?$W!s=%OL!s-$5i3X3ms'!sA$XO6QQ_!#[-$2!sB$Y3a5!sB%Yi3Z3a4!s3%Zi3[3a3!s3%[i3\3s1!s3%\i3]3a0!s3%]!s+$PQ!#d>6!#Xm%3Q1<!#^\58cQO<QQb!#[x/\O!#[x&SR:!#^a,!se&!sx%!sj4dQ!#_6-SR;!#^^,d!t-'!sb'!#bW+!tA%[O1f1O6!#]^%[O1f2O6!t-0!#]{'[O!#]{5[O!#]{58c!#]{2!#OD@!#O5^`!#Gn%!#NJ+]O3SR<p+06C!y}/!#KA'!$pe&!#]{B^O!#]{4^!#]{'^!#]{;^!#]{4Z!s@%!6jA$!#PJ-!#]{2!#[c3!#[i0!?I,4SR=O2SR!:vN56?!#V+'SR!#SU<Q!#^9&!#6N%\!';R$2SR@Q!#^T-YO2SR!$t`,XO2SRB!#^`$!$|Z2!#VO$QRAQRBp!$pFS!#VK$B!#^f6!?Va-4!s2039!v83!s$-2SRCp!$Wz$i!y-%!$uP+RD!#kx+!|u=8f0!$L0,RE!}Q,!|y%!|p-!$lp,!~4+!|c2!~N0!sV+!|L=!#Xo@!#X`^!3zY%!zQ-!3qO$6!3zY-!#ZS+!/\]&!|I%!|A'f1!|+&_!|++_!|+<!#_g%!{x&!#YB,!{q4!{;8!3{1+SR!~0$!{@8!ze,]O2SRG!{H0]!{H+HQRGQQrQRAf3p!$uD5!{-&!sH$p!$xSS!{-%CQ!z:%!3{#%6D!#f%7:NSRIQ1Hg03;XSRJp!x_+QR>Q!}uBR@!}#ap!~U$!#JZ$]!$wg']O!$wg&[O!$SE%!s0$!$wk-!+f:$RK!'#=/!s;&L!ut$OQ!#8P~!#8P%!#8<LO>!#7o,!zQ'!#7DFRDg03=!t\$!}D-!wcI!w]$!#6$vp!x#PRKQRLfHp!#bt&=p!3s+&9f@!$|3+!0Fx'R!&zQ'!s>'!$|3-:O!$/B,000SRN!${|2!#<//O2SRO!${|5_O!${|E`O!${|>RP!${|8!#tT/SRQ!$vp3R!'xf6RQ!t/0!sN$S!${|M!0`N%RT!s|%!s9$!${|$@N!u,1U!${jGk!u4%V!${j2!8u;%!vM-!s>%!3mP'!t9/W!${j5n!$yz5RX!${j;n!s~2!sU$Y!'&iR63!uE%Z!uE-!s>$4O!$es85!uE7[!$|A56!uE7\!$|A;6!uE7]!$|A'!${8+R^!{m'!s>'!'|#6!&{M'!ty3_Q9T!$x\'R!/n\$xQOj!$|X:!$v+'R!,Tb$SR!+x`2RcQ9[!$xj'Rd!$VC+RaQ!$VC'RbO2Q2@Q!sm&!$VC,ReQ9`!s>'SRf!$|X;!$vi'R!',^%Rh!wi%Rh!$VC0RiQ9fQ!sL+j!'+9;!$v}'Rk!sR&lO2Q1NQRl!#Jd$!sx+mQ9lQ!sL+n!$|u8!$]}'Ro!$VC3RpQ9pQ!s?&SR!3FB8!'s{+R!3FB%R!3FB+Rs!$q/%!sB&SRteSRuQRt!$||+!tP,v!$||2!$_O76!$_O,!yQ+!s:,!tJ,w!$||+!tr,x!$||8!$_1'RyO2SRz!wi$y!zL0SR{!$}#+!sV,|!+`50I!wS%CI!wS2}!$|m+!$_O'R~!$|m5!$_O6S0!$|m+!$_O'S!1{8,G!5S|%6!$_@-S2!$|^/!$_C'S3eSS4QS3!$|e%!$yn%S5!$|e/!,MN&!$|e'!2H<&!$u<%!s5'!t=,6!$|o%!s@%SS7!/F|5!+Aq$SS!,y3%S8!$g{0S!+rX&!sN'!+rX0M!;BT%M9!v|1S!+rX&!&~v%S!+rX3F!$gn3S!+rX&!3-^%S!+rX,;Up+06G!sR,?!$}<+!3-:%S@eSSAQS@!$pB+!$`m'SB!$pB2HO!$pB6H!{/,P!+v5-SC!$pB+!$`s'SD!$pB8!$`R'S!/Xe%SE!zu1S!+rl,!sS,!+rl0=!-je%=!-je1S!+rl,!$a#'S!+rl6K!zu7!+rl,!-w;'S!+rl,=~!sD&L!zu/!+rl0!-$W'SMeSSNQSM!,gv8!,3$'S!${B%SO!u~&SSP!',95!?b0$SSQ!sT&!,8R$O2SSR!',9/;!+mm%;!3Bu'S!+rl<!2K9&!#5C$ST!t&&!+ry$O2SSU!$|t@!'|q+12;SSV!',#2U!#=x9V!#<x-SSW!',#sa!tg1X!',#2a!#B$86b!tg1Y!',#~!',#;!$v@$!#FD'SZ!uA/[!',#+SZ!#Gc97!8s52!uG+\!~]+!$we+S]!~]2!+l10!$x>'3!~]-!+9I-S^!~]+!$xJ+S_!~]8!'xx+S!+F?%S!-_41Sa!~]+!sS-b!${y8!'?/'S!7^B%Sc!~o2d!${y+!sS,e!${y56!~o7f!${y+!%<3'Sg!${y5!%;E'Sh!s8,!sn,i!t6,!sP,j!sh0!#D3'SkQ!${|'!$xL%Sl!${|/;!#;11!$x`%O2QP~!w^/m!${|%!$y#%Sn!${|5!'>}%S!3ua%So!#;#1!+tU%!sN+q!${|5!%:f%Sr!wJ&r!wJ2s!${|%!sN't!${|2>!#;44u!${|%!%:|%Sv!${|2!%:v%Sw!s3$!s_,x!sz&!sF'y!sY,!%:r%SzQ!$|#-!#?N+{!$|#2AO!$|#6A!{n,Q!3]I-S|!$|#+!$xP'S}!$|#8!%;0'S~!w@&~!{n1T0!$|#+!sS+T1!$|#8!%;8'T2!wJ%T2!wJ1T!3b8+!sS-!3b85!'&+'!wT/T!/Zh,!%;g'T!/Zh6!%;7&!s5,!sk,7!t3,!%;^'T8!se0!$zb'T9!wj&!$ww&T:!#Lb+QO!#Lb+5`Q!$ww%O2QQ!%>P-T;Q9!sC+ST<!$|#;!#>%'T!'A?$ST!#yf$QT>!#Lb0T?Q9fQ!sL+@!$|#;!#>B'T!$|S%T!0w5%T!0w51TCQ9lQ!sL+D!$|#8!#>i'TE!#Lb3TFQ9pQ!s?&STG!$|#8!+W5'TH!sh%TH!sh,IQ5`Q!s?&STJ!sb3!2C^'T!+,|%TLQ1!'pWq!'/F`3Q1yO1!1fg1!$|ER3!$|E0!$|BB!${mE!1Y%+OQ26O1STM!&iI'!'rXH8NQ1wQQX!1{D$!se$!yP&!${O+8p+07!%mD$2MO!&PT~!&PT~!&PT~!&PT~!&PTY!#45$!#sE%!x1$6!550'!s5+!x_&!&#h~!&#h~!&#h~!&#h;f?QRMQRNQROQRPQRRQ!#fGIRTQ!#es=RVQRWQRXQ!#d+IRZQR[QR\QR]QR^QR_QR`QRcQRdQReQRfQRiQRjQRmQRnQRpQRqQRsQ!#\W$RvQRwQRxQR{QR|QR}QR~QS0QS1QS2Q!#XW$S5QS6QS7QS9QS:QS;QS<QS=QS>QS?Q!#U>$SBQSCQSDQSFQSGQSHQSIQSJQSKQSLQ!#QP'!#P{$!#PS$!#P8$!#O[,!#O8$!#N^`!#N;$!#Ma~Q@wQ!#M-$S\QS]QS^QS_QSaQSbQSdQSeQSfQSgQSiQ!#HC$!#H1$SlQSmQSnQSpQSqQSsQStQSuQSvQSxQ!#Dg$!#DZ$S{QS|QS}QT0QT1QT3QT4QT5QT6QT7Q!#@R$!#@@$T:QT;QT<QT?QT@QTCQTDQTFQTGQTIQ!#<K$!#<-u!%7jD!#:NH!0cV,!#:>F<!#:>/!0a}$!#:>22!#:>,L!#:>~!#:>~!#:>~!#:>~!#:>h2!#:>0!s5'!x_&!#:>~!#:>~!#:>~!#:><>f=fRp+03P!#:G_!#:;-!#:S-!#:G~!#:G~!#:G~!#:G[@uQ;:Q?e!#:G';9Q@vQ93!#:G~!#:G~!#:Gs!%7@V!%6X,QZ!&SQHSTN!t=&!%5~'!4OA+!%5~-STO!#9j-!#VT%S!#9t$VO!'TZ~!'TZ~!'TZ~!'TZ~!'TZYNQ!$d<&6!5_p+!#9|,!4fC%!#9o~!#9o~!#9o~!#9o<Qp+03T!#9k~!#9k~!#9k~!#9k~!#9k~!#9k~!#9k~!#9k^TNQ!#81$!#^5&!#pL%!#81%P!#81~!#81~!#81~!#81~!#81`f!#8118!#81~!#81~!#81~!#81LPfOfFf;p+05Jf`f:p+05IfZfG!$WM%R=Q1!%B&&2@f0!#rF-!$W@&1!$`?%1KQ1;QR>O2g03>USTPQR=!#7x-f1!1oA$TQQ9=!#D53!&z1%!#D:+!'sbZ!#ja%R=O2STR!%TL&TS!saATRQ8\!%TD,!1?5=!#rp&!t0%TQ2!vF$2EO2!1?H+i3^6!3uZ$!w0$^i3_!s6%!yh%!}d%^STUO2O6OtQQsQ!$T>$!$Tu%R>Q!$Vx>RGQRH!$V7`p+05]!$O=%^!$O='^!#G%&!$[}$f!s0'!$T>-!-;:%!$T;,!s8$p+06Df0ORQ8B!%M>%!s/f!$l3$wQ1|QQsf:!$ZT>!=]7/!%2p+!%7t-!$ZQ+gO2STV!$ZQ/g!$ZQ%!AQ6-f2f!7d|%!sa,dO2ST!6qZ+5cO2STXp!%8YS!$ZY$Mg03?fSTYQR>O1STZp!4@E$if!64-/Q1wg03A1ST[!%3J3!wv$!,1'&!s3,!%+A,!7wA&4!sb4f!sb/f!sb28!sbA!vT&?YO2ST\!s6+Q{!%4m'O3!$`w$Nf0!u9'B:ST]!&kx%!s='Q1GQ1Hf0O2ST^Q1w!+[l$f0!uD/!+]Z,hO1!%4Q$CCST_!%#v+!zd0iO1f0O3O!1}&$0O7!s~0f!s~28!s~,Q!sy7j!sy:Q!sv%T\!+aF3!$5b'!&n7,ST`!5m?+!#d%$0121O2i3`3a7!$rM$`O2i3a3a6!s5%a!sL%3Y!s-&Z!s-&[O2i3b3a2!sM%bO2i3c3a!$sG%c!sL&]!%O+~!%O+/!%NpL!$^]'!%U;&p!%=8FOFf!%Sq$!#3^v<!#3^>!7qw/!$y?+!#3h-!~k,iO2ST!&m[&R0!#3TDfO2ST!s6-eO2STcp!%E9S!#3T$OQ!#3G$N!#3G6Q!#3B:h!#3B-h!#3B1j!#3B@h!#3B-!:ev1!sb=R1QR!#3'2P!~l'!~~+!s8,!~t6h!~t2j!}t2k!~o2k!~oEh!~o2!sy>j!sy:!~o&R1Q!~J;!~C'!~<C!~5'!~-'!{\u=!{\?!@He/6Lp!{a6!zs,jO2ST!&mU&R3O2f9!{\8TVQTbp!%MZS!{B%P!{B&O!{BPi!{B/i!{B2k!{BAi!{B/i!{B2!sb<R4QR5!{B2Q!{B4Q!{B?i!{B2k!zG2l!{B2l!{BEi!{B2!sy>j!sy:!{B'4!{Br!#:B/!#C>7p!#:V&!#5jPp!#:V-5!:}q%!%S:,dO3STep+06!:}t-6Mp!{X&!%Vy&!#:V1eO!#:V+a!#:O%!s,%!&}W-!#:V+6!#:Vd!}o1?!}o?!:^@/6N!uG0!}y&!}o,lO2ST!%c7&R6O2f;!}o9!<?#+5h!t$%!%X_P!}y%R!}y&Q!}yPk!}y/k!}y2m!}yAk!}y/k!}y2m!#FY@l!#FY%!1g7&l!#FY6S!~84S!~8?k!~82m!}=2n!~82n!~8Ek!~82!sy>j!sy:!#FE&g!~8l!{Rl@!{R?!7y0/6!yy$!{W3!zv,mO2ST!5wS+!s9$!#OY&<f8!{\7dQTap!%a8S!{R%S!{R&R!{RPl!{R/l!{R2n!{RAl!{R/l!{R2!sb<R7QR8!{;2T!{;4T!{;?l!{;2n!z@2o!{;2o!{;El!{;2!sy>j!sy:!#:M&7!{;j!#:E/!#6Q2p!#:Y/!%gX]5!>7O%!%'L,!=vx$6!>7O-6Qp+06Pp!#Zh&j!#:B2iO!#:B+!5x,%!;%;$!%3F-!#:B,:!#:B[!}e1B!}e?!=aI/!u9,!}o/!}e,oO2STi!}e0o!}e'>f:!}e7!9gA+5k!t2%!%l3P!}o%U!}o&T!}oPn!}o/n!}o1!3xT&!}o;n!}o/n!}o1!sb>!v2&!#:C$j!%Py+!#:C4V!~-4V!~-?n!~-1!,%S$!}3,61!~-161!~-En!~-1!sy?j!sy:!#:C&j!~-d!{KcC!{K?!:hk/6Rp!{P6!ze+60O2STk!{K/60!{K'?f;f7!{K5hQTfp!%tSS!{A%V!{A&U!{APo!{A/o!{A21!{AAo!{A/o!{A21!{A@6!2Gt%Tl!s6+!{A6W!{A4W!{A?o!{A21!zF22!{A22!{AEo!{A2!sy>j!sy:!{A'l!{Ab!#:A/!#6^7p!#:U&!#My;!#:UD5!>2p%!%=w,!=s,$6!>2p-6Up+06Tp!#n?'!#:A2mO!#:A+i!#::%!s,%!%M~-!#:A+>!#:AR!}k1E!}k?!@j%/!u'$6Sp!}u1!}k,2O2STm!}k02!}k'Af=f9!}k5!<B0+5n!t2%!#RF@!wK3!}u%X!}u&W!}uO!zN%J!s3/!}u-3!}u@!sb+f!sb28!sbA!v2&!}u%n!s6+!}u6Y!}u4Y!}u>!,:4%!}u,3!|z24!}u24!}uD!sy/8!syBj!sy:!}u'n!}u\!{:Z!%Q<?!=fN/!}D,!{?/!{:,3O2STo!{:03!{:'B!#BN%!{:2kQTip!#j'5p!{5@!{0%Y!{0&X!{0P2!{0/2!{024!{0A2!{0/2!{024!{0A3!{0&p!s6+!{06Z!{04Z!{0?2!{024!z525!{025!{0E2!{02!sy>j!sy:!{0'p!{0Z!#9w/!z18p!#:3&!#MS;!#5fE!>-[%!$$h+6!=o]$6!>-[-6!tS$Xp!#t\'!#9w1!~X%!#9w%m!#9p%!|;%!$%m,!#9w,B!#9wI!}Z1H!}Z?!8'k/6W!u9$p!vY1!}Z,5O2STq!}Z05!}Z'Df@f<f8!}Z3!<E3+6!$'%%!w=Q!}d%[!}d&Z!}dP4!}d/4!}d26!}dA4!}d/4!}d26!}dA5!}d&r!s6+!}d6\!}d4\!}d?4!}d26!|i27!}d27!}dE4!}d2!sy>j!sy:!}d'r!}dT!{%QI!{%?!@}1+STsp!}$'!{13!zF,6O2STt!{+06!%cs&TufE!#Ay'!{/0oQTmp!#YnC!{&3!z}%\!z}&[!z}P5!z}/5!z}27!z}A5!z}/5!z}27!z}A6!z}&v!s6+!z}6]!z}4]!z}?5!z}27!z&28!z}28!z}E5!z}2!sy>j!sy:!z}'v!z}R!#9[/!#83+!#6<6!#Lm;!yTF!>&o%!$-i,!=le$6!>&o-6]p+06\p!#su'!#9[2!%zo&p!#7%+0!s,%!$/n,!#9[,F!#9[@!}O1K!}O?!:yW+STw!u-$p!vN6!}O,8O2STx!}O08!}O+yfGfC!#W9%!}O0q!sg,4O2STzp!w8T!}\%^!}\&]!}\P7!}\/7!}\29!}\A7!}\/7!}\29!}\A8!}\&{!s6+!}\6_!}\4_!}\?7!}\29!|a2:!}\2:!}\E7!}\2!sy>j!sy:!}\'{!}\L!zyHL!zy?!84R+ST|p+06[p!z~6!z8,9O2ST}!zy09!zy+~fH!#AU,!zy-tQTqp!#3'S!zl%_!zl&^!zlP8!zl/8!zl2:!zlA8!zl/8!zl2:!zlA9!zl%U0!s6+!zl6`!zl4`!zl?8!zl2:!yq2;!zl2;!zlE8!zl2!sy>j!sy:!zl&U0!zlJ!#9B/!#7r+!z-7!#L8;!yQF!>#^%!$,i,!=j<$6!>#^-6ap+06`p!#rr'!#9B2!}t$!#9B%5!#9;%!s,%8!t',!#9B,J!#9B7!}>1N!}>?!=kO+SU1p!v@;!}>,;O2SU2!}>0;!}>'U3fJfF!#VK'!}>-x!sg,7O2SU4p!w&T!}K%a!}K&`!}KP:!}K/:!}K2<!}KA:!}K/:!}K2<!}KA;!}K&5!s6+!}K6b!}K4b!}K?:!}K2<!|P2=!}K2=!}KE:!}K2!sy>j!sy:!}K'5!}KD!zh?O!zh?!;,D+SU!|n$^p!zm6!z#,<O2SU7!zh0<!zh+8fK!#@}/!zh+}QTxp!~dT!z[%b!z[&a!z[P;!z[/;!z[2=!z[A;!z[/;!z[2=!z[A<!z[&9!s6+!z[6c!z[4c!z[?;!z[2=!y`2>!z[2>!z[E;!z[2!sy>j!sy:!z['9!z[B!#8x/!#7P+_p!z'5!#KU;!yNF!=|k%!$+D,!=h5$6!=|k-6ep+06dp!#qQ'!#8x2!u~$!#8x%9!#8q%!s,%!$<B-!#8x+N!#8x-!},1Q!},?a!},-!t{$!v28!},,>O2SU;!},0>!},+<fMfI!#UW,!},'U!+A++6:O2SU=p!vtS!AD[$6d!}:&c!}:P=!}:/=!}:2?!}:A=!}:/=!}:2?!}:A>!}:&>!s6+!}:6e!}:4e!}:?=!}:2?!|?2@!}:2@!}:E=!}:2!sy>j!sy:!}:'>!}:<!zW6R!zW?!=pp+SU!{x$!}h8!yn,?O2SU@!zW0?!zW+AfN!#@J0!zW'7QU!vd$!~EQ!zJ%e!zJ&d!zJP>!zJ/>!zJ2@!zJA>!zJ/>!zJ2@!zJA?!zJ&B!s6+!zJ6f!zJ4f!zJ?>!zJ2@!yO2A!zJ2A!zJE>!zJ2!sy>j!sy:!zJ'B!zJ:!#8V/!#7-+cp+06bp!z$0!#Ji;!#8jE!=zB%!$&Y,!=f^$6!=zB-6ip+06hp!$rW+!#8V1AO!#8V+!:=h$6<!s,%!$2:-!#8V+R!#8V$!|t-T!|t?!8Ap+SU!tO$!u|7!8As+6AO2SU!8R3&L7O2SUEfPfL!#TP-!|j'!&LN+6=O2SUFp!#<HS!|w%g!|w&f!|wP@!|w/@!|w2B!|wA@!|w/@!|w2B!|wA!32n$SUG!s6+!|w6h!|w4h!|w?@!|w2B!{|2C!|w2C!|wE@!|w2!sy>j!sy:!|w'G!|w4!z<,U!z<?!32R+SU!u{$!}?8!y],BO2SUI!#82/B!#82'JfQ!#?e0!zF'@QU!sd$!}tP!322$6h!z9&gQ2if1!z9KA!z9/A!z92C!z9AA!z9/A!z92C!z9A!393$SUK!s6+!z96if1!z92!s8+!$w+$1O2SUL!yH,!uL0!zC-C!yH2D!zC2D!zC=!uc0!zC-!sy>j!sy:!zC$1QUK!zC2!#84/!#6d+gp+06!tJ$!#8H+!#I};!#8HE!=xI%!$$n,!=ee$6!=xI-6mp+06!v3$!#jO$!#842EO!#84+!-A8%@!s,%!$%s,!#84,V!#84$!|p$W!|p?!;@_+SUMp!uq5!|z%!|p,DO2SUN!|p0D!|p+OfSfO!#S`-!|p'D!sg,@O2SUPp!#;}S!|}%j!|}&iQ2if3!|}KD!|}/D!|}2F!|}AD!|}/!3;r1!sb>!v8$E!|}&Q!s6+!|}6lf4!|}2!s8+!|}%4O2SUR!|&,4!u?/!|}-F!|&2G!|}2G!|}=4!uV/!|}-!sy>j!sy:!|}$4QUQ!|}3!wf>E!wf/E!wf2G!wfAE!wf/E!wf2G!wfAF!wf&S!s6+!wf6m!,#5&!wf+!s8+!wf%5O2SUT!vk,5!u?/!wf-G!vk2H!wf2H!wf=5!uV/!wf-!sy>j!sy:!wf$5QUS!wf0!#5c/!#4;+!u>$!sp$!#5w+!#G2;!#5wE!=u#%!#|v,!=c'$6!=u#-71p+070p!$nK+!#5c1IO!#5c+E!#5\%!s,%!#yi-!#5c+ZO3f0!z;<G!z;/G!z;2I!z;AG!z;/G!z;2I!z;AH!z;$!s3+!z86of7!z8170f8!z8/8O2SUU!y=,!-lN%!&Kw%!z8,J!y=2K!z82K!z8=!-jc%!sy/8!syBj!sy:Q!sv&!ug$I!ut%!zB0!u`/1f9!u`/9O2SUV!te,!9j_%!&Mc%!u`,K!te2L!u`2L!u`=!-n:%!sy/8!syBj!sy:Q!sv&!u`$J!u`3!|z/!{R-op+06np!}60!#?x;!}6F!=m\%!#pR,!=]:$7!=m\-75p+074p!$\g+!|z2M!|z-I!|s&!s,%!#iu-!|z,^!|z%!x5'3f;!x5/<O2SUW!w:,!9f@%!&Po%!x5,N!w:2O!x52O!x5=!9h3%!sy/8!syBj!sy:Q!sv&!v[$M!x54!uL+=O2SUX!tQ,!1D'&M!uL2O!tQ2P!uL2P!uL=!9gy%!sy/8!syBj!sy:Q!sv&!uL$N!uL1!zY0!y1+7!yM%!zm1!#8n;!zmF!=eJ%!#^p,!=Ut$7!=eJ-79p+07!uL$!#D0$!zY3Q!zY-!:oI$6L!s,%!#_u,!zY-b!#G:$!wy$?O2SUY!v~,!&bb&P!wy2R!v~2S!wy2S!wy=!&Xc&!-yu1!sy?j!sy:Q!sv&!wy$Q!wy2!t?+!0<k%!6^7%!u:,S!t?2T!u:2T!u:=!38I&Q!u:2!sy>j!sy:Q!sv&!u:$R!u:/!z30!xc+77!y#$!zG1!#6#;!zGF!=]^%!#Tv,!=Or$7!=]^-7=p+07<p!$;C+!z32U!z3-Q!z+&!s,%!#Kr-!z3,f!z3$!vl%!8+#%!v\%!wg-U!vl2V!wg2V!wg=!/`%&T!wg2V!sy2W!wg2W!wg:D!wg&U!wg0!t=+!2AB&U!t=2W!t=2X!t=2X!t=:E!t=&V!t=,!x|0!wT+7;!wp$!y81!#4J;!y8F!,1t%!#Q#,!=I]$7!,$+-7Ap+07@p!$#D+!x|2Y!x|-!,03$6T!s,%!#R+,!x|-j!x|-!9hp%!4Jj%!vj,Y!vj2Z!vj2Z!vj:H!vj&Y!vj-8JQQs!#UU=7=!#UU,Z!w3<!#Tl+ZO2SU[!#UU/Z!#UU'\fifefaf]fYfUfQf!8rK%!sd,WO2SU!#qI,VO2SU^!x&ThOO!w^$!#Ub$7?Q2if!BuS,!ui$!y[-!x3+7?!xO$p!yo0!#3r;!yoF!=Po%!#LT,!=Ei$7B!y[/Ep!1u}&!#C$$!y[3]!y[-!'13$6!;Eq$!#MY-!y[,SU_f0O3i3d3ms!'Lx$dQ8JQ1<QR>Q1<!ur&U_!xf?!=QP&SU!%?>$!|x9!wp,[O2SUa!xf0[!$\G&jfffbf^fZfVfRfN!xc3XO2SUbQU]p!}_T!xV%A!ve%@Q2if!==J/!v0$:g03DY!xY&!xT<!uK$!xTZ!td$^!xY&!#R&+[!xY%!C8k-!xT$!2ru$!#yt%!xY2\!xY-!xR&!,:x$!#S/-!#36,Ip!uK+QR>Q!}Y?U[Q!}7<U]Q!|uWg03F!v9$A!tW%Cp+07Bp!#d0CFfAf=p!#T='f!'U+$BQ1F!sn9!v;&[O1!ss2O9g03GKSUcQ1H!#Tl8ZO!#Tl,!8CL+!#<G$!+mr%SUd!#To:!se'f!se28!se0e!#Tr:[!#\/%f!s6+Q{O2SUg!#Tx,SUh!uf$fJQU`Q!3~D+!ur$VO!3~W'!wg$3O1!s604!s625!s626!s627!s628!s62?O!,Pt-!s$0SU!xd$QfBf>Q8O!4%l+U`g03HaSUjQ1tO1SUkO2SUl!w:,O2Q1NQUdQU`O2SUmO2SUnQ1!8eU&Ul!v~,!sQ&e!sQ&oO2SUp!sQ0U!/0x%Ug!sJ&qO2SUrQ8rO2SUsO2SUt!&'L/!%rK%1!s%-!,t>$!,q|'i!s/'e!,s&$Uu!,qN%SUv!-Qe,Uw!,qP+!5I'vQ!5?]$>{!&`\M!-NJ+UxO7SUy!,h+_!,nG%{!&`R&PO2SUz!5J+2U!,hB+!5CE\!/h#1!#9b$|O3SU}QUzO3SU~!uV1V0!v[GU}!sV+1!,i;$!,i,RSV!5OQ1`Q?;Q1N!4j=$SV3O2SV4!{a%f4!vB$!s?%5!42f/!#<,%V6!vd%V7f!s_$8Q1NQ?=QV!3y83!&=i-p!,f-,SV9!#ra$c!#4c%`O!#52&^O1!#=H+BO2SV:p!@kY%6V!'`J%@i3e!%xF$!%~|$!%}P$^!s2%Q8OQUpQUs!|?6V2Q!tH-8!tH+f!tH'!t;%]!t;0!t1:rQ8r!}J?!|h-!5JQ~>~Q?A!{4%!5Q6'QU!,tQb!t&&yQ!|84!|5`!{f&!u/'Ak!&ko'!uaJ!|g%Q{O2SV;!th%!|++!|%SSV<!{x1IQV!;]\,!{l+!{i&V7!s=%?YO2SV=!sO-!t]%>!{fHSV?!z>&p+06_!z/%!#SM$V!5R;&!z/69t!,~I%1wQUnQUtO2SV@eQV@e!#9?+1JQU`QUjg03IASVAQUiO1O1SV!|U$C!#:Z/Um!#`[%!uR%C!#:L/Uo!sC2UfO2QUqO2!'wP'eg03JOSVDQUhQU`QVBO3e!,fu&!#>4$UiO4g03K`SVE!#@Y;[!#@Y-[!#@Y1!;X|&VF!#@Y:[!#@Y-[!#@Y1!se+G!#@Y:\!x<&!#PU&\!x:&I!#@Y-VJp+07CfKp+06`!#Jp/!'e=&SV!sC$TfCf?!#?,-!sX%2aQ!sF%`O2SVLO2SVM!uh,!y_%VF!sG&O2SVN!wC-M!uS,!sP&G!sP-O!sP0V!0%`%VI!sI-P!#?+$VQO2SVRQ!#8U/!&2K1!#>@[!5_2C~!#4N/SVSO7SVT!#<ae<F!-`c&!#3%&U|O3Q<F!x%%U!tF2V!5_ZG!#</6W!vX1`Q?5Q1Nf!5[d$VXO2SVY!xf+f1!xc$6!/#y$SVZ!#;o$[Q!5^LDSV\f!&RX%6!&2U'!#MZ$!z4'@O2SV]p!#h#%1a!5^S'8OQVOQVQQVWQ!sm%8!sm+f!sm'!s`-[!s`0PQ8r!y2=!#:b~>y!#:b'!#Bp+V^QVS!#9fa!xn&!t3'AkO3SV_!#9iNyQV;O3SV`!tk0!yYQSVa!yP0!y9%2!5^G$0O2SVbQVX!#9_+ZQ!#9U&V>!/-S8!#9D+c!$|]%!xE-6R!4FP'!#9,-VNQVRO2eQVDQV!#4H%VL!#7\%IQ1H!#57&VKO4g03M:SVd!#7^;\!#7^-\!#7^1!;V3%SVe!#7^:\!#7^-\!#7^1!se+f!#7^:]!#7^%g!s6+!#7^$h!#7^/ip+07DfLQ1qQ1vp+06OfD!#OL/1qQUjQ1uO1O2SVj!uE,!wE&e!5[t$VkO2SVl!#6j,j!u1,!sQ&f!sQ&mO2SVn!sQ0Vg!sJ&h!sJ&oO2SVp!#7>%!s8$!}/+!&_lS?R!|0C?QQ?O!zpKSVs!zg0?7!5[t,!zk%tO2SVuQ1`Q?UQ?T!z\7SVv!#4s'_!#4s']O1!8G9$3!#3|,nQVqQVsQ!sX%8!sX+f!sX-P!sX0p!#4V&!085T!#QvV!4Z~$!5cn&Q?Q!5drbPQ!4ZO-!#;'I!#44$w!tZ0!xBESVx!x9-G!x9%Vt!#3q'8FQA!8[_'f!#H#&y!DJ~%!xF/SVz!#3p$^p!@xo$!#3h6lQV!{9${eQV{!#Eo0!|x%VAQ1v!#Ej$|O2SV}!}$0Vk!#EM/}!|r0V!#F/0}!|d%Vo!#Ej-QVDQViQ1qQV|O3eO9!/xk$!~`'O4Q!+]j,!#c>+7Bp!#jP4!#q26!#dzJb!#4d8^QA~O2SV~!s6+Qx!$5A<^!+Q4,6^!+Q4-O3f!C]J-7Hp!0'|&!$#T$!#eW2!+kZ&!vk%!#eP$!s,%!$/d,!#eW&SW0!+]a&!v@~!+]a%!$10,!+]a$7EQ!tN%!#l4<!+]_/!#is8!#kN+^O2SW!,sI&V~O2fm!#gU0!#gS&aQU[p!#jCS!#kr$!:,e'!4V%3QiO1SW2!+,e/W!t#$CQ2if!C`/,g03NPSW!tH$Gp+07FfMp!wID!#l_6!wXZ!uQ3!vG4R>p!$V@1!yt%_!#i8$!$@R<f3f=f!sJ$Uf!z4$S!#3P$OOgQ!+]\&!#s6+!uc8!uT^6!+]\86_!}C%W!%#M&_!}C@!+^2-6_!}C2!%y8-7Ip!}H&!$Ol&!}C2!&H+,6]!}J0!$:-,!}C'!+^>%OjSW!u[$Fp!vI?!xw^6d!}G&!tS,aO3SW7!#D+8_!#D+-_!#D+1!9$+,!#D%6_!#D%-_!#D%1!sb=!#F0%!$D,,`!$D,2SW8!s];!xZ%9!s`,!xZ>!+a,-6!+a,/O3SW!vt$Gf!>&b-7Jp!xg&!$7_%!xb3b!xb-^!xi0!$?o,!xb+1f0fGfCQ11Q!+`x&!sN-!+`x%SW;g03QDSW!4]b+6_O2SW=!55{%_!7<7$W>Q1!+L}-!wy$!+aK76!+aK16!+`]%SW?!wZ$!+NP1f!so8f!so28!so0@!so7!w-$!+_z$SWA!+_}16b!#?{$WB!sa&!+UA'!u_+`!u_&CQ!v&'!+;i$6!+^p$WD!s;$!s8'!'Qy$WE!v46!+_n76!+_n16!;b{'!v1:!sl4f!sl28!slB!um$d!v-$!so/!s<%!{Y$!v$3!uX-!0f8'WF!v,&!Bh@&6!2hF$WG!s;$!s8'!sS&H!v,6!+_A3!s<'!v,0g!v,B!+`/76!+`/16!+`/A6!+^r76!+^r8!uX/!/oS'WI!y4-!sA$!01N$W!-1d$!s8'!ya&K!v,6!+^~3!s<'!v,0i!v,B!+_l76!+_l16!+_lA6h!v,%!so-!s<%!v,8!uX-j!uX+L!v,,2!yO$!+31$WM!vZ$!s8'!/<%$WN!v,6iO1!+]{-!s<,!v,0k!v,B!sl4f!sl28!slB!uo$!+_]$!+_Z16j!v,9!uX-l!uX+O!v,,31p!,lv$O2SWPQ!Avo&6m!/a1&WQ!v,6kO1!+__-!s<,!v,0m!v,B!sl4f!sl28!slB!uo$!&GG$!+a>16l!v,9!uX-n!uX+R!v,-7p!,n2$O2SWSQ!@p]&6oO!,YH$SWT!v,6mO1!+`5-!s<,!v,0o!v,B!sl4f!sl28!slB!uo$!+al76n!v,9!uX,70!uX+U!v,$w!v0'Lp!,o`$!#S?$!s5+!<y:$!s?%O2SWV!sY-M!sY1!s5'!>L/$!sY,W!vi6oO1!+b]-!s<,!vi/!si'!vi<!sl4f!sl28!slBJ!v1$!vi%!+d<070!vi9!uv42!uv12!uv+!+\E%SWX!z6'!7bA%7!+>0$W!/IG$!s8'!/I\$WZ!vK571O1!+du-!s<,!vK03!vKA!sl5f!sl28!slB!v5$!&'/$!+fT172!vK9!uX-4!uX+[!#=Y&!6bq%7!'~F$W\Q!/LN'5!#4q']!v,63O1f!0+[$fC!v,,3!v,25!v,B!sl4f!sl28!slB!uo$4!v,%!so-!s<%!v,8!uX-6!uX+^!#=Y,!#Ud&YO2SW_O2SW`Q21QW_!43S$Wa!v+65O1f!+32$fE!v+,!%nB177!v+B!sl4f!sl28!slB!un$!%nM$!so/!s<%!v+8!uQ$!ui+ZO!460%Wb!v/&!7cT&7!7c$$WcQ!'ge&79O!7cW$SWd!v067O1f!4gM$fG!v0,!%fn17!:uQ&We!v3<!so4f!so2!tm,!v3>!%f|$!so/!s<%!v38!u[-:!u[+f!v0&!6cK&7;!v0%gQ!/wi';!#;+'h!v069O1f!-4-$fI!v0,9!v02;!y:B!sl4f!sl28!slB!uo$:!v,%!so-!s<%!v,8!uX-<!uX+i!v,$!uX1;O1f!17<$fK!uX,!%Rb17=!tj/SWj!u[6!so4f!so28!so6k!u^6!%Ux$!sr/!s<%!+zV+SWl!s^8Qn!s^8!+v5'SWm!s^8!vv$!s^5!vv1SWn!s6%SWoQ1wQ!u{%WkQ!s>%Q!v38<O1f!-9|$fL!v3,<!v32>!xhB=!v0%!so-!s<%!+}`>7=!v,%!s[5o!s[@!v&$!s[5!yz5O2SWp!#DG,Lp!$GB$O2SWqQ!#A@'?!#A@'!sB&r!tE1!z,$=O1f!4s2$fM!zC,!%Ok17?!|uB!sl4f!sl28!slB!uc$!%Ov%Ws!sr/!s?%!#Vy$t!v#2Q!ue/@!ue+!8~;$Wu!vA-Mp!+1y$O2SWvQ!#A0'A!#A0'!sB&w!vA6?O1f!+CX$fO!vA,?!vA2A!vAB!sl4f!sl28!slB!v$$!5S:$SWx!sr/!s?%!#4;7!ub-B!ub+B!ub%y!#4B0f!tN&f!+Ef$fQ!tt,!%<V17C!#3Q0z!tw6!%?_$!sr/!s<%!#3Q-{!s^8!|J$!s^5!#3Q,|!s^8!v7%}!sa6!yR$~!v:-SX!6cU$X1!x]6!uy4k!uy22!uy-SX!wr-WzQ!t#%Q!v18C!v1%!2=2$fR!s<+!#3R?C!v-%!s[5!#3R>C!v'%X3!s^6{O2SX4O!y?1SX5!x{1!sT$!%:y$f!-Mz$fS!s<+!x2-X6!tM6D!u&%!s^5!x2,X7!s^8?Y!s^8!#8]1X8O2SX9!x&6CO1!se/!s<,!x&0E!}aB!sl4f!sl28!sl5X!;9u$!v-8E!v-%!+NJ$fT!s<,!x2?!%<+%X:!s^6!x2$;!v1-O2SX<!x06F!tH%!2CW$fU!s<,!wP-=!tK6!%8i%X>!sa6!tK$?!wV0@!wQ6EO1!sc/!s<,!wQ0!%:A%SXA!wT<!so4f!so28!so-!wT'!@MI$!uR8G!uR&B!DtE$1fV!s?+!uR%C!uR0D!vu6!%4k$SXEf!4-p$fW!s?+!si%F!v{'GQ8!#<d6GO1!sa/!s<,!v;0!:Za&XH!v;<!so4f!so28!so-!sl,!tf$!s7%!s2%!ti,IO1f!uS$IQ21fZ!tl,J!tl2!:QN&XJO2SXK!$GV%!sm'KO1f!8'6$f[!sj,K!sj2!:PA'f1f0O4O!8S%$R!s+$SSXLQXIQXKQN|!$NJ-SXM!uw,JO1fZO2SXN!t9,f!t928!t90SXOf:!tz'f!u@&f!3Bs$f\!sg,L!sg2!?rT&XP!t}8]SXQQXNQXO!t}4R!yP,L!#6Q$[O2SXS!t?'!tm$QQxO2SXTO2SXUf9!to'!sC$N!s\%!5/r$f]!s<+!#7/$!t[6{SXVQXSQXU!t[4W!s},M!~|$SXXf\O2SXY!t'2o!ue%Zf8!t[0O!s\&[f^O2SX\Q21f^!sB,oO2SX]O2SX^!tg6\SX_QXYQXZ!tg4`!uf/!|n%af!so$b!t12!|q$cO2SXdf7!tj0P!s_&ef_O2SXfQ21f_!sB+!s_%gO2SXh!tj6WSXiQXbQXd!tj4j!,Cr0k!x~&!Dnw$!tj%!s<,!{H0!:OW&Xk!s,%lO1SXm!~$6!su4f!su28!su-!sr%nO1SXo!#595O!u}&p!sx$XdO2SXqO1SX!$hW%XsO2QXl!#GF&!u/$OO1!vS%t!vS'!s?,!uH0!:O#+N|Q!sT%`!sT,P!sT2!?l6&XuO2f7f1O1Q21fa!sW,Q!sW2!:IS%SXv!t0$!wH%f0!s`$N|QOIQN|f0O2SX!'bW$!'fk$V!x0$Q!x<%f0O5!s0$VQXmeQ8OQXoQXsQXn!uh'f!uh0x!uh,f!uh28!uh-SXy!uk&x!uk,f!uk28!uk0zO2f6!uk1f!uk28!uk-!uh8!u^&]SX{!uaAo!ua%rQ8rQXqQW<QXfQXh!sj$f!u$'!tL$!{p&|O2f3!tl/!u2$!sC&}!t[?W!tXAr!$]~+!sU-!'jy$!u;%]!x&'012F!s]%!sg+!s<%W!sw,!s+$\!s6+!,IQ${f4!s6&X!s+$|f>!s6&E!s+$Yf=!s6&\!s+$]fJ!s6&^!s+$Dp+022!s9&_!s+$up+021!s9&v!s+$wp+02!so'x!s+$tp+047!s9&y!s+$zp+049!s9&{!t]%p+04;!s9&}!s+$sp+04n!s9&~pB0130p+05<!s9%3!%%D$2p+05!uA&3!$~c$rp+05@!s9&!5uN$5p+05B!s9&!-$>$7p+06S!s9&8!s_$q!s9&!,Nv5!}3$6aO1QW?!$2?:!sD$@!sD5WAQWB!$1e,f!7\7$013U!s+$VQR9QW8QW7O2e!sW$;QW<QW=Q!$/&2Jp+06!,gs$SX~!$,H5xO2SY0O2!#GK86!,gb%Y1!sa6oO2SY!#A&&!#@|$!tQ$C!tZ$DQ!$,P2!s^$d!#<X$!$'t4!#Nb=6d!#H4$!s[5!,W:0O2!tE$F!tN$GQ!$'q2!s[$!,cF$!$&=5!tN?!,cC76f!tN7GQ!$&^$WJQ!$&:2!s[$h!tN%!$$^4!tN?h!tN%!s[5!tN5JQ!$%#$WMQ!$$[2!s[$!,`s$!$##5!tN?!,`p76j!tN7MQ!$#H$WPQ!#~|2!s[$!,_c$!#}H5!tN?l!tN%!s[5!tN5PQ!#}i$WSQ!#}E2!s[$n!tN%!#{i4!tN?!,_i76n!tN7SQ!#|2$WVQ!#{&2Jp+07!'0'$!#yN5!#WJ>!,_A770!tN7VQ!#yQ$WYQ!#y,2!s[$!&~f$!#wQ5!tN?!,_\772!tN7YQ!#wr$W\Q!#wN2!s[$4!tN%!#ur4!tN?4!tN%!s[5!tN5\Q!#v;$W`Q!#up2!s[$!&fh$!#t<5!tN?6!tN%!s[5!tN5`Q!#tZ$WcQ!#t62!s[$!&]g$SY3!#rZ5!tQ?8!tQ%!s[5!tQ5cQ!#r{$WgQ!#rW2!s[$:!uy%!#p{4!tN?:!tN%!s[5!tN5gQ!#qD$WjQ!#me%l!s+$m!sH+jQ!#j}$WqQ!#jR2!s}$!&=$$!#hs5!tp?>!tp%!s[5!tp5qQ!#i2$WvQ!#h_2!s[$@!tN%!#g$4!tN?@!tN%!s[5!tN5vQ!#gB$WzQ!#dP$!#f$$W|!sH+zQ!#ag$X6Q!#_n$!#^6$X7!sH'X6Q!#]#$X=Q!#[e2!tG$F!u:%!#\M4!u:0X=!sw+=Q!#Z%$!#YI5!sa$H!sw%!#Z/4!v3?H!v3%!s[5!v34!tE%XLQXMQXQQXRQXVQXWQX_QX`QXiQ!#P22!sp$!2J2%Y4!#OA-!s?%QxO2SY5O2O2SY6O1SY!#dA,X\QX^O2SY8O1SY9!tS$QY6Q!#L,%!si$P!t&&:f_O2SY;Q!#RJ0!t,$<!#Kw$!sC%!#Iu,!sC$=O2f5!#Iu5!vO$!#Ir<{SY>!#Iu?Y7eQ8OQ!u,$QY8!u'2!#C7$?!u'%@!u'2oO2SYA!u'&@!u'2!sC$BO2f4!u'6o!u'A\SYC!u'A9!#Kz&!#Kx~!#Kx~!#Kx~!#Kx~!#KxJX~QY0!#KS4Y1QY!$Za,!#KQ7:!#KQ$OO!t2$!t>%XO6i3f3CT!+2`$fi3g3S!s3&gi3h3FR!s3%hi3i4SA!+30%iOTQTZg03QaSYDQR=QTUQ8iQR!2G=$QTT!,O}/!s=&SYEO2SYF!#\D-Q9[!sE,G!,-#+R!$AX$gQ!,,x$!sI+HO2QYE!,%E,YIQ9!sF-J!,,m%YFQ21QY!5sa'YK!sV'LQ9f!sV,M!,,O/Y!35d%Y!35d1YNQ9l!s[,!9N4,Y!5[W/YPQ9p!sN,Q!sN-EQR!1K6+YR!,Mf&!sQ'SeQYSQ:aQYKQYGQYIQYJQYLQYMQYNQYOQYPQYQQYR!t@$!uP%1f5!+:J$YT!u9$!9@B%!sw%UO2SYV!0&1,!0<O'f!0:x3YO2SYWQNi!0:W/jQN8!09s7SYX!$wxM!+;i9!7ZXB!-|>$8]!$r{'SYY!%=ZB!0/E:!06hITR!06h+?0Q<FO3SYZ!tO'8!tLZTS!%?a_!+>l%]!%?V2!s[F!%,S+Y[O8SY\!u:-!wBC!03H/Y]!02=P!13|+1!7\n$!zL%^Q!01$&!~=&?!=ur$Y_!|#'!#3?-f4!}5,!8se%!sc%f3!}%$SYa!#3O-!s++!%,&/!9'k'!01g$Yb!'#}$f8f@O6SY!+Eh$!+KP$!+I@$!+L4,!+Gx@2q!~8,1xO!%@/%!+H5F_O3O6fmfEO6i3j3SL!#97$ji3k3PC!s3%k!-,U'!,sA$10!--%05i3l3H!sS&l!--&1!sS6m3MI!sS%m!sSEn3WM!sS%n!sSEo3MU!sS%o!-0Z1!sS6p2E!sR%p!sREq2m!sR%q!tS713V!sR-r2b!09-$r!sREs2b!#<g$s!sREt2b!#;n$t!sREu2b!#=z$u!sREv2b3!sR$v!sREw2b2!sR$w!sREx2b!vR%x!sREy2b!s2$3y!sRC!sL$dO6!,}D+]O!,M^,!-2b+!-/J/!%cn&QR:!sJ/!ss$[i3z2!yz&zi3{2L!tY%{QQ\QQ!E=&$<!s%'GQ1Hf3O2!&6|6!#pN%5!:ty+!/oo'!,p\1O2!sT8!sQ'!sI$!#Av$p+06Ef4O3!&=D+F!&=D$QQ1Hf6!sn,_!tD5a!tD5RQ1SQ!01]'1xO2SYdO!+BO-YeO4!-5/Jc!vu&O1SYf!-5/4hQ!-4c8!3ZJ%!tc$!sp&bO1f8!-4^'bO1f9!-4^:!$rP&!tX0!s;'!s{$!-'8<!'Ir@!'t^I!+099!+/}L!-4J<!4?+/!$u8$!s:$!-'D$e!-'D;e!-4J4!+0uE!%+9%!%&@2AQ14Q!%&8-SYgO2SY!:w\56!@0J/!'Qt8QTX!%q^-5cQA~!xh$!s;&k!x-&O2QY!0&-'!{/1!58{0Yi!#Gl$jQYj!+DZ$p!'y;$!%rF/5`O2SYkQQf!x'D!+Hn3!&NZ$I!%,R6!s%2!-4e0ND!-4P1!s$12SYlp+06HQ2if9!%s@4!|F,1!-vl,!-4D7h!~7/!}D,!|D-Q^!}^2!-4?3!-tb4Jp!|2?!+?hPp!w,/5h!'We%!zF,!@%2$6K!|>/!&uT'!-qS&!$~''!-4?0f!{y+f!{y<b!s,%!{m&!-r;'5c!{f4!{?8G!{?0!'Z:7QTW!{?0d!{?7!5Zd$Ym!{B<!4JW0YnO2SYoO2SYpQYpf9f8!0%G$l!{E3aO2SYqQYkp+!+Q:R!{E%JQ!zL%IQ2if:!zL611!#O0-YnO2O2g03S1SYr!#;C;d!#9}4!3X90YsO2SYtO2SYu!s]8!sZ'!~C%v!#;O%SYwp+06L!$ra,!s[$?6O2SYxQ1W!&3i-5!5^1%fDf1!-/i+!3Y@'Yy!#Uf%!s>+!,~z-=]!%a`0SYz!-/i2!2fm/SY{O2SY|!-/l5h!sN1!67z%!,g235!1mt0Y~O2SZ0!tT2Z1!-/u8!1mo/SZ2!-&L3Z3!-&L5Z2O!%Du0ASZ4!-/uM!2do%Z!,ky%!s9$!0+s360!,c0/!u?'6!-0/F!'hp$SZ7!-0/1!-,P$!ve&;!t&48!-/x467!-,Y5Z!6i=0;6!v'3:!-/iS!?@b$Z;!-/i2=!u#-!,po->!sV%<!u93=!-/l5?!u97>!-/l;!$Z6%!uH1?!-/l+!-$J'Z@!{p'!s>'!{p%CJ!tb1A!6ed-!,~n+Z!/\e$SZ!29_%QZB!-/g1!6Q5&Z!29h2Z!1uN$!sy'!,f`'ZF!sW&G!,b'+C!$`~$gQ5aQZDO2QCM!#_\,ZHQ9!t7-IQ9bQEf!sC'JQ9fQ!5U_&ZK!3,,0a!#_I$G!7OX1ZLQ9lQ!4_T&ZM!,a%/!3js%!#_Q-ZNQ9p!s?'SZO!sV,KKQKJ!sN,P!#_Q%!2wj&ZQeSZRQZQ!--9+!,f:'ZS!--92!&aQ&!#bg&!s<-!/fb%!4fn-ZT!--&+!,fJ'ZU!--&8!,fS'Z!$MY$QZV!s{&!st'W!--#+!sS,X!0+$8!-$D'ZY!w#%ZY!w#2Z!--9+!sS,[!--95!2%E'!w5/\!--9+!-$Z'Z]!,ia4!-$&'!s5,!sk,^!--H/!-$T'Z_eSZ`QZ_!--H%!:/I%Za!--H/!zO'!--H'!3+[&Q;c!wJ/b!-->%!:/|%Zc!-->5!7wA$SZ!:Vb%Zd!,r=0Ze!-->%!sN'f!24+5N!sB&!%]e%Zg!w62h!--K%!sN'i!--K2O!,r=3Zj!--K%!-$d%Zk!24+2!3tm$p!&RM%!s\&l!--U+!sF%SZmeSZnQZm!--U+!:/7'Zo!--U2Q!{K3!s<,!-6^+!s:0SZ!,{0-Zq!--g+!sH,r!--g8!9NM'Z!04_%Z!04_1Z!5[>,!sS,!5[>9!9Mh'Z!04_%Z!04_1Z!5[>,!sS,x!--y5!:UR6Z!5[M,!9N%'Zz!,{04!7nB+Z{!s8,!sn,|!-/3/!sS,}eSZ~QZ}!-/3/@!#@C%@!6Q?&S[0!--y5!3D0%[!#;1%[!4%u&S[2!--y/>!0-5%>!0-5'[3!--y/<!6$W%<6Q5!--_$[4!--_@!3DS$[5!w,$12;S[6!--b2^!#<q9_!#;n-S[7!--bsj!tj%8!tj,9!--e2!:Ka5!s>$!:Ka0[:!--e~!--e<<O!#E4-[;O2S[<O2S[=!uG'>!--k+[;!#F_9!$s?$!sm,?!uP/!-:M+!/{#+[A!--n2<!~v77<!~v5!/zo+[B!~v-[!-:_+!sH-!-:_8!/zd+[!-:_%[!-:_1[!-:_+!sS-G!-/$8!-B;'[!%~C%[!3$}1[I!-/$+!sS,J!-/$5!#BX'[K!~y/[L!-/'+!sI,M!-/'5!#BF'[N!s8,!sn,!25b+!sP-!25b/!-%m+[!25b,!-B>%[!25b0D!#;l17D!#;l&!-'s$!-B0%[!6&y-[T!-/8%!sC'U!-/85!-B2%[VO2S[W!wg$!7280S[X!-/;%!sQ'Y!-/;5!-BE%[!Dcv%[Z!w]2[!-/;%!sN'\!-/;2!-BW%[]!wS0!:G}%!sD+!:G}27!8I\%[!sj$!,}|+[!:G}%!sF+!:G}+7!:IM%[!:G}/!/{s+[!:G}27!9GT3!s<,!|>,!s:0S[e!wN/f!-/P+!sH,g!-/P8!-&}'[!-PY%[h!|>2i!-/P+!sS,j!-/P8!-&y'[k!w_&k!w_2l!-/P+!sS,m!-/P5!-&u'[n!wi0o!-/S+!sI,p!-/S5!-&t'[q!s8,!sn,r!t9,!sP,s!sh0!-&z'[t!x&'!-'=&!#?8'[!9e3%[v!6c@5!#>h'[!0+{0[!0+^%[x!x<%!s6+y!x5/zQ9!sQ-!8GH;7!#?8'[!8Fz%[!#>7%[!8GH1[~Q9fQ!sL'\!8GH;7!#??'\1!sR&2!x=%\!-4g1\3Q9lQ!sL+!8GH87!0`T'\!8G/%\6!xA/\7Q9pQ!sB+8!-038W!sk+9!sO&:Q\!4A8+\;Q5`Q!sB+<!se3!8-X'\!-3#%\>Q!,_eu!$,}9Y[!$,}FNP!$,}'!,swB!swI!&LB'!&$7J!un'!#as+!1X}$!z7+f1O2S\?Q21!&6c$!xx'!$%h-!&$3&7^!&#O$jp+01iO!,PJ~!,PJ~!,PJ~!,PJ~!,PJY!xW'!9bE$f!&Or&!2T:%!,PA~!,PA~!,PA~!,PA;O2f6QYyQYzQY|QZ1QZ3Q!#f%IZ5Q!#eC=Z7QZ8QZ9Q!#crIZ;QZ=QZ>QZ?QZ@QZAQZCQZEQZGQZHQZIQZJQZKQZLQZMQZNQZOQZPQ!#]u$ZSQZTQZUQZWQZXQZZQZ[QZ\QZ]QZ^Q!#Yf$ZaQZbQZcQZeQZfQZhQZiQZjQZkQZlQ!#V@$ZoQZqQZrQZtQZuQZwQZxQZyQZzQZ|Q!#Qt'!#QY$!#Q1$!#Pn$!#PS,!#P,$!#OS`!#O,$!#NS~Q@wQ!#Mr$[@Q[AQ[CQ[DQ[FQ[GQ[IQ[JQ[LQ[MQ[OQ!#Ho$!#H]$[RQ[TQ[UQ[XQ[YQ[[Q[\Q[^Q[_Q[aQ!#E$$!#Ds$[dQ[fQ[gQ[iQ[jQ[lQ[mQ[oQ[pQ[rQ!#@S$!#@A$[vQ[zQ[{Q[~Q\0Q\3Q\4Q\7Q\8Q\;Q!#;l$!#;O?!1FQE!1Y%/!1VB,hO3QNf!1Wh/a!$Cw0[O2S\@Q!1WR3!1WB-aO!1Vy8S\A!1V|IN>f8!1TU,!s2;2!1T]18!1Ur+!sM-O4O4S\Bf!t=>l!t12NAO4S\Cf3!t/:No!t/1S\D!ti1O!1V&YQ!1U2fAQ!1U&'!1Tw/S\!1TXC!,]+\!&eb+\FQNM!&^uD!29]~!29]>!28/-AyO2!u,+GQ!1VOF!27f\!29?+\HQ!1U[F!1T,r!1w2'!1T%0S\I!1T-`!s+$K!s+$!/Ie$!1ShQ!1ST68O2S\J!1ST-Q1wQYb!$tT%Q1xf6O2S\KQNR!#A7%2Af:!$q}%!#AH%z!s7$?O!1S-&!6;=$!se&!C6~&xQ1Jf8QN~!#G@/!s+M!&V{7!s+$!1Rf9!1R`0S\Lf!26z,^!%ij&\MQ!%fx'^!%fx&\NQ!Ci2$j!$'w'7!/2?/S\OO2f=!s^-!s},!#\?$\!1S>&]!sn%!#S=$\!1S9%1ip!Ap0&Tp!<2z&dp!7sQ%7>O!$a<$!,sT~!,sT~!,sT~!,sT~!,sTVxQ!$11&!'<~$!|e$cO2O2S\P!1|6~!1|6~!1|6~!1|6>!#J0~QZ:!0OZG!#J0~!#J0~!#J0U!3YBC!#J0~!#J0~!#J0~!#J0_!#J34aQ!'-h$!#IY'!u2$Nc!$fZ%!#JX1g!s:,!sN+!1|M'QYW!sQ-iO!'2T'Q!2ZT3\Q!#JA=Nm!1z%/!#Iu29Q!1xT$S\R!#Ic7Np!1xR%S\Sf3QNn!1xP,Nr!1zG0!#I7D!#Gs[Nx!#EwA~Q8\!&qC%!#E}$2;O2S\TQM}!-jn7!#H-~!#H-7\GQ!1ts]\HQ!1tXc!&`]'!#Lj'\TO!776%!0Vq'!#H-~!#H-0!$lh%1!2@H$\UQ!0Wh0!#H>2V!#H>p!1u-[O0Q1wf:Q21f2Q2af6!#Dw-W!}P$!#H/'O3!HKX$wQO4!HIb'!2WT'f!=mQ$3CO2QO5Q!<+g+!1t''!HL,&hO!3d]1!#H>~!1s~;S\Xf0Q\MQ\!4Ls+1jO2S\Y!#Gd9!#H;,!#Gn^2_!#Gs,!#F5$!-<I~!-<I~!-<I~!-<I~!-<IX\!3D^$S\Z!3gC~!3gC~!3gC~!3gC@!&xy/YxQUjQ1WO1S\[O2QYu!#3S$YvQY!%5Q$8r!#kH~!#kH~!#kH~!#kH~!#kH~!#kH~!#kH~!#kHf!#<n<!#H;'8!#H0,8QNk!#G;5!#jSL7!#GD,!s2;!2As87!2@k$4!#G&-!#jP@!t:G3!#j0O!#GU9J!#GUL>y!2sW$\\!#GMK!#dfB!2uU+pO2S\!%/t&S\^!#H,~!#j_F!#H,=x!unon!#jB'!sz+!''5V\!'8Q,!#I//\O3S\_O3S\`!t6'NyO!2xS_!#GT8!#GH0i3|4__p!%&X$|!}iFwf7Q21f1Q2af2!#GP-!/@y$O!GLU$!#hY&9!%]$%!#hY'9!%[i'!;Tp&!''Z+!#Gn+7!#GL+!2xZ08!$sJ-O2!Hk7$!#GYt!#GM0!s+$|f!:%~/7!'9[17!'8t&\b!sJ6!#G~%!#Jj$MQ\NQ\Y!#hl@p+07]!$3T1!s|,!#H&>7>OA!y-$!#Gx~!#Gx~!#Gx~!#Gx~!#GxS!{_$\Z!#hp5!#o>'6!1yE02S\!?\5%N!s\8!$4_-Q\PO!2fh~!2fh~!2fh~!2fh?9tO4QVDQYwQYxQ\[O3eO;i3}2HipB013!%QH$0!+@P0!8U?%Q1WQYi!$wy/!0w?$7S\deQ\d!%%b&!sZ$cO!#6N$QQ1Hf;f0!%4V%1Tg03TIS\e!$}n$!$|o%YtO2S\fO2O1g03TiS\g!$y22O2Q\eQYs!#74$hO!8n\,!<c1&!tO&Yo!tH-!t]&dO!'nc'TQ\ef0O1Q!sk9g03V@f:!u=-!tW/!&{k$\iQYnf0!$ze+!6Iw'\!<S50!7Y35f!sm&!sV$!#8'0S\k!$zt2f!|-3l!$ty+Y{!$Zy1Y}!sx5m!$th/Y~!$ta3\n!$ta/!${&/!sF$o!$yyM!4`N%\p!#Yf'5m!2#n4!/^'0!tx'q!$yyG!&iY$\r!$yy2!0$c5!s>$!vW&!t91s!$z05!0$c6\t!sO&;3!v21u!$z$S!&_@$\v!$z$2<O!$d58=!u-7w!$y}5>!u-7x!xB1<!xB3y!$yn+!$`n'\!$ai&!s>+!zy%Rz!tS1{!$yn/!$^Z'\!$Q4&}!sm&\|!$yn1!$y=&\~!uN2]0Q9[Q!$zW&]1!$Sw+ZFQ!$Se'\~!$SZ$!sm&!$SW,]2Q9!t,,]3Q9bQC!01x%S]4Q9f!$z%']5!$Rz/E!EVE%Ee!$R]0]6Q9l!$zA']7!$R]/G!:j&4]8Q9p!$z<']9!sV,IUQIT!sN,:!$lV%!$z7&];eS]<Q];!$yd+!/a^']=!$yd2!+`w&!$yd0!$z=&!$\/,!s:-!tJ,>!$ys+!$zp']?Q8gQM<!sJ'!9r%+!$z?+]!9r%0Z!4c0%Z!4c01]!7E#+!$z,+]C!$y75!1vA+!v`-!7E6+!$yu+]E!$y75!$yu+!s5'!sk,F!$y7/!$z#']GeS]HQ]G!$y7%!1v9%]I!$y7/!4fp&2AQ;bO2Q;!6Z8-]J!$y,%!$ys%]K!$d2/;!;13%;c!$cz0]L!$xx%!$yd%]M!$cz/Zd!vj&d!vj2N!$xk%!$yW%]O!$xk2!$y+$!v`0P!$xk%!$yG%]Q!sZ,SQp+06!7E9+]R!$xa+!$yB%]SeS]TQ]S!$xa+!$^e']U!$xa2PO!$xa6P!zH1!s:2!tL,V!$x^+!$ym']W!$cN/Z!5{=%Z!5{=1]X!$xL+!$yB']Y!z`1!41g%Z!41g1]Z!$x:+!$`v'][!$x:5S!z`7\!$x:+!$a6']]!$x:5!$xx+!s5'!sk,!;8a/!$y&+]_eS]`Q]!;8a0Z!#=x%Z!;-g&S]a!$x7/>!5tS%>!$l4&S]b!4-88W!t8+!zh&]c!sz+d!$x<0!1m%%<!3r`$O2S]e!$x<@!1{#+12;S]f!$x92!7$5-!$xb%!v&$g!$x&si!tX1h!$x#2i!tX/8!tX,i!$wp~!$wp<;O!$=+-]jO2S]kO2S]l!u8'!7__,]!5t#+[!#=g'S]n!$wQ+!0=J']!%'I27;!}f7!$x&'!}f-!$x>+]!%'I-]!%'I+!sH-!%'I0[BO2S]sQ21Q[B!}l2!%':+!$x8+]!%':0[!%p'%[!%p'1]v!$w0+!$w~']w!$w05>!}l7x!$w,+!#@:']y!$w,5?!}l07!52h-]zQ[KQ11Q[NQ!$v^'!0:n%]{!$v^/!0:n27!0:n07!0:n3]|!$v[%!$wV%]}!#9O/[!25S%[S!#9O1~!$vK%!$w:%^0!#9O/[!#=;%[!#=;1^1!$v>%!$w&%^2!$v>2!0:a4^!59n%!$vr&^!59n2!$vT%!s0$!s\,5Q[]!vR$`Q!$uv-!#=''^!6hh3IO!$uv6I!zc1!s:2!t>,!6hw,!$w&'^!6hw0[!2Dn%[e!z]1^!6hw,!$vW'^!6hw0[h!vp&!69M1^!6hw,!$vE'^<!$uO5L!z]6^!6i-,!$v5'^>!$uL5!$uj'^?!s8,!sn,@Q[n!w4$!<>027!#;l'^!/{6%^!6i-,[uQ!$tn/!$uK%^C!w4%!s6+!6i<-^EQ9!sQ-F!$tn/[!50>%[!;[P$!vE,GQ9f!$uK'^H!#HU/[!53s%[!53s1^IQ9l!$u-'^J!#HU/!$tK%!vl0KQ9p!$td'^L!$sw/!$t6&^MQ\!45=+^NQ\6Q11Q\:Q1!4+pt!4'n,N0!#iYF2CS^O!t=&N1QN!tv&p!#f^'2CS^Pf!4%[,]!'->&^Q!s8,p!C2f%B!$NF~!$NF~!$NF~!$NF~!$NF[!#dA'WO!#>S-^R!#cj~!#cj~!#cj~!#cj>\jQ\kQ\lQ\mQ\nQ!#]VI\pQ!#\p=\rQ\sQ\tQ!#[@I\vQ\wQ\xQ\yQ\zQ\{Q\}Q]0Q]1Q]2Q]3Q]4Q]5Q]6Q]7Q]8Q]9Q]:Q!#U_$]=Q]>Q]?Q]@Q]AQ]BQ]CQ]DQ]EQ]FQ!#Q}$]IQ]JQ]KQ]LQ]MQ]NQ]OQ]PQ]QQ]RQ!#O,$]UQ]VQ]WQ]XQ]YQ]ZQ][Q]\Q]]Q]^Q!#K3'!#Jp$!#JU$!#J$$!#Ie,!#IB$!#Hw`!#HT$!#H1~Q@wQ!#GP$]nQ]oQ]qQ]rQ]tQ]uQ]vQ]wQ]xQ]yQ!#CM1]{Q]|Q]}Q]~Q^0Q^1Q^2Q^3Q^4Q!#@K1^6Q^7Q^8Q^9Q^:Q^;Q^<Q^=Q^>Q!#<g1^BQ^EQ^FQ^GQ^HQ^IQ^JQ^KQ^LQ!#9`H!#9]X!$#l,Y[!/y9F>oQ\?!#9Q-!,M}&7!+]y$2SO!/y&~!/y&~!/y&~!/y&~!/y&YNQ!#f1'U!#9$$S!#8~~!#8~~!#8~~!#8~~!#8~A!$`DE!#8~~!#8~~!#8~U!$`DC!#8~~!#8~~!#8~~!#8~A!/x^a!$78?NQQ!5:XNpB!%>m,!/y,$!;,f+Q!$5\$S^T!20?B!1%P'!#:-&^O!/y<~!/y<~!/y<~!/y<~!/y<dUO!xf'^RO2S^UO2S^V!$Rx~!$Rx~!$Rx~!$RxA?W!$,g/Q|!s3-Yog03W!=z{%6K!sO2fhf4O7!#M&~!#M&~!#M&~!#M&~!#M&~!#M&~!#M&~!#M&|!%:aB!0\M0!#M0B1Nf0f!$4s$!#M,1!:8g~!:8g~!:8g~!:8g~!:8g]!#9u+!#M/+!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+{!#M+?!#LbE!4>TYN^!4>:<!#LE/!#_H~!#_H~!#_H~!#_H~!#_H\^V!#LC6!#qe'O2O2!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9Vx!$lt>!4rqEN?f6Q>v!4rA1!4qW&N@!4rd-!$v`,!$w,&6Q!4q_$S^W!#`tB!$qwL4QN!'{5$!$ti%^X!$r{B!$u3D!$t'9MzQ!4pgF!4oMD!4n6g!,Ks'S^Y!#dAH!%bj%!4m}'~O3S^!'&g&S^[!$tCn!%<_L!$Cd&f4O2S^\!$6Q%<Lf2O2S^]f8O2QNUQNWQ\!:;/&!#ek%WO2S^^O2S^_!#ei'!s+A!$s2G!4lj<]!%\n&^`Q!%\n']!%\n&^aQ^Q!s;-!sZ,!#Aq'!$BB%!#gB$7\!$4f0R!$rX0_p!>`W%7=!4lj~!4lj~!4lj~!4lj~!4lj]xQ!#gU$b!#B5~!#B5~!#B5~!#B5;O9O9!$p#%YpO2S^cQTPQYo!#{'~!#{'~!#{'~!#{'~!#{'~!#{'~!#{'~!#{']!%0@<!%;$9\@!%;$,!,dY1!%\$&YWO3S^d!'D4+!%;R+!%;T,!#BAD!#A_f!12#-!#B%ONIQ!53j]NLQNJ!sdE!#AN,!so:^!&>tA^Z!0Zw1!#AYvS^e!#AS>!#AI$^]Q1Nf2!Gd{,NT!%wL$wQNVf;!%W4$1wQ^_Q21Q^^!0\B%!#AOvS^ff0Q^`Q^a!#@}x!vg%!#@}~!#@}~!#@}~!#@}~!#@}SwQ^b!z'$U!z'&!#A&~!#A&~!#A&~!#A&<2O6!#A&&mO2S^gQTP!$%;,!#A1~!#A1~!#A1~!#A1~!#A1~!#A1~!#A1~!#A1b!#A4?!#@h'dQ!,~5'!%U-5!#@Xf!5Mj~!%RT'!#[c~!#[cL!%PR5]!%r[S!#ApD!&YfH!#Ap9!#\MrS^h!#\PA!5Jp-5!2lP%!#\C$!$C/$5Q\J!%qY&NX!$lE'!+2U+!#B+O!#\[[S^i!#B8'!#\:9!#w7,!#B;0!$De/!#B;:2^!#B@$!#?v$!#B@~!#B@~!#B@~!#B@~!#B@VSQ2!$2,,!#BG~!#BG~!#BG~!#BGHQQ1Hf:Q^g!%L>-Q^cO1Q\gQ\iQ\eQY!AFS'!4f+,!2W\&XjS^j!'M88!?Fn+S^!wp$!-~$%T!@AZ%QQ}O2S^!'L#3bO2S^mQYqp!'PIC!-p=%!'Mf-!929$^nQYdQ\ff;!3=2'!/oE@!0=4?!tTA5!?Jx%!'PR,!?Jx$6!?Jx-!-a2+!4S$%!,Pw,@p!'JQ&!'QR%c!'QY/f!t',!'QR6!v{/p!'Q=0QTcQ^lQ!v+'Q\ff:f9f8p!%Mt$!w>$!w1J!'P72!'P2$K!'P2%JQ2if;!,^Q/Z@!tk~!tkBp!x^+f;Q\hf0f7OUQQsQ!zj;!JCA/!y2&Q!0y:&QQ~O!/F^&TXQ^mp!y-D!-mB$!zW0!8Ao$!'U<:!78-3f<f0OG!0#{B!s/~!s/'!0ar8YhQ!0$i-f>f=f<QTtQTu!ul/!%S8$S^of;!xK%!0j%$!vk'!0$QD!014&!0$E'YQYhO1S^pp+!0$MMKQ1;Q^oO2S^qQ1JQ^q!%[x/!%a~17!wS3O2S^r!'k:'fLf!/?R-!s5-^!#6P%0!t/$!#6P-rO1S^sg03[VS^tQ1!,j<$=Q2@!#RL&dO2S^uQ1OQ25O1S^vO2S^wO2S^xQ^sO3!#7#0!tf'!~m&2i3~2t!'s1$~O2i402t5pB0140O2i412t4!s4$1O2i422t3!s4$2O2i432a7!s4$3O2i442a!sl$44O2i452a!sl%5O2i462a!sl%6O2i472a!sl%7!tT%!0|G-i482t!s4$48O2i492t1!s4$9O2i4:2t0!s4$:!'b;/!/mE@!0MdN!}N25!Dd|%!0`6,!DR+$6!,a@-!/@9+!0MC%!#7G2j!#7G,f!'al%!s,%i!t',!-Wr,!10&n!}qgB!}q-!0%3,!}q'xQTy!}q0!>`f$^y!}q9qQ!0$fB!}q1^Q!}i%]!}iQyO2S^z!}i$z!}i?9!}i7{!}i,N!}i1N!}i7z!}i1{O1S^|Q!}d%^xQ^|!};C!}5'!}/'!}%'!|{'!|u'!|o'!|i'!|c'!|];!|W'!|Q'!yh~!yhPC!yh-!0#z,f?!yh%}QT~!yh0!?C4$^}!yh9!0#bD!yh1_!yh&^!yhQ}O2S^~!yh$~!yh?:!yh6_0!yh,O!yh1O!yh7~!yh0_0O1S_1!yh,_1!yh~!yhN!#7,/!/g\@!'{g@!#7A@!Dbh%!0\z,!DP~$6!Dbh-!/FK,0p+05o!#7,2n!#7,,j!#6~%!s,%!1Ma,!#7,,6!#7,~!#7,>!0^j8YhQ!/~v-fA!|:$U2QU3!|:0:!|:$_2!|:9xQ!/~QB!|:1a!|:&`!|:P_!{Z$3Q1JQ_3!|:?<!|:74!|:,!16j0fQ!|:6_3!|:14O1S_5!|:-5!|:~!|:H!yW~!yWG!#OX,!/}e-fBf>f<QU7QU8!yW0!%s&$_6!yW9!/}MD!yW1b!yW&a!yWQ6O2S_7!yW$7!yW?=!yW78!yW,R!yW1R!yW77!yW18O1S_9!yW-9!yW~!yWF!#6c/!/^i@!#L}<p!#6wC!Da@%!0Yf+61!#6c$!Da@-!-sz,!#S7$!#6c1!0^6$!#6c%!0j|$!0Zm%!1]Z-!#6c,:!#6c~!#6c5!0[V8YhQ!/|a-!/j_$QU;QU<!|%0=!|%%:!|%8U2Q!/|<B!|%1d!|%&c!|%Q:O2S_;!|%$;!|%??!|%7<!|%,!12w0fT!|%7;!|%1<O1S_=!|%-=!|%~!|%@!yF~!yF>I!yF-!-7?$!yK$!/i_$QU@QUA!yF0!'|w$_>!yF9!/{8D!yF1e!yF&d!yFQ>O2S_?!yF$?!yF?@!yF7@!yF,U!yF1U!yF7?!yF1@O1S_A!yF-A!yF~!yF>!#6A/!#4q+!/d76!09;Fp!#6U9!D`M%!#b&,!DPa$6!D`M-!-A',!#bf$!#6A26!#6A+6!#b6%1!s,%!#dt-!#6A+>!#6A~!#6A+!0X<8YhQ!/zL-!/h_$QUDQUE!{p0!,^f$_B!{p9;Q!/z1B!{p1g!{p&f!{pQBO2S_C!{p$C!{p?B!{p7D!{p,!1-f0fW!{p7C!{p1DO1S_E!{p-E!{p~!{p8!y5~!y55L!y5-!|3$!-@r$!0$&$QUIQU!#q3/6!,dA$_Ff<!y57!/y,D!y51h!y5&g!y5QFO2S_G!y5$G!y5?C!y57H!y5,X!y51X!y57G!y51HO1S_I!y5-I!y5~!y56!#5w/!-NT<p+!0>&Rp!#63/!D`7%!#q7,!DQJ$6!D`7-!-P=,!#ee$!#5w2:!#5w,6!#5p%!s,%!#r<,!#5w,B!#5w~1!0Tq8YhQ!/x4-!0:Q$QUNQUO!{_0C!{_%Jf>!{_7DQ!/wgB!{_1j!{_&i!{_QJO2S_K!{_$K!{_0N[!{C%L!{C,!1&90fZ!{C7K!{C1LO1S_M!{C-M!{C~!{C0!x`~!x`+O!+Nk>h!#xm/!/Xv$!/}M$!sS%p!/pg$S_!/~#0E!+No56!DCi$_Of?f;!yA5IQUDp+!0%d>!yA1k!yA&j!yAQOO2S_P!yA$P!#5z>F!#5z6Q!y],[!y]1[!y]7P!y]1QO1S_R!y]-R!y]~!y]-!#5r/!/lx@!#:?<p!#6-C!D`s%!#t1,!DS,$6!D`s-!/_L,!#dR$!#5r2>!#5r,:!#5k%!s,%!#u6,!#5r,F!#5rv!0Qk8!|/8!Fnv/!/L|%!08J$!|/,GO2S_S!|/0G!|/7!:uH$_T!09+%!|/2!1Nh,C!t<%!-b\=!|90m!|9&l!|9QTO2S_U!|9$U!|9?H!|97V!|9,!1#F0f]!|97U!|91VO1S_W!|9-W!|9~!|9$!yV~R!yV?!DDR/!/SY%!0P0$!x],HO2S_!+fi/6H!yV7!:,8$_Y!0Pj%!yV1_NQU!-^a$!yQ<!yL1n!yL&m!yLQYO2S_Z!yL$Z!yL?I!yL7[!yL,^!yL1^!yL7Z!yL1[O1S_\!yL-\!yL~146!#6W/!#5/+!/tv6!#Ed;!#6kE!Dc;%!#s[,!DVT$6!Dc;-!/Z+,!$8s%!#6W1B!#6W,!<Q9$!0O'&!#t`,!#6W,J!#6Wm!{v1T!{v?!Jgb/!/\[%!0O<$!{v,JO2S_]!{v0J!{v7I!{v%^!0Ov'!{v0!1@[,!<NG$!03g=!|$070!|$&o!|$Q^O2S__!|$$_!|$?K!|$7`!|$,!0|J0f`!|$7_!|$1`O1S_a!|$-a!|${!yEuU!yE?!FsF/!-wk&QfMf!He\+6KO2S_b!yE0K!yE7J!yE%c!0Nu'!yE0XQ_!}I$!#Aw<!y;11!y;%70!y;QcO2S_d!y;$d!y;?L!y;7e!y;,a!y;1a!y;7d!y;1eO1S_f!y;-f!y;y!#65/!/|x@!0>1O!#6I1!Df@%!#s,,!DZh$6!Df@-!-~;,!$F:%!#651F!#65,!<`y$!0M+&!1K`-!#65+N!#65d!{e1W!{e>7!AQC/!/$\%!0M0$!{e,MO2S_!43y/6M!{e7!DV=$_h!0zL,!{e-!/w2,!07C%!08l<!{o13!{o&2!{oQhO2S_i!{o$i!{o?N!{o7j!{o,!0yN0fc!{o7i!{o1jO1S_k!{o-k!{os!y4lX!y4?1!y4/!/-o%fTfPfL!x;,NO2S_l!y40N!y47!?3E$_m!0e4,!y4-bQ_!}M$!0>u<!y&14!y&&3!y&QmO2S_n!y&$n!y&?O!y&7o!y&,d!y&1d!y&7n!y&1oO1S_p!y&-p!y&q!#5k/!/vl@!0BzO!#6#1!Dj2%!#rW,!D_I$6!Dj2-!/2f,!$T=%!#5k1J!#5k,!#Ar%!0M4%!1@&-!#5k+R!#5k[!{T1Z!{T?3!{T0!u9%!0#N&!{T'PO2S_!1]L0P!{T7!D]X$_r!0wP/!{T+!4C'+!0>E&!0?p<!{^16!{^&5!{^QrO2S_s!{^$s!{^?Q!{^7t!{^,!0vR0ff!{^7s!{^1tO1S_u!{^-u!{^k!x{c[!x{?!A[//!/7X%fWfSf!Bzh+6QO2S_v!x{0Q!x{7!Daj$_w!17//!x{+lQ_!xl$!0Eh<!xq17!xq&6!xqQwO2S_x!xq$x!xq?R!xq7y!xq,g!xq1g!xq7x!xq1yO1S_z!xq-z!xqi!069/!#3y'!/B77ip+!0QY[!DnI%!#r%,!Ddb$7!DnI-!/=z+!#c]%!#5I2N!#5I,J!#5B%!s,%!#s-,!#5I,V!#5IR!{C1]!{C?!FzE/!/@#%!/Hg&!{C'SO2S_{!{C0S!{C7!;W?$_|!0t^7_!1YG,!Jx\$!#H~=!{M19!{M&8!{MQ|O2S_}!{M$}!{M?T!{M7~!{M,i!{M1i!{M7}!{M1~O1S`0!{M,`0!{Mc!xjZ^!xj?!6Ty/!zt&!0;V$!wq,TO2S`1!xj0T!xj7S!xj$`2!13X0!xj'vQ_qp+!0L_>!x`1:!x`&9!x`P`2O2S`3Q1JQ`!$M@?U!x`6`4!x`,j!x`1j!x`6`!$M@0`4O1S`!$M@,`!$M@a!#5#/!/JS:!#B6$!0P^O!#5;1!Ds@%!#q6,!Dj[$7!Ds@-!/L7+!#b,%!#5#2R!#5#,!KA=$!0X%&!1-s-!#5#+Z!#5#I!{21`!{2?9!{208!u9$f\fXfTQU^!z}0V!z}7!&Y^$`6!11k0!z}'{!{v,R!uN%!w:=!{/1<!{/&;!{/Q6O2S`7!{/$!$Np0^U!zk%!$NT,l!zk1l!zk7!$NT0`8O1S`!$NT,`!$NT[!x0Qa!x0?!G$8/!/S=%!/XJ$QU!#ew0W!x07!7-j$`:!1/U0!x0&`1Q_{p!#L|?!1w?&!w~%=!w~&<!w~Q:O2S`!uM$`!$Jm0!'Wk$S`!$JQ,m!w~1m!w~7!$JQ0`<O1S`!$JQ,`!$JQY!#3c/!/WL@!#A};!#3wE!6hh%!#nB,!6hh$7!6hh-!/_%+!#_[%!#3c2V!#3c,!}4&!0]Y%!#oG,!#3c,^!#3c@!zP1c!zP?!Ahy/!/Zq%f_f[f!1kh,YO2S`>!z]0Y!z]7!DuA$`?!1,B0!#|~&!ESo+!0Z/%!w9>!1tW&!zg%?!zg&>!zgQ?O2S`@!zg$@!#;p>Z!#;p6A!{',o!{'1o!{'7@!{'1AO1S`B!{'-B!{'S!xHHd!$93,Z!x<$!x3$f`f\fX!0Q-$!wg0Y!wg%C!#]k$!#8R&!wg'!0QAD!1q;&!w]%@!w]&?!w]QCO2S`D!w]$D!w]?[!w]7E!w],p!w]1p!w]7D!w]1EO1S`F!w]-F!w]Q!#3Z/!/j5@!/i~Pp!#3n/!D}C%!#kg,!D}C$7!D}C-!/ei+!#]J%!#3Z2Z!#3Z,V!#3S%!s,%!#ll,!#3Z,b!#3Z7!z/1f!#3Q2VK!~%%!v'%!0\[$!~F,\O2S`!4oB/6\!#3?6!<@2$`H!#\m$!#H'&!#:v&>QUb!vgA!1nS&!zV%B!zV&A!zVQHO2S`I!zV$I!zV?]!zV7J!zV,r!zV1r!zV7I!zV1JO1S`K!zV-K!zVK!ws?g!#8F5V]!#8<,!/r<$fcf_f!Bym+6]O2S`L!w{0]!w{7!;Mt$`M!#[m$!#8>&!#3S&[Q`!y&$!{i=!1kf&!w{%C!w{&B!w{QMO2S`N!w{$N!w{?^!w{7O!w{,s!w{1s!w{7N!w{1OO1S`P!w{-P!w{I!#3K/!/vn@!/t1N!#3_2!5,M%!#iG,]!#3K$!4t4-!/rJ+!1UE&!#3K1^!#3K,!4t4$!0j#&!#jL,!#3K,f!#3K-!zM1i!zM7:!zM-!u}%!/x]$!zM,_O2S`!E_L&W5!zC2!,MH$`R!0e,&!#G<$!#3@&GQUa!vWA!1h|&!zC%E!zC&D!zCQRO2S`S!zC$S!zC?`!zC7T!zC,u!zC1u!zC7S!zC1TO1S`U!zC-U!zCC!w`6j!#DO>C!#DO/!zn%!0mm$!wj,`O2S`!3M#&W9!wj2!;X\$`W!0nE&!$R:%!wj&LQ`Gp!{H@!1f7&!wj%F!wj&E!wjQWO2S`X!wj$X!wj?a!wj7Y!wj,v!wj1v!wj7X!wj1YO1S`Z!wj-Z!wjA!#3#/!/|{~W!sG$!5[O-!/y[>!~n$!/y[O!0|E'!z'/l!z'?!Lq'/!uh&fhfdf!1[P,bO2S`!0{/&X~!z'2!8}n$`\!#Xf$!#Fe&!z''QQW1!vBA!1cP&!z'%H!z'&G!z'Q\O2S`]!z'$]!z'?c!z'7^!z',x!z'1x!z'7]!z'1^O1S`_!z'-_!z';!wY,m!wY?!-/>/!zH&!01'$!wY,c!wK,J!yM%!#>n5!=ZA$``!0uZ+!$Nt$!w`%VQ`Qp!{%@!#k2&!w`%I!w`&HQ!1`+I!w`%`O2S`a!w`$a!w`?d!w`7b!w`,y!1_0/!s5,UL!w`&1!t/$!w`/bO1S`c!w`-c!w`9!~]0!}F+!0<-+!~q-!06g]6!--F%!#d[,!--F$7!--F-7Np+07Mp!#XF'!~n3f!~n-!%[K$6!-,~$!#e`-!~n-n!~n%!z5$o!z5?!B#j/!09c&kfgf!BzV+6e!z52e!z57dO1O2!#Wx$!#E~&!z2'!#Fs,!u'%!vV>!#zg&!z<%K!z<&JQ!1]CI!z$/!te$!Deu&`d!zK$!$?b?g!zK7!$?b,|!1\V/!s5,UR!zK&4!t/$!zK/eO1S`!$?b,`!$?b9!uEK!--d&`g!uE$g!uE?h!uE7h!uE,}!1Z5/!s5,UT!uE&5!t/$!uE/hO1S`i!uE-i!uE7!|h0!{@+7L!x@$p!||0!0>$@!||@6!%Ts%!#a`,!%Ts$7!075/Rp+07Qp!#UT'!|h3!%Ts,6!%Ts$6!%Ts$!#be-!|h-r!|h$!wrG!D_`&`j!wr$j!wr?!8wR3!s$$!wo%p+01@!1Wo21A!1Wo&UU!wu&8!tR6!'t`%!x40!tU>k!tU61S`!$>r,`!$>r7!th0B!1Vw&UV!th&9!th6j!thQl!th9l!th-l!th5!zH0!xx+7P!y<$p!z\0!#8K;!z\F!%L6%!#\N,!%L6$7!%L6-7Vp+07Up!#PQ'!zH3!%L6,6!%L6$6!%L6$!#]S-!zH-v!zH%!w='D!1V#&UW!w=&<!w=6m!w=Qo!w=9m!w=-m!w=61wQUX!tT&=!tT6n!tTP!6tE$!tT5n!tT-n!tT3!xi0!wA,T!w]$p!x}0!#4L;!x}F!%B<%!#Ul+7!%B<$7!%B<-7!sI$!tX$!#J;$!xi27!%B<,6!3-:%!%B<$!#Vq-!xi-z!xi$UY!w%&@!w%5!0++&!w%K3!w%9o!w%-o!w%4!1GC-!#?D7!3%U/!wG&fyfuf!$17+73!#?D073!#?D5!0,'$S`p!0Q?0!#?G%!sq+0!s\'!vN%!tC$!x<=!#GA&!#?Q$Y!#?Q%XQ2if!MOR,!1G22!x9,Xp+07Wp!yu0!#3e;!yuF!%9\%!#PN,!%9\$7!%9\-7^p+!+x>$!#Ag%!ya3!%9\,7!w>&1!s,%!#QS,!ya-0O3i4;3ms!%l&$;!9U|&!yA$`pO2Q11!#;54f!>_1%!yh>5!#?e6q!#:t/KfBO!-Px%!+O4&!{q$!&C#&!s3$8iQ^uQ^vO2S`!+Da&^!+qf%1x!s?$!s1'wO2S`s!&2~-S`t!+Lu'!5,]'!&iU&!s;'!+Lr-S!9L91!+L`1!v}%!uL,!-HP47!%s2/S`uO!+Gf0!sN+8!sN1v!|4$!tH0!-HJ57!%iM/S`w!+H'2Q!-C#4`!v5$x!t+-!sN$!+MLJ!5'#%!sy%!s6$!+MI-S!?<^1!+M<F!/o_$!+M917!>~J97!>~J/!v96!sL%F!+K-4!v%6!sR+O2S`y!v02!&HxF!+MJ,!7x+%!+MG0!/cX$Q!+MG3!/aq&!u<=!sL$N!u<I!sR'O2S`z!xF3!+MP%!++\'!{T'k!u&-!{T'^?!ta29T!4~2&!sH&TH!5Pn97!+AQ'`{!+%0$`|!ss3[Q!4~\%!++@+`{Q1!++@&`|O2Q2@Q!sg&!,S,,9`!s;'!,yt2!+,<&`!,yb%`!,yb0Q9f!sI'!++1/^!=]_%^!=]_0Q9l!+,@&!+'S+[!<l$-Q9p!+,,&!sH-}Q[|!sH,tQ9u!++u'`~eQ`~!+3W+!+C2'!+3T1TO!+3T6!+BP&O!+3T,!+Bd'a0!vA1!sE1!-&F8!,|A'a!zV&a1!+3c/!+3`+!sP'!-&@8!,|:'a2!vh%a2!vh4!sP1!+3i5W!sk+3!w%2!sF1!+3f5!,|6'a4!s8,!wI2!sP35eQa5!+;U%!Ajn$!+;R/!/lW$!+;R,[!+;R0[!+;R1!+;O%!AkG%!-3%4!@aS%a!-?5%a6!+;Y/!+;V%!sK%!-2x5!?+A%a!;yg%a7!v}3!sK,!+;Z2!?++%a8!vs1!sA,!+;W2!?'q%a9!s3$!vd1!sF/:eQa:!+CG+_!{15!s>$`O!+CD6`!{11!s:2!{-0!sB0!-;f8a!xD+!->0%a;!{-5!sP0!-;`8!<}r'a!B2}%a<!{-5!sP0!+CP5!+d~'a=!{-3!sF0!+CM5!-aH'a>!s8,!{-3!sP2?eQa?Q9[!#A>'a@Q1!6e<&^v!tQ$SaAO!4I<&^!+;|&^vQ5`!s\,BO2Q^!=7F-aCQ9!sF-D!#:V%!s4%!z`$`sQ21Q^w!s:$O2Sa!:S7&aGQ9f!sa,H!sM$!-KC$!w<&^v!t;$Q1NQ^!7@@1aIQ9l!sc,JQaA!u1&aB!vo-SaKQ9p!sN,L!sN,^wQ^u!sN,!=6{%!sQ,NeSaOQaNf4!AmQ/!u<%QaEeSaPO1SaQQaFf;!/8V$aR!z66!9OK'a!+Fh%a!7U=&fB!AQd$aT!~g3!-c0%a!;FB%a!=J[$O2fI!t7&V!#7O5!7IM'a!=-@%aW!t7'P!ASb$aX!s]1!#<w%81!z+'5aO2SaY!se&!?-x&f5Q8rQ8kfW!??f/aZ!+S4784!#@7'12;fX!u$&!7fL&!sJ-Q!#@s38!#Ek$a\!xW'f8!tI&\!tI1]Q:{f]!t%&^Q9Cf;!sO&a!sO1_Q:xfb!sO&`Q9If>!sO&f!sO1aQ:~fg!sO&bQ9=fA!sO&k!sO1c!+TH78@!ul0l!so&!<X7%!sJ/Q!#Ew38!%X2$a!:js'fD!tI&p!tI1fQ;9fq!t%&gQ93fG!sO&u!sO1hQ@ufv!sO&iQ?efJ!sO&{!sO1jQ=nf|!sO&kQ<]fM!sO%!#aW$!sR0lQ=op+01!Aw/%amQ<WfP!sU,F!sU1n!7Se%G!sU&oQ8yfS!sU,K!sU1p!+VC:8!<]D0aq!w,,p+01L!t,&!#F_&aqO!#ME88!9~40asO2Sat!w9'Qa@QaCQaDQaGQaHQaIQaJQaKQaLQaMQaB!#3:%!+KB%fp+08!#>f&!#:l18YO!#:l58!?Cj&!#:l,!s:-!#:l3!sB+!#:l78!?Cs'a!#P,%au!sp&!#:l1!sP+!#:l78!5|Q'a!#Rd%av!#:l8!sP+!#:l48\!sk+w!#:l6!sF+!#:l48]!sa+x!s8,!sh+!t0+!sM,y!se0^!s>+!5SC%p+08`!#C038a!#C018a!#C0/!s5+!#C00!s=&!#C048!?D'%a!+cF%a{!#C05!sK&!#C048!?DV%a|!w9&|!#C05!sK&!#C018!B%X%a}!#C03!sA&!#C018!5~B%a~!s3$!vx-!sC-b0!sV,!?_J%b1Q!+W{,8f!{Q5!s>$gO!#KJ58g!{Q1!s:2!{Q0!sB0!#KG78!0vs'b!sw$1Qb2!{Q5!sP0!#KG78!9gJ'b3!w>%b3!#KG8!sP+!#KG48!9gS'b4!#KG6!sF+!#KG48!9gR'b5!s8,!{Q0!sM26!se0!#?-'b7Q!+XP08!7_i&!#S01!sF'9!7_;'b8!#SB+5`Qb!?jx$!wm%!s3+!wf/!s;&!-N@:9!#>x&Sb!-KF%b!:^X%b:!#S\3!sI&!-N::92!sr+;!sr&!#H/%b!#H/4!sI&!-N479!5fk'b!-L`%b>!wr2!s?&!-N-79!5f\'b!<FF%b@Qb?!wo/!s?+A!sb35!sb+!+~'%bCQ!&vz<fUQaPO1SbD!v|+f!9w?$fP!#GV&bEQ^hQ^if!'Ke+9<!Aj\&!'Kb&!s8$3!:~o%22!s8+2!8US&!sY%!sc+!sI,1fp+09:O1p+09!#jJ%!s5&!D{2$2p!Dhs%!&Ag$Bp!DFI%8\!&nZ/!&m-$!&m^$Li4<3H45pB214<i4=3H50!s3$=i4>2r3!s2$>i4?2q!s2%?i4@3H5!s3%@i4A3H52!s3$Ai4B3H51!s3$B!sk'C3H49!s3$!-&h$!&oh%i4D3H48!s?$Di4E3H47!s3$Ei4F3H46!s3$F!tf'G3H44!s3$!&p2$!&p+%i4H3H4!tZ%!t#%!&pc:!&p3-!&po$!&pc:!&p3-!08:'!&pc6!&p3~!&p3~!&p3D!s+$!{O,!z%%7k!#G9'!s5'!&pH/!&si$!&s]?!&pl~!&pl~!&pl~!&pl6i4I!?H:%!|/%IO2O6!$,]6!wO$2O!/;#+!s3%!#q^<!5w|3!s$$!#q[+JfA!/B_$!$-c6!0{>&!sC$QQ1HfCf0!#yjJ!#pZ1SbF!s,%GO1SbH!#yp+bH!#yp2!#s:%1!tS,!#s:+3O1Q`rQ!#rW-!#8b&!zz'!s;'O!,@K5!5w9'!#:O&!#9/%!#lh$`u!#la-`v!#Kt'!#pn/0!#qt:!&UY/SbI!#l[EbIO2SbJ!t+-!#qtP!5u\&N!#qt%>O!#qt-z!u+2!#qtF!#q_$!#qt1!=bL-!#ph/0!#qe7G!#qeM!%f=$bK!uy2!#qeRLO!#qe5M!u,/z!u,?!sU$O!#qVM!%Ab$bL!x$3!#qV&L!zS2k!ts-!zS'[!=y51Q9T!#pa'!sH%TKO!#qV0!#p/&bM!sa3[!#pb+!#E:&^A!#E$+bMO2Q`}!#Dp0!#pZ'!#Dp,^!,1L%^D!#DS3!#pZ'!+v<-!;s;%[y!#D63!#pg35`!#pV&!#Cy1!s<'!sP+\2Q\!#df2!+vX&bNeQbN!#q9+!#p0'!#q91UO!#q96!#on&O2Qa1!#q#6!#p7'!#L^-a!#LL%a!#LL9!#o}+!#pm7!#p$'bO!#G\%O!#LL8!#p25!u0+!#Wx'!#pj6X!s^4!tK+!?tn'bP!s8,!vz2!sP3QeQbQ!#pj%[!#T`37\!#T`1!#o^%O2Qa6!#p`3\!#TV4a!;vj%a7!#TI5!#om'!#pS3!#op%b!MCI%bR!#TI5!#oz3!to%!#oZ$!#TF3!s>'!#pP1!8P`%bS!s3$!vJ1!sF/TeQbT!#pP+`!zH5!s>$aO!#pP6a!zH-;!#pA6a!zH8!6|4$Qa<!zH5!s\$b!zH;!sD$!#oB'b!=x?%bU!#\A8!#oL5!u0+d!zH:!sC1!#p+4!1SY'bV!s8,!zH3!sP2WeQbW!#a7BOQaNQaQQaFQ!#lU7!86h'b!BL`%bX!wA+!#lN3!;5j%b!#k0%b!Bf9$O2SbZQ!#lJ7!85{'b!Alm%b[!t++!#lC9!#SU&!#5$%!='6%b!?s'$!#lC&!#l2-!#k<%12;Q!#kt15O!#kt8!BYb$b!/V:'!#kt$a]Q:{Q!#k\,a_Q:xQ!#kD,aaQ:~Q!#k+,!#js-!#i}%!tU$!#j]0!C$E98!0~H$b^!tU+D!sz$fQ;9Q!#jE,ahQ@uQ!#j,,ajQ=nQ!#im,alQ=oQ!#iO,anQ;<Q!#i1,!#hu-!#gc%!tw$!#hL'!AOo:8!%G~/Sb_O2Sb`!{y+!#hLUY!~h98Z!~h7!#g+'O2Qau!#h=6Z!~h8!#Eu%av!~h9!#g;+!#h'7!#g>'b!#?U%ba!#h'9!#gH4ay!#gq7]!sO5!DQW%8^!#g_6!#gG'bb!#3--8!@Hd'b!/3d%p!#fm,!#g_,b!#9}1!#fS%O2Qa{!#gU3b!#9}5|!v`&|!#9}5!#fb'!#gH3!#fe%b!,R]%bd!#gH6!#fo2b0!#g;4e!sJ3!uL$f!vG-p!#fs,e!#:>'8g!s9&fQ!#g--g!z35!s>$hO!#g-6h!z3,b!#fw7h!z37b3!#4Y%3!z35!s\$i!z3;!sD$!#ex+!/P#%bg!#fe9!#f&4b6!#fS7k!sO5!:uP%8l!#fA6!#f%+!:E~/8!#8r+!:E~&!#e6'!#Gv&b9!#ex0!#db$O2Qb:!#ep19!#G~4b!#=O%b<!#G~3!#d_'!#eS0!#dP'!:Me%bj!#eA4!#dZ2bA!#d|2?!sH3CQbB!v5/!#d<'!<?R'!#d_&!6KE'bl!sI&mQ!+Le=bDQ!#d?6=!#d?3=!#d?3=!#d?0=!#d?'=!#d?'=O!#d?&;!#d?$!3-Z%!s5&!#d:+44p!&2P&Cp+!E'g$8]!#d?<pB214<!s+$=!s+$>!s+$?!s+$!sV$4Ap!#ch,p!#ca3!s8$D!s+$Ep!#cL,p!#cE3p!#c>~!#c>~!#c>~!#c>s!6ta+!s5'!#c>~!#c>~!#c>~!#c>fp!#c3+!#aV$!D1f%!2k--!$m2$qO1Sb!$_y,b!$_y4!#bc$b!s+$!#d%:!4II-7!4XL$!#cT-Mf!75}&<f1QbFQTPQbF!#ag2!#rg&!yK'!s;'!#Z:-S!>A8'!#6$%!#aX%v!#aX/w!#E$'!#`R/0!#\M1]j!#\F9]l!sZ+!#a-P!6Vh$!tU%!s6$O!,zG27!C3Q0!td&!#a8FE!#a86!=Mv-!#`;/0!#a87H!#a8MH!#HD$o!s{-!#a8VM!#a86!B7N-bL!u,?!sU$P!#a8M!%uw$bp!u,2!#a8'M!y|2k!ts-!#a8't!ta29T!#`U'!yy&{O!#a8,^C!sV2!'s%@!#^w%!,V:%bqeQbq!#^w+U!#D^8!#]b$!#^w3V!#D^+a!#D^6!#^A+!#D^/!6n#%bO!#D^8!#^/+!#D^-a!:`+%a4!#^e9!#^,4!tv+!#N9'!#^e6Y!s^4!#Tt'!$6s'br!s8,O!#WC1!sP2seQbs!#^e%\!#Kf37!B1p27!B1p'a7!#^e3]!#Kf4b!<dS%bR!#Kf5!#^#'!#Kf,a!/'x%a9!#^X6!#^&2!tb%!B173!#^X%`!sT2!#3[$!@SU%bt!s3$!v=1!sF/ueQbu!#^X+a!z%5!s>$!?H~77!?H~,a<!#^X6b!z%8!$Gw%bU!z%5!s\$c!z%8!8vP%a>!#^F9d!z%8!sA$e!z%:!sC1!#^F4!20G'bv!s8,!z%3!sP2weQbw!#^Fb!$Jd'b!:r7%b!C=f&!#^F48!:sU%b!,dB%b!;mZ&!#^C78!$45+!>`E%bz!t%+!#^C9!$k7'!#4L$!$<]%b{!#^C;!#]c%!#^C56!#^C9!'VR$b!$bY'!#^Cg!#]c%!#^C5B!#^C9!&rM$b}!tU+!#^C~!#^C+!#]Z%!#^C/b!8ta:8!%ya/Sb~O2Sc0!{v+!#^CUZ!~S98[!~S7!#]D'O2Qav!#^C6[!~S8a!yL&a!~S9!#]S+!~S0!7'Q%ax!#^19!#]`4bb!#^17^!sO5c!sA&_!#^16!#]q'c1!~q/8!@~y'c2Q!#^1'b!#9I38c!#^12!-1%&Qa|!#^13c!#9I5!0'[%bd!#9I5!#]K'!#9I-!B2?%a~!#]|6!#]X3e!#]|4f!sJ3!t9$g!v:-p!#]i+c3!#9b'8!@|u%c4Q!#]|-h!yl5!s>$iO!#]|6i!yl,b3!#]|6i!yl8!;D:%bg!yl5!s\$j!yl7b!GZ&%b5!#]j9!#]A5h!#]j7l!sO5!#E+%8m!#]j6!#]R'c!B55'!s>$!#8>'c!B55%!#]0+!#]j';!#]j0;!#]j'!#<h1!#];'!#]j-!-'\%bj!#]j4=!#]j4b!-|C%b@!#]_4!#]=3k!#]_2B!sH3mQbl!v&/!#]<&c7Q!#]_1!7%6'c!A35%c9Q!#]_DeQ^f!#]_->!#]_3>O!B#`-!sG%!sQ+!wI$!$Bf,!AOm$9=!#]f%>!#]M$!#]H'45p!&gw&Dp+08^!+MW/!#]H~!#]H~!#]H~!#]H~!#]H~!#]H0!$;;0!%;X1Sc!$N1%c:!#]Y~!#]Y~!#]Y~!#]Yq!#\c:!5/,-!s3$bF!#\d/LfC!$A:8!xJ1!'}}1Sc!EyC%!$AR&!FM-%!3JR-T!-ZM&!#^v'!s6%!$A$;c;QTPQc;!#^12!78x+!z4%!s;'!#^1/!=}v'!#6R%!#^1%w!#YM-bI!#Dn']!sV4!#YF,[;!#Y?9[=!sZ+!#^1P!75`$!tU%!s6$O2Sc<!#^42B!#@f/!tg&!#^4FF!#^46!=84-!#]7/0!#^47I!#^4M!<E&/!#^1YN!#^16!AQE-bp!u&?!sU$Q!#^1MQ!u&6!#^-'N!yy2k!tp-!$Gm-!s>$!<ar8Q9T!$?:'!sW%^AO!#^=,[!$Gm2!/$V@!#^=%!$]T%c=eQc=!#^=+!%,`+!#^=0WO!#Dw,a3O2QbO!#^-6!#]P'!$&s/!>&0%a4!#Dh8!#]P+!#Dh/!=-G%bP!#^-9!#]N4!#^-'!#\|'c>!#^17Z!sa4!wK+!$m6'c?!s8,O!#W-1!sP2@eQc@!#^1%]!#Kf37!A3',a8O2QbR!#^#3^!#K\4a!/c9%a9!#K\5!#]N'!#K\,bS!vO&S!#^#6!#]Q2!#^#$!#]1%cA!#^&4a!sW2!#3Q$!$lv%cB!s3$!v61!sF/CeQcC!#^&+b!yn5!s>$c!yn0=O2QbU!#]s6c!yn8!7=u%a>!yn5!s\$d!yn8!-G/%bV!#]s9e!yn8!sA$!#\i'cD!#]v7f!yn8!sA$!2fj'cE!s8,!yn3!sP2FeQcF!#]vb!$<8'c!@3W%c!Cg^&!#]v5!0O8$Sc!<Vs%c!0@3$!#]v:!$j''c!#;G%c!@3|&!#]v;!$VV'!#4,$J!s^&J!#]v<!#]>$!#]v57!#]v98!#77-!#]sh}!tR,!#]s0C!#]s9D!tR0!#]p~!#]p+!#]/%!#]p0~!tm2!#]p'VO!$]Z1!zH&!#]jU[!~;98\!~;0wO2Qba!#][6\!~;8!#ed%ax!~;9!#\}+!#][/!@CT%az!#][9!#]24c1!#][7_!sO5!-U_%8`!#][6!#]C+K!~V/8!%<4'cLQ!#]['c!#8s38d!#8s,}O2Qbd!#]Q3d!#8s5!xN&a~!#8s5!#\x'!#8s-1!#5T%1!#]Q6!#],2c3!#]Q4g!sJ34p+08h!v0-p!#]>,M!#91'8!@4[%c!-Y$%!#3J%i!yS5!s>$j!yS/b4O2Qbg!#]B6j!yS7b!;I|%b5!yS5!s\$k!yS7b!%D7%b7!#]B9!#\q4c5!#]B7m!sO5!G,m%8n!#]B6!#]&+OQ!#]B-!#7b+P!vS&!#\`'!#]B'=!#]B+b>O2Qbj!#]:1=!#]:5!@-5%b@!#]:4?!#]:5C!v7&C!#]:4!#\p2c7!#]:2l!sH39Qc8!uz/!#\o'QQ!#]:1!7_2'c!=n;%cSQ!#]:T?!#]:3?!#]:0?!#]:'?O!#]:&!$;a+=!#]:$>!#]:%?!#]:$!#]5'46p!'F8&Ep+08_!#]:~!#]:~!#]:~!#]:~!#]:~!#]:J8!%p>1Sc!7q9%cT!$;m~!$;m~!$;m~!$;mwD!#NV%!4#U,TQ\eQc;O1Sc!&D8,cU!%pe61<QYhQ!43Q'!%n9$!%li+\p+07!%W~$p!%nM&!%u5;!%nME!'qv%!&4&,!'qv$7!'qv-7bp+07ap!&&h'!%n92!'qv,7!'qv$7!'qv$!&1W-!%n9+!%s?>!IS?/!u[&f~fz!Oxg&!sv$O2Sc!&FL&Y!%sM,!w?$7O1O2frfn!45t+!%s52!&Kk'p+07!5Hs$!vF>!&G;&!%s5$^!v1%]Q2if!9-s8\5ScW!#c53!#c'&6O!/D[2!%m#0!}n%X!sW8!sT'!sL$4ScY!#dC86O1QcX!#d4%ScZO3Sc!yJ$^p+01NfEg03]DSc\!se&cY!sP&]Q!sN/Q!3>y$!u?;7!u?5!+Y13Sc^QW!3`M6!sh+c^!tv&O!3?w$c_!1rQ&x!uA%2Sc`!3=9$76!33|$c!2%22!su&8!t_5!+T$3Scb!27T-!s`5!s]'!sS%c!s\$!1wn$Q!tV+7!tV&d!ty+!1F;$7!16U$ce!s;$!s8'!#>y%f!u'9:!u'5!+Lq3Scg!3?847!5L{17!BT%&ch!u'0!t[-!-zD'c!2rp$!3=l+!2nI$ScjQ!3;:&!-z3+ck!u09<!u05>!u05l!3>;4!s`/!s]'O!%-=&!u,'!tX-!0sl'cm!w7-!sA$!+3K$c!?x$$!s8'!wd&o!u,9>!u,5!+;-3Scp!3=;4!s`/!s]'!u,4!tX-A!tX+q!u,,2!wO$!$jX$crQ!39:&!2j>$!{f$s!u,9@!u,5!+4C3Sct!3<;47!50,1!tK%O2Scu!u00!t[-C!t[+v!u0,31p!%+q&ScwQ!38=&7D!-rE&cx!u09B!u05D!u05y!3;>4!s`/!s]'!sS%z!u00!t[-E!t[+{!u0-7p!%xJ'c|Q!37@'FO!37@%c}!u09D!u05!'{L/Sc~!t^$d0!3:D47!4{21!tN%O2Sd1!u30!t^-G!t^'d2!u3$!#Cj&!2sh$HO!#S:%!s5+!2sw%H!t#'3!sY-M!sY1!s5'!2q:%!sY+4!uo9F!uo5!'u&3Sd5!39G4!s`/2!t806!ul/!ty5I!ty1I!ty+!2be&d7!x?'!37{&!'b|$d8Q!,lm'J!,lm&d9!uN9H!uN5J!uN5:!38J5H!uN2!Dp\%Sd!2j#-Qd8QNY!#6Y&!36l&!'\5$d!s;$!s8+!|n%d=!tv9J!tv5!'ce3Sd>!2>3+XJ!tU0!t:-M!t:+?!#6;,!#BL%8!s?$@O2SdAQ21Qd@!32q$dB!tf9L!tf5!'\\3SdC!35u5L!v^2!2cV&dD!u/0!tT$!tl+!vV$E!ta&!3Q?&!34T'!$TS$d!3Ne$!s8'!31w$dH!u69N!u65P!u65I!2?0+!2^w$!tm+!t:-Q!t:+J!tg&!333'!'Dp$dKQ!/%A'R!#4E&dL!tg9P!tg5!'K~3SdM!2?I+X!#7c/!t:/S!t:+N!tg$!t:4R!t:5!'Dk3SdO!32<5R!x32!F$+%SdP!t[%Sd!3LB57R!32?-dO!u--SdRQ1wQdQ!u<&!sd7S!3/p2!s<'!u:3!'AE5!t7-S!#8],Lp!#yY$O2SdTQ!#6P'V!#6P'!sB&U!wr9T!tJ5!#i<3SdV!3-W5T!v^2!KBF&dW!x;0!tb-W!tb+!I$=$dX!u>-Mp!&%C%2SdYQ!#6:'X!#6:'!sB&Z!u>9!/i+47X!u>5[!3,T5!/i01!t6%O2Sd\!u>0!tb-Y!tb+!'-`$d]!zZ1k!sm&!3%25X!tu5!'2-3Sd^!z@'_Q!2C#1d^!s{A!sx'!sn%`!u80_!$&J&!s^'Z!t[5\!t[5afSO2SdbQ!2|#%!sc&!4?>17!Hr-+dc!2q&,!sT&!/tW+\!|B$SddfUO2SdeQ21fUQ\bO2Sdf!2ma/!2>%$]SdgQdbQdc!2ma2dh!w4,[O1fTO2Sdi!sv%ddO2Sdjf4!2vH/]O1fVO2SdkQ!2zK%!s?,!v$3!1y03SdlO2Sdm!tr6^SdnQdiQdj!tr4o!2FI+deQdfO2SdpO1SdqQ8rQd!392&dl!tg%r!tg=!td'!tZ%s!2C`$!sW%!2{?,^!sW2!HgL&dt!2Ct-!#T?,!3nh17!H`z'!uA+QX!#^R'!2Bo'!2C#+|Qdq!2Cv$!sK$!#_a$]!sA$!2Bz&4!2Bz/}!2C2'Y!s+$\!2C2'!s\%^!2C2'D!s+$_p+02I!s9&u!s+$vp+02H!s9&w!s+$x!/<:$!s9%t!s+$yp+04N!s9&!E^]${p+04P!u0'!t]%p+04R!s9&s!s+$~p+05E!2B'%0!s+$1p+05!2B>&!'&8$3p+05U!s_&r!s9$4p+05W!sL&!s+%6p+05Y!s9&!2,u$8p+06j!s_&q!s+$5!s9&!#WH5cbQcc!&c2&!2Bq6c]Qc[O2ep!EZ|%c\QcZ!#XI$1NfE!sj$_QW<Qc`Qc!3Oi68!3nn-cb!#3:-c`Q!#Un$ceQ!#UJ2!sb$:!3lG-cg!sb0eQ!#TH$cjQ!#S|2!sb$<!3i|-cl!sb0jQ!#R}$cnQ!#RY2!sb$>!3gY-cp!sb0nQ!#QZ$crQ!#Q62!sb$@!3e6-c!3@W-!sY$v!sb$wQ!#Oh2!sb$B!3bk-cy!sb0wQ!#Nf$c|Q!#NB2!sb$D!3`H-d0!sb0|Q!#M=$d3Q!#L52!sb$F!3]A-d!9Fp-!sY$7!sb$8Qd!3706H!3ZX-d:!sb0!#IY&d<Q!#I52!sb$J!3X5-d>!sb0<Q!#HT$dAQ!#H12!sb$L!3Uk-d!32%-!sY$F!sb$GQd!3pv57N!3SB-dI!sb0GQ!#E|$dKQ!#EX2!sb$P!3Pw-dM!sb0KQ!#Dw$dQQdR!s%$QQ!#B,$dTQ!#AZ2!st$T!3Gv-dV!st0TQ!#@Q$dYQd!3_`6V!3E?-d[!sb0YQ!#>u$!#=z'!s/$!#=>'dgQdhQdnQ!#98-!t#+\!37/%djO2SduO1Sdv!s\$u!sy$kQdmQN|Q!#;-$!#8l8a!#8o+!#;-2w!2zk-!#8y8a!#8|+!#E~2!2V8<^Sdx!#9@@v!#9@~!#9@~!#9@~!#9@j!x3%8O1Qcb!#jm&dy!#9J8Z!#9J$f1O6!$P~$!#ji%fEO3g03^TSdz!5B8%_p+01OfFp+01If:O6!&kR'7_fFO3Q!4vs$dyp+01PfGQcbQY!#:L$f3f;!0P_/cbQ\[O2!ty,!#Y=$cbQcbO2Sd{O2Sd|Q8r!$PE2!8|I&!sn$x!s;,!$IJ-]!$K&3mQ1h!1^z$!$Ka'[!BOF%!$7C3!#g50Sd!0'L3!$Ky/!s\+!,$4/Sd~!$L1Ed~O2Se0!t+-!$Q6P!/c%$!sy%p!';Y%90Q[W!t|0!$PyF!#]^$!$Py1!Fnp%!$<M27!ELi20!$Q07L!$Q0M!#\Z$e1!v$2!0'[Q!$Os$!$Q32!?W`5!s>$S!u<C!sL$T!$QBM!>cb$e2!x>3!$QE&Q!zy2k!u&-!$QE3!=;q8Q9T!%h?+!{,%!0']/\6!sV3[!/`#'!$4c'\!>q4&5a!sW$Q^M!$4c0!%0m%!$4c/\!$a,%\!&084\!&085\!%$S%\!%$S4\!%IX25!&_K,!%f/'e!/uE$!$4}1!s<'!&/p6!$Q-+e4!sL%e4O!$IY0!s?&Se5eQe5!$T#+!%X'5k!sx+!$;M&c>O2Qbr!$T#6!%Wt7c!#3g%c!Bv^0!$T#+!%Wt;!#>8&!uD&!:e\%e6!$;_87!%Wt4!$T9'!$C,'!$T66!$yI4!tK+!$C/'!s5+!vh2!sM1Se7eQe7!$T3%!&@_47!&@_,cAO2Qbt!$T33!&@K5c!:di%cB!$B>57!&@>:7!&@>%e8!vV&8!$BK57!&@>77!$Ck%!$T=3!&@;77!$Ch$!s0$!v=1!sC,Se9eQe9!$T:+e!z%5!s>$f!z%0DO2Qb!%#Z6!$RC+!z%0!1pR%cE!z%5!s\$g!z%;!sD$!&@A'e!>f4%e:!$I78!sP+!$TL5i!z%:!sC1!$TI4!$Dq'!s5+!z%3!sM0Se;eQe;!$TFa!%h}'Se!%Wk%e!%n<&!$TF5!<}?%e!0U`%e!&s#$!$TF:!&=#'e!$Xp%e!$Xp&!$TF;!$x\&!#4L%!#3?%e!@Rs&!$TF4!$Sx-:!#:g'!$TU5:!#;D88!,LJ$e!0W5'!$TX=~Qa`Q9=!$TX+xQabQ9I!$TX4!$T2-F!td1!$Tg0!DY198!&%p$e!@~4'!$Tj~!$Tj,!$TK1!#gu/SeB!u>/!#>6&eB!#Dl98Y!sd1CO2Se!2<H'!$U7V^!#3888_!#38/1O2Qbc!$U76_!#3872!#38%2!#388!$SX'!#38/c!?/j%cL!~~9!$Sv'!~~58b!~~>8b!~~<8c!~~08c!$UU6!%xR'eE!sb0!&gy'eFQ!$UU'f!#:=38g!#:=,3O2Qbf!$UU3g!#:=5!$jx%c4!#:=5!$T2%!#:=/c!@\`%cN!#:05!$TP%!&SH2j!#:08!s>'!&SE1k!#:0&8k!vD-!s@,SeG!sS,!>|U%e!@`6&!#4m$l!z,5!s>$m!z,05O2Qbi!$Ui6m!z,8!&s&%c6!z,5!s\$n!z,8!$nC%c!$nC9!&PX+!#A03!&PS'!#A06!sC,!#A03!&P1'!s5,!z,0!sJ0SeI!sb0!#9K+J!vq&!$TO'!$V/'l!#HJ+c7O2Qbm!$V/1l!#HJ4c!$nK%c9!#HJ3!$Tl%!#HJ/c!$nI%c!$nI3Q!$Tx%!&Q?8!9Q+'eK!#HJ7K!#HJ<9!0:J'e!:~R%eL!vV/!s<&SeM!s_3!09t'e!A3&%eOQ!$VcB!-B,,!/9H<!4wv:L!/9bF!<-3+7!2zdW`!CXT$N^QN^!#95'!-BU,!2y_'JQ!#_[&9!$;149!$;13!zY/!&ke%!sO,!s<+!/`%-!$XQ~!$XQ~!$XQY4!tp$!$QV$!$X?%!$XcX!$Rp$c!s8-!$Xc~!$Xc2!$XQ=`!yN2!$rf$!yN08!'Es3SeP!yQ-81O!#_V%ePQe!0k>,!$Xo~!$Xoy!$Xc~!$XcXi4J!&Qp%!&[:$Ji4K!s7%!EHK$4K!0k~$1wQd!3IT$!4~'0cb!4~'%YeO1O1SeQO!#dV0d{O!4}M$eQVDQdyQcbQeQ!5D0-!#eQ%O4g03_cf!@%b&9O!;l$+!0Ks1eRf3!#eA2!#7z&!#9|%!s;+!#]F$]!'Df/!#e9&?!#_g-d!2d|+!#cl/0!#dr:!$KX/SeS!#_aEe!E%N3!#doM!>w9%!sv$!s6$O!%n2,[Z!u%2!#dwF!BP2%!#dw0!=Z/-!#ck/0!#dh7M!#dhM!'A]2!#deVRO!#de5S!u&/2!u&?!sU$U!#dVMU!u&6!#dS'R!z32k!tp-!&:i'!yc39T!0Dm+!sH$\1O!#dD-!2f?1Q9[!#cj+!#dD'!&/1,\<O2Q\!&/%1\!&/%5\!#U9%\>!#Bx3\!%P=52@!#cH&SeT!#7$%T!#C'3!#ck35`!#c@&!#Bq24!#Bq<!%58+e!=Pl$Qe!@1v'!#d=&!=Q,%eVeQeV!#d=+!%]}5k!sx+!#Iy&!#bB'!%]},c?!#dL6!%]}7e!#J0%e!#J097!%]}7!#c#'!&|P'e!=tA%eW!#dL9!#cl4!u0+!#cl+!#dL5!%$:4!tK+!#SX'!s5+!vw2!sM1SeXeQeX!#dL%!&=L47!&=L27!&=L'cB!#dV3!&=L5e!9j6%e8!#Q?57!&=L:!#c[%Se!2g$%eY!#dV6d!#QL6!#cc%!#dV4e!#QL67f!#QL&7f!vG1!sC,SeZeQeZ!#dV+!&}Y5!s>$!&}Y3!s<,!zB&E!#de6!&}J7e!#o:%e:!zB5!s\$!&}8;!sD$!&}8'e!$z}%e[!#de9!&}88!sA$j!zB:!sC1!#de4!%%z'!s5+!zB3!sM0Se\eQe\!#deb!&zJ'e!B=z%e!B=z&!#de5!;[s%e!>e%%e!CMt'!#de7!&z&'e!%l>%e_!t%+!#de9!%$/&!#4t%!9cQ%e!0w]$!#de6!#cv%!#dV5!Dx`5!s>$!Dx`/!#dSg!#cd%!#dD5!?_g5!s>$H!tR0!#dA~!#dA+!#c9%!#cz0!=o`:8!$K`3!zH&!#ctU!'MJ98!'MJ/cKO2Qc2!#ct6!'M+7c!;oA%cL!~G98!'Lr?!#b|'Se!#?H%e!&P#:!#cN4eE!#cw7!&\:4e!D+=%8d!#ch6!&\O+!#ce,!%}D+!#cb&g!#9S38h!#9S+cMO2Qc4!#cb3h!#9I4c!@KD%cN!#9I5!#c1'!&Oo3!AJw%e!Oi/%eb!#co6!#cA2eG!#ce4k!sJ3Hp+08!%j;-p!#cH'!#9_'8m!s6+!#cU'm!yf5!s>$n!yf0OO2Qc6!#cU6n!yf8!>#6%cP!yf5!s\$o!yf;k!#b]-Se!9p>%ec!#@K8!#c/5eI!#cX71!sO5!#\F&2!#cI62!yf2!s;$3!yf0!#bi+!#GI&c!'6N,cQO2Qc9!vQ1c!'6>5c!'On%cS!#GI3!#bl'!#GI1!9ch%e!&VM%e!&VM3!#bj4eM!#GA2L!sH3OQeN!v#/!#bO%Q!#bo1!$zY&!sC+!%:NAOQ!0f>/9C!$bg%!s5,p!HRy%B!#_{~!#_{~!#_{~!#_{~!#_{~!#_{0!#@%$!#_e&!',81!#_B~!#_B~!#_B~!#_BY!s+$!zx$4KO5!1K^%!#]u-!1K^$eRQ11Q1x!#W5$O7Q!6<}7cgQch!%0s::O1Qc!6;[+Seep+07b!4-e'!7RG%ef!%:L+!PP;$hO!%:;,Segp+01gf3f2!$F>/efQUjQ!PTT$SehQc!&a4%chQefO2SeiO2Se!4uz$!sZ$eh!tg,!sQ&g!sQ&kO2SelQ8rO2Sem!#]=0!#[Q,TQQ9IQ:aQ?e!/3V0!69r:!21J'eO3SenQNj!215'Q!213+eo!#q4+!0c_C?E!/:O|!5y_+ep!<{8:5O6Seq!1c[a!CCh$!5{9'\_O3Ser!0,s'!sa?!68a$!CCv/!/9'R!#sn/1Q?HQ1wQNSf4O2Ses!1b>/!89c%et!CMk&!D[-&Q2af4!#m82!++Q%?=Qet!#<\+!s++!/8E5!=}40!#;?0!4kA$!zp$A!/7q$Bp!Nb=&:!68X'4L!68X$!'EU$L!~I$^!s+$_!s2-e!sD%Q8OQ!{N$!{IG!{F-!#xr2!zdO!y6^!D[;HerQ!CIxT!x~'!xu1!xh$Arf2!x7%!Dau+Q2af3!#jw-vO2SewO2Sex!CIx9!xU'f0!x=A!5{3&!x-H!41b$Q1wQejQemO2SeyeQey!#of0!#5q$VAQeg!#of$zO2Se{!#5y$eiO!5nG,e{!#5k/ek!#p#%!#p%%eeQefQez!#p%-I!s9$gO4g03a;!%JG%!%Hw+`p!$WO%!%J[,!+9s;!%J[E!--K%!+Ma,!--K$7!--K-7fp+07ep!+Fg'!%JG2!--K,7!--K$7!--K$!+Nf-!,vr-p!uK+!%JM8!KhV/!ua,1Cf~!R<6&!t#$O!%JB0;O1O2fv!%JD-!%JB29O2Qc!vA$!v7=!+jO&!u2'1if:p!+q1&U!+e-$T^!&-;5WsQWt!$oI&Lf1!3pC&fMf2O!3p@&3QW!,Q/&DXQ!3ob0O4Q!%K&4ctQcuO4Se|!#>I8@O1QctO4Se}!%IL4p+07!CRM&!s3&Q!-{<+Se~O3O3!5k:$7hfOf4Q!%J^'!t>+e}!#?L&f1Q!sQ+Q!%Jf@!5$k,a!}Z/!#7{/f2QX2!#@q:AO1Qf!sD6W}QW~!#A0'!%K#%f3QW<Qc<!%IB%@!%C&$f!$nA0c!;CV,c!;CI7!tG$B!$sN/!$p&-O2!t1,A!t1&!5$t$NQ!%JM'!%?y$f!2>m$!s8'!#SW$f!5$10d0!$sz+!%?#'1!$p~7!sN,0!t^1!t6/!1W0'f!4AX&!%J$'!&f1$f9Q!%HN'!1@h'f:!tc15!$t{+!%=v'1!$r#7!sN,!;9q1!t6/!1@l'f;!vH-!sA$!%>&$f!s;%!s8'!vu&!$q{0d:!$u|+!%=3'1!$s$7!sN,:!tc2!t6-K!t6+>!tc,!%GM$!$`;$f?Q!%G_'!%=o'f@!tc1>!$v}+!%=A'1!$t%7!sN+!$t%/O2Q!t6/!%=k'fA!tc,!%G$$!+=s$fBQ!%G:'N!%8_&fC!tc1C!$w~+!%<u'1!$u&7!sN,C!tc2!t6-O!t6+D!tc-7p!%=A'fEQ!%Fj'PO!%Fj%fF!tc1I!$y#+!%<k'!tc5N!$yO/I!tc2!t6-Q!t6+G!tc$!#Zk&!%6]$!H</'!s5+!%6l%!4pR&f!<V\,!%4x$!sY,!s5'!%5/%!sY+I!uG1M!$zd+!%=K'!uG5P!${4/M!uG2!tT4S!tT1S!tT+!$fK%Sf!%?|&!%GU'!$ek$fKQ!%GU'T!%GU&f!$yJ0dO!$|',P!u%<R!$|S/O!u%2!t6-U!t6+M!#3s&!%GB&!%<X$fNQ!%F-'V!{A+O!tc1V!$}+,W!tc<T!$}T/V!tc2!t6-W!t6+P!#3s,!%EP&:O2SfQO2SfRQ21QfQ!%E[$fS!tb1[!$~+,\!tb<V!$~T/[!tb2!t/$!tG+!|x$!t9$T!te&!%Fn'!CU&$fUQ!%EZ'ZO!%EZ%fV!tf1^!%#0,`!tf<X!%#X/^!tf2!t6-[!t6+W!tc&!%Fj'!,8r$fXQ!#MT'\!~e+Y!tc1a!5Rp5!%<>,!su,!s$&!u%7Z!%$w/a!u%2XQ^QQ!%?>-dd!%EP+\!%1]%Sf!%$F6\!%E{/d!sQ'[!sQ1Jp+07!6C|%f\!5Oa2!6D,%f]!te-Sf^O2Sf_Q1wQ!tG%f[!t~+!tW7]!%Fn-dl!v$7!t;$^!tT&`!5N32^!tT&!v;1Sfb!#7;,Lp!%;-&SfcQ!#5V'`!#5V'!sB&!4e{0dw!%+E,t!wj<^!%+m/w!wj2!t=-a!t=+!,+B$fe!tq-Mp!&<^$O2SffQ!#5@'b!#5@'!sB&g!v:2!tS&`O!#E'3bO!#E'3h!%F[5`!zQ2!:eY%Sfi!uh<`!%-s-fh!uh2!u4-c!u4+!4&J$fj!zm0!st%b!%G,7b!uG5!,%93Sf!#;x%Sf!5X76c!5Ex$!5K%1c!5Ex3f!52@0fk!t]A!tZ'!sk&!vA&fl!uw+!tZ7!6$#%!5IX1!6$#3Sfn!v@1!sM$e!5H97!;`<-SfoQ!%I~1!u1+!4'}47f!vh5p!5HY5!4+$17f!#4\Ad!5HY-f!%<a-O2Q!tp&!tg-f!tg5!+|x3fUO2SfqQ!%Fr0g!tg2!5~7'Sfr!%,F%!t6-h!t65!+y<3Sfs!5Cj5h!t62!J@r'!%IX/!%4T$XSftQfqQfr!%IX2fu!vA,g!%J~%fv!t9%fsO2Sfwf6!%KL/iO1fXO2SfxQ!%6^0i!uA5!+z$3SfyO2Sfz!tr6^Sf{QfvQfw!tr4|!z,,!;a6$fWO2Sf}!tO'!uu$!z0&Sf~f5!5=a/k!sY%YO2Sg0Q21fY!s?+!sY&g1!t^6|Sg2Qf}Qf~!t^3g3!%:r/fyf!']E$!v':!v$'!z[&2Sg4O1Sg5!zc,fxQfzO2Sg6O1Sg!4pI$Qg4!#7$&!sz'j!w#5!+|?3Sg8!u`%9!u`'!sc5!s`'!sX%QN|Q!sT%!5Hq,!6$t17!6$-'!4m>+!5H[,!9A417n!t&-!vR%!%<;3!#wo$!%;/$!4jS$!4jc+]Qg5eQ8OQ!v%$Qg!4oT'!u?'!uX%:!uX%g8!u:&:!u:=a!u=,!vM1!%Pd-!uG9a!uJ,!sa3!%Pq+!%>W%!uE<7!4mi/!#v_$^!u~'!%V&+!sY+!%>om!%=B%!%>o-!%={&!%>o,^!s9&!%>o,X!s9&!%>o,Z!s9&!%>o,\!s9&!%>o,O!%={%!%>o,]!s9&!%>o,_!s_&!%>o,a!sL&!s+%6p+05c!s9&!%>o+7!v2'!%>o+74!%Q18yQcz!#]=:BO1Qcy!&$}+!%?,6f1Qf0O2ef9!%QN$e~Qf0fOf4Q11Q!#]Q'!#]D1X3!#\t+!5^\/!sR$5QW<Qf6Q!#\A1X:!#[q+!5Z,/!sR$8!s[$9Q!#[91XB!#Zi+!5Vi/!sR$;!s[$<Qf!5W`6!7al$!56f17I!#>02!sf$>!so$?Q!#Y=1!sY%K!#Fx$g;!56217K!#Fx$g<!su0?Q!#Xs$fBQ!#XO1!s\%!7[c$Sg=!55Y17M!su&!%O%/fBQ!#X,$fEQ!#Wa1Xp!#Wa,!&+g/fEQ!#V}$fHQ!#Uu1!t9%!7Un$Sg?!#V&,|!sh0HQ!#U$$fKQ!#T\1!sh%S!v|%!#T>'!s<'!v|4KQ!#T4$fNQ!#Sh1!sY%!7PL$Sg@!52p2U!v,&A!su0NQ!#SF$fRQ!#R{1!s\%W!tf%!52<1W!tf5RQ!#RP$fUQ!#R+1!sY%!7M1$SgB!51]2Y!tf&!zL1UQ!#Qb$fXQ!#Q>1!s\%!7><$!51%2[!tf5!#Pb&fZQf_Qf^!s/$b!s8$cQf!5446_!tx&D!50=2_!tx&E!t/0cQ!#Lf$ffQ!#L;3p+07a!su&F!5/d2a!su&G!su0fQ!#Js$flQfm!s%$lQ!#Gk$!#G9'!s/$!#EX'ftQfuQf{Qf|Qg2Q!#?O1!t9%!6@h%XO2Qf~O2SgHO1SgIQ8rQgHQW<Qg0Qg1QN|Q!#@|$Z!s^&!6>'&!%Rz+[!s@&!;wH%gJ!#=G>|!#;$@I!%RY,!#:~~!#:~~!#:~~!#:~uX3QX4!#rq&gK!#:a7e~!#:a%2!%Rh&!#rh&4O3Q!%Rc'ifPf5f9f2!%R]-if5!%R]'gKfQf6QcyQYef9f4f3!%RW0y!%RW$X!+U+%X4QcyO2SgLO2SgM!$&<I!$2_GenQN8!$2Q5!$&hM!$&]9V^Q!Ee;/!0^eQFQeqO7SgN!$'m_!>P:$!7#wI!7#i$!$~U,!$1oc1`QVbQ!Ee~$wQ^]f4O2Sg!$8q-!&dj$Q1Jf!6=T$SgP!$+H'!6=P$SgQQe!$GA,!$1cCN4p+!>e==>p+02B!7Aq-!$+BGQ1wQ!z9$O2SgReQgR!$u$1yQeQ!zr'gL!$tl-gK!sD&!$'i,!{c&O4!vE$!3zA+!&9,$Q!4]14X>QX?!}U+SfT!&=^-E!4\1&gTQ1WQ1xf;!4t0$f7!$uG2!#y}'gU!u0$x!s>,O!+Fx6!#xp&!wE1SgV!$pm%!$u-'!/$21SgW!$p}+!sK+!&6Q1!$Y`77!-wz3!tH1X!$vV8!&5\/SgY!$qa2SgZ!$qd5gY!t/0!sN$[!$v\M!4J;%g!BO1%!s9$O!'ek3!'Zh0!u?']!$vlG!#pV$g^!$vo2!?P797!ET_6g_!$w%5!ET_6g`!$w+;!ET_6g!AVLS!2vS$Sg!AVL27_O!$b{7!%}I&!uE1!AV[57!@dI6g!AV[;7!@dI6ge!$wJ+!%Te'gf!|6'!s>'O!%\z6`!|6:g!2aq-!,-0+g!;c'$Sg!AVj&ghO!,;Z9!%C?'g!;e~%g!'7$1Sg!B6V$!sW'!$`/'!sT%m!$X'+g!C|g&5aQgkO2Q2@Q!s|&!$X3+SgnQ9`!s>'Sgo!46k;!%Di'g!BO#%g!+wP%gq!$XV/SgrQ9fQ!sL+s!46k;!+=X'g!=?+%g!$C8%gu!$Xn/SgvQ9lQ!sL+w!%^h8!'%D'g!BO0$!$Y6,SgyQ9pQ!s?&Sgz!$yW8!'$y'g!'kf%g{!sh,!4Q8&!sB&Sg}eSg~Qg}!$y]+!tP+h!=F&3!+pw77!+pw57!+pw4Sh!=F9,!tr+h!$`P0!sf+!%Wb'h!+1>%h!=F91h!=F9,!sS,!=F99!$rq'h!%_[%h!=F91h!=F9,!sS,!=F96!$rw5Sh!=F9,!%Ww'h!=F96!$r}+!s5'!sk,;!$zD/!$s$'h<eSh=Qh<!$zG%!2qs%h>!$zJ/!@SC,!$xY$n!$r4'!AU_-h?!$zM%!,1R%h@Q:@Qb!G1m%ShA!$z;%!+DI%hB!&{-0!+Ra%b!AFv1h!E@F%!'e`&h!E@F2!'/%%!vR0!E@F%!'/D&h!E@F28!?Yi$!s0$!s\,G!$z@'!sF&ShHeShIQhH!$nk+2!vZ+J!$nn23O!$zF5!$v>'O2Qe!=R9-hK!$o$+!$vb'h!E@'4fp!%[g-h!D=G%h!E@'1hN!$o@+!sS,O!$oC8!$vv'h!#E4%h!AD&1hQ!$oF+!sS,R!%TQ56!zq7S!$o[+!+5T'hT!%TW5!%]['!s5+!sk,U!$zs-!sP+ShVeShWQhV!$zvb!&^j'h!+L=%h!+L=&ShY!$zy5!=jB%h!;`I%h!,Fl$O2Sh[!$z|8!4SY'h!+K`%h!E[;&Sh]!${#;!2qN&!#6A$h!$|7%h!=vA&Sh_!%`i@!G8Y+12;Sh`!${<2!AZQ9!$yh0Sha!%`lsS!tg1b!${Q2S!#CG88T!tg1c!%`o~!%`o<!5'W0hd!uA/e!${v+hd!#I<98!#|g3!uG'f!${yV!#7h+g!#442!:4l&!#440!%ZA&O!,6Z,!s:,!}+,h!#4C+!+Cj'hi!#4C8!'eG'h!'d0%h!CZv1hk!#4C+!sS,l!#4C8!'/y'h!P|O%hm!#4C1n!#4C+!sS,o!#4C5!$w1'!#4C-p!#4C+!'0t'hq!#4C4!%[M,!s5'!sk,r!t3+!$wx+hs!se01!s>+tQ!$};&9!?kr%hu!#<G-9!Bct29!Bct'2@!s5/!tN,v!#<Q$!s@&Shw!,6x49!%0R%h!'<>%h!?n51hy!#<v$!sN+z!$}k49!=eE%h!GvC%h!GvC1h|!#='$!sN+}!#='19!Bd@4h!DXw%!sA&Si!DXw298!#='&9!Bd=+i!sw'!=eO%i!$~9+9!=e-%i3Q!$~<,!%]%+i!Bl629:O!#E95!%\v'!#E9,!s:-!tX,!BlE+!%]Q+i6!#E97!%]9+i!+e{%i!A]g1i8!#E9'!sS-9!$~{8!&uq'i!%vk%i!A]y1i!2hP+!sS-!2hP59=!|%6i!2hP+!sF+Si!2hP59!2pm+!s5'!sk,!BRg+!sM+Si!BRg/9!#<a'i!BRg&!$|q'!;jG&!#;=$iB!,7J5!3/<'i!BS00i!BS0'2@!s3,!tg,DQ9!sK+SiE!,7P;!3/8'i!32e%i!'MV%iG!#N}0iHQ9fQ!sL+I!,7V;!3/f'i!5+H%i!GVJ%i!H671iLQ9lQ!sL+M!%eC8!#]B'iN!#N}3iOQ9pQ!s?&SiP!%eI8!$Ws'iQ!sh%iQ!sh,R!vk$!s?%SiS!sb3H!wh1TQ!%eIE!3S-?1Q!4Hv3!4Gd3\C!>vF/8!1du18Q\DO4!4G,~!4G,D3AO!4G$4i!1J++!4A+~3JQ!4=m/9O!$PO&iVQ!'A3'O!$O#&iW!4=m$2:!$0H'9!/F-1f>!s[-!sz,!#:y$MO1f=p+09N!sk%!~4%MO1fCp!P@<%!J=8$Ep!-~J&Up!$mN%8o!4=j/!%/5~!%/5~!%/5Z!%$O$!1,X$!%-i$!'Au,!s8&!%%3$=!s8-!%%Q$?!s8,!'Ao5!%&;$d!s\-!%&Y$e!sJ-!z9%g!s8-!%'=$i!s8-!%'[$k!s8-!%'y$m!s8-!%/5B!#kH&8!'+/'fjO2O2SiX!%/:~!%/:~B!%/4~!%/4`i4M!%gK%!,D'$M!#oC%gUQgVQgWQgXQgZQ!#l/Ig\Q!#kI=g^Qg_Qg`Qg!Ae0HgbQgcQgdQgeQgfQggQgiQglQgmQgnQgoQgrQgsQgvQgwQgyQgzQg|Q!#ad$h0Qh1Qh2Qh4Qh5Qh7Qh8Qh9Qh:Qh;Q!#]F$h>Qh?Qh@QhAQhBQhCQhDQhEQhFQhGQ!#ZR$hJQhKQhLQhNQhOQhQQhRQhSQhTQhUQ!#VCU!#Un$!#UF$!#Tq$!#T<,!#Sq$!#S??!'b_C!#Rt$!#RB~QapQ!#Qg$!#Q/OhgQhhQhiQhkQhlQhnQhoQhpQhqQhrQ!#Lp$!#L^$huQhvQhwQhyQhzQh|Qh}Qh~Qi0Qi1Q!#I5$!#I$$i4Qi5Qi6Qi8Qi9Qi;Qi<Qi=Qi>Qi?Q!#Di$!#DW$iBQiDQiEQiHQiIQiLQiMQiOQiPQiRQ!#@9$!#?wg11Q!4>W3!4={3\S!?7B7Nrf9QNn!#?uH!#>^-!47L~!47L%Q\Xf0QiVQi!#p`%!%0a$!#>+:!#>X,!#>6^4P!#>;,!%CP$!#>;~!#>;~!#>;~!#>;~!#>;~!#>;0JQi!#dn$!2`k,!#>&~!#>&~!#>&~!#>&Y!s+$M!$7}/gT!$7}%!&XF%X?QgT!#BL$YQ!%;8S!$7z3^!1W2/!1q89!66O$!s:%e!%Ct9iZ!$8N,!8?XD!4$=:F!1UCA!4'e-{!4'e$i!?Ec'!$9-C!$9l<!1VaI|!8NQ1!4%<g!$9`O!4k=+!8V1W!xz1wQ!51@%Qe!-'V$!z5'f3!8:e$!$|D%!Eac$<!6dE$!sM-Q?!+1r$Q!$9w&gQQ?4!#XA+!s++!1Uq7!%?%'!={r$7M!97[&7LO1f7p+02A!$9iW!|$$!$9>&S!|Q&3eO;!uz$!3tj0!Dz0&!#\f$Q1W!$\]+E!#S;-!vN$!%PF'Si\eQi\g03bWp+07lf8p+07np+07mp+!-WWB1f3f2g03d0f8Qd0f1O3f0f4O@Q1F!sp9!%>-%F!vH%!su-O9!%Qz8!$;,/!$_-1GO!$c82i]QXA!$ZF:EO1Qi]O4QgSO3O3Si^!tk$!$<:%!%>x&!S}f&Si!029,1]p+!8+J%!s9%!sa$^O!8fH0_!s62`!s62a!s62b!s62c!s62jO!8g@<i`p+07<!$Ge3i_QUkO2SiaQi!GWq%XAQi_O2SibO2SicQ!$@H'ia!v8,!#`y%]!sQ&dO2Sie!sQ0!#7`,!sJ%fO2Sig!$AL$ihO2Sii!#7m;!#ND-!8\x$:aQ9If7!-'u$ij!$I&3!#81&Uv!#8:5!$I?+!#7k6!#7hf!%Si<6O6Sik!#7KD!8g?D!8fTa!8]E$!%TG+!8eU&!#HpX!$I421Q!$Hz'?4f4O2!8I{%N!1eM$1P!=\;%!%T>-3!|H&l!II'$!8f+$!}j&f5!}b3!Qsa'!sL'f!6\g$inQil!#6{5!#7%=p!%T[3Q!%-,%p+07T!s:-!{W%OO!%0j,3O2Siop!PAE&Tp+07GO!#BK$@i4N!%Tp$!,ss$Ni4O!s6%!,sp$O!#7_+!#7k0!sD%i4P!sT%5!s6$P!sj%Q8OQieQih!|=SQ!|6$!wk0!8p0O!zQg!8m'B!%UF$!8c}[!#=u5V4Q!8lX$!8l9$eu!8l9M!$WI$!xo9!xb%!x]&!#=6-N!xIG!x?4g!#FE>!x?AV<Q!8eO%!%Sy$P!tj%!#;f$GO5!tj`!8G&-icQiiO2SipeQip!$Q{0i_!%W=%i`O1O1SiqO2Sir!#9=$ibO!%W=,ir!#9//id!sC2X>O2QifO!8F{1i^Qi_Qiq!$Rj-9!s9$`O4Q!8e]7d5Qd6!#=g:FO1Qd5!sD5XBQXC!%OF,Sisp+07nf:p+07K!#>,/!0\E&Sitp+07?f5!'LX%!v5&!sX%2aQ!sF%KO2SiuO2SivQd!+lk%d6!s@&O2Siw!v#-v!tv,!sP&5!sP-x!sP0X!<_a%XC!sI-y!#<K%zO2Si{!$^6T1QiZ!#;Qd!%hiF!8|/'!#;`F!8e1a!8^u1!#u8'i[!x[%|!tZ'!8d{$!#;Uj!%hJ$?>Q1Nf!#J_2f2!y9$l!5U`$Q!#:y&inf2!#4XJ!#:a4!%MO&!s5-!yf%MO1Qd!~z$Rp!PU\&RO7!#3+,!~~BQ8OQixQiz!#S}T!%h:1!ykE!x[EV!<OZAi|Q!8cd\!#9F6YQ1`QV[!#9C$f!$Ua2!#OH>!wJ<R!#7K/!wEGy!#XDJVaQ!8dv%7N!tA-7C!%hi/!tAC!#8T/wQi{!#7:&s!#58$iu!8eB-!#6#%itO4Q!8e=8!#NU&G!#NU4!0bO3Si}QXH!#7l:GO1Qi}!#7l5EQXF!#7l/~p+07of;!8d`'7:!%8_%!}=$VjQi!3pg%XH!8cR$j0O2Sj1!#6h+!8dt&!+fe%1NQi}!sQ&2O2Sj3!sQ0X!3}9%XF!sJ&4O2Sj5!#7<$j6O2Sj7!#7<P!%yC-!8dkN!$mWS?L!#Zra!8a?$!$m#'!8e{%!}1M!#6?-VuQ!$lq$3O!8`j,e!,0a%?4!8``2!}A6!#5q0P!#5q0P!}M+!>Vm%Bp+02!#Ao0!%vzEj3Qj6!#5iN!3Q;S!8j,G!$r3@!3'q$N!#5cQ!wO-`Q?UQ1NQ^T!8dw5!w7%f!>Zf;!@y?/!vrH5!#5>KxQ!8fD%7Op+02UO2!t9N!#56-j1Qj7O2Sj8eQj8!#Fd,V}!#3$$j0!#F/-!8ff&!~r&j2!sC2!~d$j4!#FL3~!8fI4;!8fI7op!#^H/lp+07!t?$jp!%ur/dp+07cp!%wVC\p!+C3&M!#7>4p+07IQA~O2Sj!%5X&I!7/f$4!sT;Q!8VP'7I!7-4$!%:''!JtD-83p+08!y/$!+@Z$!%wm2KO!%wm+!F:j$7!0Ql$!/3j-!%wm&Sj:!8fI'!v@~!%z>%!/56+!K3X$80Q!tN%!+Da<!K?</!t],!TSC,!0p9+7IO!%y@&j!/d51!%pH%j;p!TiX+{fwfsfof!6`@27FO!+Dp,!0UA$!uW>fg!/qz$!+Dp$oQ!8f;$nQ2if!Juq,QW4!w~'8!50m%!w6@!uW/p!wE^!tl'Q!uq:Yhp!+G<0!y\&J!#gC$!/A#<f3f;f!sJ$@f!v@$>!#3=$:!8f1,8!s8$!u^<gp!uO]N!|U9!0up$!s3+!}$?J!}$/J!}$2=!}$/4!},'!+Ja%!}$3L!}$-H!}/0!/=q,!}$'f0OGQW6!xv$!vA@!w_$!vAZ!9zB%!tN-LO3Sj<!#U03>QXJ!#DB:JO1Qd>!sD5g;Qg<!#DB-j=!w$9K!wS/K!wS@K!wS/K!wS1Sj>!|I$f!9gi-85!w`'!&'u%!w[3!9|O,7I!wb0!+Od,!w[+1f0f9f8Q!8e#,!sN-M!&$,%j!<D2$!%<n'!vE$L!&#N-!%wR8f!sN4X!%qq7!ut$!0nm$Sj@!sT-T!sT%SjA!sW0XX!+L^-!sc%QoO2Sj!8d9%Sj!%G|0g=!sW,!%Gb/!s$%!t\2!#M|,!#J|1!0hA3SjD!>El-!s`5!s]'!t9'O!%_z6MO1!sl,j!vi7Xa!>F{17N!%DE2O2!>G#57N!&&\-!%z[8f!tq&!>DX+Xy!sN6Y:!sG,Y<!sG7?!sG-A!u;7e!t1-gO!wLA!td$P!&',-X!>K=;7!0``$!sQ,Y=!sQ%SjE!sT8Q!7`l/Y!yL+!%MS0g?!tK-|!t~2!s~2!w5&Q!yJ5S!yJ5G!>E:+Xv!uK7!sr'!sN,jG!us<!9{C$!sy-}!ty2f!>F/27R!8eA6!+;Q-8p!+;Q+!tG<!0Vm$!>Do17T!7P/@T!wC%!s[5o!s[@!uY$!s[5!8<P5!sd5U!tv%!%TH1U!tv-SjH!s^8Qn!s^8!ty+Sj!%S@0g@!sT,!%QK/!yF;U!yF5W!yF5J!>F3-!s`5!s]'O!ws:!sV'!sl,jJ!w1<!9|%$!>GL17V!#3tC!sM$!0Of$!%W[2W!w00!7jC57X!w0%!'ZL$!:59&7X!y'AX!tx%!s[5!tx3!sb6Y!t?%!7f_07Y!xI0!%Wy0gB!sT,!%U-0!xG8Y!xG5[!xG5M!>G]-!s`5!s]'!tb&!xG9YO1!sl,jM!vM<Z!vM%!t?-!s<%!xGH[!vN%!7h_1[!vN0!7n<57!9U\$!>I/17\!%Wy3!s`/f\!%[y+!&$F,!sJ0dl!V`{$1fBQds!v:<]O1!sN-!&$G6f`!sG,!&$,1!u~1gD!%\k+!%X|,!%oh0h!%\C+!%}1A!sN,!%}1%Sj!%^80gF!sJ,!%YE&Sj!9Vp%jQO2!#qHS!&[RO!@]39!#q\V!9n8%y!$<OG>yQ8\!$<O+SjRO7O6!#biB!%P{,!u/n!#^,$!u/,!tZ%!%Pjdw!3uN$!#CW'?!5>a$!%pT'g!xx%NQex!#Ag+!$=i$!%w%1!#mP>!#c;0i!#c;%fL!s7-!zM%gO1fHp+02`!&[@+Q!$+h$!'Fb$Qi4R!s6%!-z`$R!s+$!#~K$Ri4S!sB%!-r$$S!sX%Q8OQjOQjQ!&[T~!zfUU!5koG!$EA'?C!$n$+!zD/!tCw!5GQ'!yz%!&\UV1wQV3Q!#M+%f0Q?9!#4u$!yp,1wQVX!z3%1Jf1Qew!sH2!yg;!#ek'iO1fL!yO/!#rg/Q!y65!y+4P!$MHQ!#i^S!~`nAl!&acM!x6%Vw!x6-Sj!7ZO+jS!#jLO!~`%Am!#RH-f!8yE+!xB01NQAq!#3V+Vy!xBBf0fLp+07hf8!#jq/!x,C!899+!>^`'4!7OW&1!7V[8q!sL$R!7O}6!sL4!>^R'1!sL?T!srH8!sL=!%gi5dCQdD!#[V:LO1QdC!#[V5=Qg>!&Z$-!%hG6j=Qj<!86s%j!+h|+p+07JO2SjT!&YF%J!IT9$1wQ!#X:$jC!#F;&!sI+K!sI%!&IO+~p!&Q='j!%^R$!s8'!%+i%!#?5,Y4!#U]+Y5!#@%5X[!#U~,!&Ct-O2Q!t+/Q!t+'!&Ld%!&YY&!+gG$jVQ!&XI'!'OS+wQ!#T6$jF!sx+!sN-S!sx1!&Xn'!&OC$j!$dv$!s8'!vE+!#E?1!1-u$!%}`2S!#QB@S!#FT$!s[5!7zK3!tT/U!tT'W!&Y10!%^-$j!&JU$!s8'!-UO%wQ!#Pp$jI!sx+!sN-W!sN'W!&XF0!+cr$jYQ!&W6'X!#yr&1wQ!#M`7W!uI%!#N@4!uI5!s}-Y!s}'W!&X20!&N]$jZQ!&Vz'ZO!&Vz$!tI6!0pl$!#Mj5!wI0jL!tO+!s}-[!s}'W!&Wv3!9g-'!s5+!&H/%!:;U&j[!sY-M!sY1!s5'!&Ex%!sY&!u36!:Dl$!#LO5!u31N!u3+!tC4]!tC1]!tC+!+dA%!vz'z!%b-/j\Q\M!t^6!0cC$!&%r2]!{6A]!xk%!s[5!xk5!9+t$!%cG&!,HR$W!&Wn0!&MF$j]Q!&V^'`!{6-!tI2!9UJ$!&&~2_!t~A!9UQ$!s[6!t~5!tT-a!|<4!$L|'DO2Sj^O2Sj_Q21Qj!3P_$!tH6a!t}%!&+11a!t}Aa!t}%!s[5!t}5!tM$!te+!sX$E!u$+!&XL'!3&'$j`Q!&W<'dO!&W<$!tL6!0QU$!&,@2c!u%A!?/_%!s[5!u%5!tT-e!tT'W!&Xg0!@O>$jaQ!#Ju'f!#4>,!tI2!0LF$!&-L2!?-g@7!?-g%!s[5!t~5!tT-g!#4m-!sw+k!to&!+xC5!&K\,!sg$!M|w'O2O1Sjb!th1f!so8f!so28!so4!uV6!=0@$!&Y[2g!#^_/c!s^8!v6$!s^5!#Yv,!&1n6!=-&$!s^6!#[;4!#9K%!tL$jd!w,+!v&7g!9'P7g!v&2!9N$A7!8LH%!&[11!8LH@7!8LH%!s[5!#a`>!9O:%!s[5!u|8W!&\A0!78Q$jeQ!#9y'j!#9y'!Mj@%!t?4!?1A$!&6&2!?1>@7!?1>%!s[5!{b5!t[-k!t[+!/KE$W!&\\0!PRY$j!&ZN,l!#:7'l!u4:k!u4%!&7A1k!u4A!?0+%!s[5!u45!t[-m!t[+m!u4+!z&1l!9%67l!z&2n!}w1!&9j6!<ip$!&[p2m!}10h!s^8!uO$!s^5!}1-i!s^8!z3$!s^+g!,4=-O!|}'!t@$ji!v:+!u07!8Q9%!&\F1!8Q9@7!8Q9%!s[5!|7?!9O6%!s[5!#pv5W!&]Y3!<c3$!&]Y2o!w$0j!tD6!?2`%!s^5!w$-!9:{6!<a?$!s^6!#lo6!tH%jk!w0+!tX68!8S>%!8}v080!vS@8!9Nx%!s[5!tU4!vQ481!t?%!8HC081!uq0!&bI58!G[=$!s^6!#jv=!sJ'!wk$!s`5!#Fg0!&cp'!tM8!9N>%!8}E08!9N>3!ug6!:Hs$!8IV183!s`-Sjm!#l\2!sK'!u0$!sa5!{m>83!w#%!s[5!#4E4!tE%!#>w%84!&Xm%jnQ!&X]/8!9LC18!9KU'Sjo!8|a086!8|a68!,Wb1!,{[&!8|a8QjnQjo!#Zj1!t0$f!t[&fZO2SjpQ!8|[/!t3/8!t30Sjq!8|[087!8|[68!9K#189!tt>]QjpQjq!tt7!w5$7!x$%[O2SjrQ!8|R+8!8Wj&Sjs!8|O08!</3$!8|O189!sV&!tR6{QjrQjs!tR<!8X^%\O2Sjt!sz2!xz$Sju!8|F08!8Wi%^O2SjvQ!8P:+8!8Wl&Sjw!tX6\QjtQju!tX<!<-Y$f]O2Sjx!s}2!{l$Sjyf!8|4/8!'QF$f!'pJ$!8N]&8!;|m%!v+7WQjxQjy!tR3!&Lt38!8Zz%!8Rk08!8Zz+SjzO1Sj{!|i,jvQjwO2Sj|O1Sj}!~G%jz!#?_&!th&!s|$_O2Sj~!u%2!t#$QN|Q!s@%!8P]%8!9KZ&!8R_38=!sZ,!u=&!8RMAj{eQ8OQ!tj$Qj|!th2!xB$_O2Sk0!th2o!th'!s@%!th-!s@$!8RD38=!sZ,!th'!8R2@j}!8R2~!8R2l!&NF%2!8R2,!&O#&!8R2,h!s9&!8R2,b!s9&!8R2,d!s9&!8R2,f!s9&!8R2+!+zp&2!8R2,g!s9%3!87A$2p+05i!s9&!,g~$rp+05k!s9&!8R2,m!s9&!8R2+7!8Rk&!8R2+7>!&Os7j@QXT!$`^5XQjB!&cl@j>!#fh$!8R234T3CT!$|`$Ti4U3S!s3&Ui4V3FR!s3%Vi4W4SA!$}0%Wi4X2Z!s2%Xi4Y3CL!s3%Yi4Z4WM!JWO$4Zi4[4MU!s4&[i4\3SL!3Iz$\i4]3WM!s3%]i4^3MU!s3%^i4_3MI!s3%_i4`2m!s2%`OYi4a4HSL!'T_$ai4b2Z!s2%bi4c3C!s?&ci4d4WM!JVk$4di4e4MU!s4&eQ^pQYDQYg!$y,5!#r&2!%NY%!#r/+!#qYU!=cH-YgO2Sk!#~z'k2!saAk1Q!=cHR!t0%3Q21QYg!,y5%!=cH&p!$['3Q8iQYg!#iS$k3!&Ar/!s=&Sk4O2Sk5!#7L/9[!sE,!5^v,Y!+\w&!%ui$!sI+7O2Qk!'xF,Sk8Q9!sF-9!%uO%k5Q21Qk!-Hx&Sk:!sV';Q9f!sV,<!%u1/k!/$&%k!Ba01k=Q9l!s[,!%t2,k!-,=-Sk?Q9p!sN,!@pr,k4QY!F]Y+kA!&2d%!sQ+BeQkBQ:aQk:Qk6Qk8Qk9Qk;Qk<Qk=Qk>Qk?Qk@QkA!t@$!uP%1QYTQ!8Vi-!8UuO!8U+~!z0'NtQ!8Tvdk2!s_+!8SP/!8R{^!8Rq-YgQ!8Rg,k3Q!8RT'!8RGHQ!8R+g!z1%!$rv%!-%EF_O3O6i4f3CB!#4<$fi4g3MU!s3%g!s9%!s2%f}f=!@25$4fi4h3MI3!s3$h!#yTA5i4i3WM!sS%i!sSC!sL$g!#zuA5i4j2E!sx%j!sREk2m!sR%k!tL7!8Mn/4l3t!=dC$4l!sSEm3t!?Y&$4m!sSEn3t!?YJ$4n!sSEo3t!?Yj$4o!sSEp2d!3^/$p!sREq2d!x2%!8TFD4r2d!wV%!8TFD4s2d!#;Z$!8TFD4t2d!wV%!8TFD4u2d2!sR$!8TFD4v2d!3_{$!8TFD4w3t!=iL$4!8TGD4x3t!=ij$4!8THD4y3t!?^S$4!8TIG4;O6i4z3HC!%a:$zi4{3HD!%75${!8Eh+!'==/!8Tc9cO!$\x$QYf!sJ/i4|3C!8]>$4|pB013n!s+$o!s+$mi4}2c!y'%}i4~2c!tf%~i502c!xC$5!t~$3qi512M!wU$5!#E9${Oh!s-$Tf0O1i521ei531nn10212:12Z01021115!s'$!#4f$!-6:$!Qw>%!@+@$P!&oC$3g03eI!s<4O6i543CLHpB2154i552PC!s2$5i562H!s2%6i573CMT!s3$7i583CPV!s3$8i593CHD!s3$9i5:2C!sq%:i5;2CW!s2$;!s^%!sW%!sP%!sJ%!sD%i5<3SP!si%<i5=3HSL!u~$=i5>3jsl!s3$>!x_?2152i5?3WSL!s3$?i5@2T!xV$5@i5A2T!td%Ai5B3S!t}&Bi5C3H!tG&Ci5D3PP!sr%Di5E3P!Jxu$5Ei5F3HSR!s3$Fi5G3W!s3&Gi5H4A_ph!s4$Hi5I4A_sp!s4$Ii5J2PU!s2$Ji5K2I!t\%Ki5L3PS!t%%Li5M3WP1!s3$M!sl'N4A_s!sz%Ni5O2H!sl%Oi5P2I!u>%Pi5Q3H!sl&Qi5R3W!JwA$5R!-9L-!H56%!xZ$p!H6>4Hp!LNCCAp!LF}84!=99%!L>S,!=99$5!=99-!@3_+!LDY%!LF_%mp!LFq'!s[$!LL:-!-9:2p!LEo-!$sY+5!TE'/!H8c3p!H:E+!t%$!sL%!TE$/!L9~%!sJ+h!s3/g!sW%7p!LF#5!$so$p!LG0-!LJJQO!wT$!TE2%5!TE2%5!TE2/ei5S3STB!xC$Si5T3SP!z4%Ti5U3LO!xj%Ui5V3WZ1!|1$Vi5W3WB!s3%W!|>+!8jF9!sL$R!sLHM!sLCi5X3WW!tG%X!}_7!sS1Y3WS!sS%Y!sS=i5Z4A_hb!sN$Zi5[4A_p!s4%[!u+HH!tWE\4A_w!sz%\!sTE]4A_wh!sT$]!sTE^4A_wp!sT$^!sTE_4A_s!tX%_!sTC!sL$N!sLHI!tHE`4A_sw!sT$`!sTEa4A_z!tv%a!sTEb4A_z!vP%b!sTEc4A_z!vP%c!sTEd4A_z!u-%d!sTEe4A_zs!sT$e!z2?f2A!#7O$fi5g4EPBS!sZ$gi5h3EB!#:6$h!z=Ci5i3EH!sS%i!sSEj3EP!sS%j!sSEk3EW!sS%k!ulEl4EWSz!sT$!8uaD5m3ELB!sS$!8uaD5n4EHS!xI%!8ubD5o3EHM!sS$o!sSEp3EH!w=%p!sSEq3EW!t$%q!sSEr3EW!t$%r!sSEs3HBR!sS$s!sSEt3W!sS&t!sS?2!sS$u3HW!sS%ui5v2BU!s2$v!xkEw2I!wg%!#H#'!#NX:!sL$O!u-C!sL$P!srHJ!srHK!srCi5x2W!uf%x!vtEy2IW!sR$y!s~Ez2S!s~%z!s~E{2I!xu%{!s~E|3H!#Hf%|!t#E}3P!sS&}!sSE~3SL!xu%~!sSD603LA!sS$60!sSE14STR!s4$61!sTE23POP!sS$2!sSE33PO!tV%3!sSE43B!{|%64!sSE53BV!sS%5!sSE63L!sS&6!sSE73WR!sS%7!sS?!}S$683DIv!sS$8i693APt!s3$9!s`+!}T;6:3WRb!sS$:!sSE;3BLK!sS$;!sSE<2P!~V$6<!sRE=2HD!sR$=!sRE>2PA!sR$>!sRE?2W!sR%?!sRE@3DB8!sS$@!sSEA2DZ!sR$A!sREB2RG!sR$B!xdEC2TL!sR$C!sRED2!|k&D!sREE2SC!sR$E!sREF2G!uR%F!sREG2SH!sR$G!sREH2S!v~%!#FcD6I2S!s2$6!#D;D6J5PSTRM!sU$!#8@Ci6K2ZS!sR$!#8F=i6L4SA!>RW$6Li6M2R!#3s$Mi6N2R!ui%Ni6O3MT!wJ%Oi6P3LNE!s3$Pi6Q3N!#5~$6Qi6R4CTA!{s%!#6:$Q!s+$Li6S2S!t[%Si6T2F!sX%Ti6U4LOS!tA%Ui6V2ST!s2$Vi6W2MI!s2$Wi6X3SA!~H%Xi6Y1j!s1$Yi6Z2s!s=%Zi6[2nl!s2$[i6\2gh!s2$\i6]1p!s1$]i6^1!tR%^i6_1Y!s1$!#zU$<i6`2p!#3_$`i6a2lo!s2$ai6b3s5r!s3$bi6c3s4!s3%ci6d3ra'!s3$dpB014!#`i$!#aC$!#\8$!#\J$7i6e3s1!s^%!#xZ$~!s?$!wp$4!#]5$2i6f3s1!s3$6fi6g3s1!y/%gi6h2s9!s2$hi6i2s!ys%ii6j2s7!s2$ji6k2s!t=$6ki6l2s!tO$6li6m2s!ta$6mi6n2!1V'$6ni6o2s2!s2$oi6p2!;vL$6pi6q2s!tF%q!tf$!t:$4!tL$4:i6r2t!vl%ri6s2g!s2%si6t2s!s2%ti6u2ra!s2$ui6v2fc!s2$vi6w1F!s1$wi6x1m!s1$xi6y2H!#4h$yi6z1!~r%zo").
Qed.

(** + 0x254 (the level unchanged), as the switch *)
Lemma dp_same_sw : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' s4' s5' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ds_level Y = nl ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4' s5' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x258))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS EL.
  rewrite dp_switch_eq. rewrite (proj2 (Z.eqb_eq _ _) EL).
  eapply evt_mono; [eapply dp_same_srep; [exact SAt | exact MI | exact ST | exact LOSP | exact FR | exact SS] |].
  intros ms' H. eapply ok_post_sub; [exact H | | intros m' X; exact X].
  intros x Hx. unfold dp_W in Hx. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & _ & H4 & _).
  split; [lia | exact I].
Qed.

(** + 0x110 (no flush): the level test, then + 0x254 or + 0x114 *)
Lemma dp_sw110 : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a3 a4 a5 a6 a7 ra' s4r s5r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 64 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegs m AddrU.d_configuration_table [CB 160 cfg_tab_bytes] ->
  0 <= nl <= 9 -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegs (dp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r (Z_to_bv 64 (ds_level Y))
             (Z_to_bv 64 nl) (Z_to_bv 64 st) a3 a4 a5 a6 a7 (Z_to_bv 64 AddrU.d_configuration_table)
             (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s4r s5r s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x110))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS PS0 HS0 CTAB NLR MTR RH RP.
  assert (LVR : 0 <= ds_level Y <= 9).
  { destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
    exact (proj1 (proj2 DIv)). }
  apply dp_sw0; [exact LVR | exact NLR | intros EL | intros NE].
  - eapply dp_same_sw; [exact SAt | exact MI | exact ST | exact LOSP | exact FR | exact SS | exact EL].
  - eapply dp_sw_srep; eassumption.
Qed.

(* ===================================================================== *)
(** ** the model's three paths (DeflateGz.deflateParams_pm), the switch's scalars *)

Lemma zs_call_oc : forall oc z, zstrm_of_cs (cstrm_of_call (mkZCall [] oc z)) = z.
Proof. intros oc z. destruct z. reflexivity. Qed.

(** bad arguments: Z_STREAM_ERROR, the state as the call left it *)
Lemma dpm_bad : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  (nl < 0 \/ 9 < nl \/ st < 0 \/ 4 < st) ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = (set_strm ds (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR).
Proof.
  intros gzh ds zc level st nl CHK Enl BAD. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with true; [reflexivity|].
  symmetry. destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia.
Qed.

(** the switch's scalars: what it keeps, what it sets *)
Lemma sw_eqs : forall s nl st,
  let d := DeflateParams.deflateParams_switch s nl st in
  ds_strm d = ds_strm s /\ ds_status d = ds_status s /\ ds_last_flush d = ds_last_flush s
  /\ ds_block_start d = ds_block_start s /\ ds_bi_valid d = ds_bi_valid s /\ ds_sym_next d = ds_sym_next s
  /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_pending_buf_size d = ds_pending_buf_size s
  /\ ds_match_available d = ds_match_available s /\ ds_strategy d = st /\ ds_gzhead d = ds_gzhead s
  /\ (ds_matches d = 0 \/ ds_matches d = ds_matches s)
  /\ (ds_nice_match d = ds_nice_match s \/ ds_nice_match d = cfg_nice nl).
Proof.
  intros s nl st. cbv zeta. rewrite dp_switch_eq. unfold dp_row.
  destruct (ds_level s =? nl).
  - repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
  - destruct ((ds_level s =? 0) && negb (ds_matches s =? 0));
      [destruct (ds_matches s =? 1); [rewrite slide_hash_eq | unfold clear_hash] |];
      repeat split; first [reflexivity | left; reflexivity | right; reflexivity].
Qed.

(** no flush: the switch on the call's state, Z_OK *)
Lemma dpm_noflush : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  0 <= nl <= 9 -> 0 <= st <= 4 ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func nl) \/ ds_last_flush ds = -2) ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = (DeflateParams.deflateParams_switch (set_strm ds (cstrm_of_call zc)) nl st, zret_of_cs (cstrm_of_call zc) Z_OK).
Proof.
  intros gzh ds zc level st nl CHK Enl NLR STR NF. unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  change (ds_strategy (set_strm ds cs)) with (ds_strategy ds). change (ds_level (set_strm ds cs)) with (ds_level ds).
  change (ds_last_flush (set_strm ds cs)) with (ds_last_flush ds).
  replace ((negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl))
           && negb (ds_last_flush ds =? -2)) with false.
  - cbv beta iota. destruct (sw_eqs (set_strm ds cs) nl st) as (E1 & _). cbv zeta in E1. rewrite E1. reflexivity.
  - symmetry. apply andb_false_iff. destruct NF as [(E1 & E2) | E3].
    + left. apply orb_false_intro; apply negb_false_iff, Z.eqb_eq; [exact E1 | exact E2].
    + right. apply negb_false_iff, Z.eqb_eq. exact E3.
Qed.

(** the flush: deflate(strm, Z_BLOCK), then its error, the buffer test, or the switch *)
Lemma dpm_flush : forall gzh ds zc level st nl, deflateStateCheck ds = false -> nl = (if level =? -1 then 6 else level) ->
  0 <= nl <= 9 -> 0 <= st <= 4 ->
  (st <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl) -> ds_last_flush ds <> -2 ->
  DeflateGz.deflateParams_pm gzh ds zc level st
  = let '(y, zr) := DeflateGz.deflate_gm gzh ds zc Z_BLOCK in
    if zr_rc zr =? Z_STREAM_ERROR then (y, zr)
    else if negb (cs_avail_in (ds_strm y) =? 0) || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)
    then (y, zret_of_cs (ds_strm y) Z_BUF_ERROR)
    else (DeflateParams.deflateParams_switch y nl st, zret_of_cs (ds_strm y) Z_OK).
Proof.
  intros gzh ds zc level st nl CHK Enl NLR STR FL LF. rewrite ZdDeqParamsU.deflate_gm_eq.
  unfold DeflateGz.deflateParams_pm, DeflateGz.deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call zc) as cs eqn:Ecs. clear Ecs.
  replace (deflateStateCheck (set_strm ds cs)) with false by (rewrite <- CHK; reflexivity).
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  change (ds_strategy (set_strm ds cs)) with (ds_strategy ds). change (ds_level (set_strm ds cs)) with (ds_level ds).
  change (ds_last_flush (set_strm ds cs)) with (ds_last_flush ds).
  replace ((negb (st =? ds_strategy ds) || negb (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl))
           && negb (ds_last_flush ds =? -2)) with true.
  2: { symmetry. apply andb_true_intro. split.
       - apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq; exact N.
       - apply negb_true_iff, Z.eqb_neq. exact LF. }
  cbv beta iota.
  destruct (DeflateGz.deflate_core_g gzh (set_strm ds cs) Z_BLOCK) as [y e]. cbn [fst snd zr_rc zret_of_cs].
  destruct (e =? Z_STREAM_ERROR); [reflexivity|].
  destruct (negb (cs_avail_in (ds_strm y) =? 0) || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0));
    [reflexivity|].
  destruct (sw_eqs y nl st) as (E1 & _). cbv zeta in E1. rewrite E1. reflexivity.
Qed.

(** the patch-14x guard's flush test agrees with the code's on the flushing path *)
Lemma pflush_true : forall ds level st nl, nl = (if level =? -1 then 6 else level) -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
  (st <> ds_strategy ds \/ DeflateParams.cfg_func (ds_level ds) <> DeflateParams.cfg_func nl) -> ds_last_flush ds <> -2 ->
  ZArmsD.dslp_params_flush ds level st = true.
Proof.
  intros ds level st nl Enl NLR STR FL LF. unfold ZArmsD.dslp_params_flush. cbv zeta.
  unfold Z_DEFAULT_COMPRESSION, Z_FIXED. rewrite <- Enl.
  rewrite (proj2 (Z.eqb_neq _ _) LF), orb_false_r.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  cbv beta iota. apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq; exact N.
Qed.

(** the switch keeps srep_def's model-side facts *)
Lemma sw_R : forall s nl st, dsk_ranges4 s /\ dsk_legal s /\ dsk_sym s -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
  dsk_ranges4 (DeflateParams.deflateParams_switch s nl st) /\ dsk_legal (DeflateParams.deflateParams_switch s nl st)
  /\ dsk_sym (DeflateParams.deflateParams_switch s nl st).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsU ()) [] "#&#Cp%1p%2p%3p%4p%5p'2g007Ug002CS10Q10g00RmS11g03fdS12f2O1Q!s5$h;S13f2O1g03iPS14f2O1O2O2Q11Q12f3!sO$Q13!s0%4f3O1!sC$g00A?S15g00SHS16f3O2S17Q15f3g00A[S18g005XS19g003bS1:Q1:g004GS1;O1O1S1<!s,%=!t?+!sf%Q18Q1<O1S1>!tY,g01<3S1?f6f5f4O3S1@!tj'Q!s1%4!s-$O2O2pB1000!s+%f0Q12f5!sR&1Q15g03jcS1Ag00_SS1B!t=$:Q!tc'C!s6$9!s%-!s?$!sC%DO1S1EO2S1FO1S1Gg03k@S1Hf6O1O2g00WYS1IQ!s7%Q1F!u6+1Q15Q!sV$lbS1J!sV%Q1IQ!s2%!sQ9nFS1K!sQ-K!sQ3!sN&ojS1L!sN-L!sN-!sR+3f7!x1%7!x1&!se$6f7O2S1MQ15f7Q!wQ-!s8'!wI-Q1?f:f9f8O3S1N!wD,N!wD&N!wD5!wJ,!t|&Q1Hf8!tw+!s2$!ur6Q1Jf9!v@-9!sL:K!sL-K!sL3!sI%L!sI-L!sI-!tA7:!tA-:!tA<!sL,K!sL3!tA'!sI,L!sI-!sK&3f;!wO%;!wO1;O2S1OQ15f;!wO/!s8'!wO2>f=f<O3S1P!wO,P!wO&P!wOHJf<!uf-<!uf<=!uf-=!uf9!sI,L!sI-!sq5>!sq->!sq9!sI,L!sI33f?!vW%?!vW1?O2S1QQ15f?!vW/!s8'!vW2BfAf@O3S1R!vW,R!vW&R!vWHKf@!u>-@!u>9A!u>-A!u>3B!u>%B!u>+3fC!s9%CO!vP+6fCO2S1SQ15fC!uO/!s8'!uO2FfEfDO3S1T!uO,T!uO&TO!#5o73fE!sR$g00T?S1Ug028OS1Vg041SS1WfFO1g030WS1XO3!x<-6g00V8S1YfF!u:%5Q!s2%Q1C!xg0g00@a!#6]-ZQ1J!s[-!s2$!#6p&!sL'O1S1[!vp/AQ1BQ!#7@+D!sI%\O2S1]O1S1^g0436S1_!t$%g00H`S1`Q1UQ10g044[S1a!uC%46;S1bO3Q!sE'Q!s@+7\S1c!s@89=S1d!s@8:_S1e!s@8<@S1fO3!s=3=dS1gO3!|-%!uZ%Ig01D>S1hfG!v&&:!#;F%iO1S1j!w~'!sV'4!sN%!y<'GO2S1kQ15fG!y</!s8'!y<2JfIfHO3S1l!y<,l!y<&l!{e?UQ1VQ1WfHO1Q!x|3Q1YfI!xw-I!xw5Q!xh%!sL,!s2$Q!xV1^Q1_!sI'!vo-!sO$!wz3!s;$c!s;7d!s;7e!s;7!wf0!s8$!wa3Q1hfJO1Q!wL5!ut1J!ut-J!ut<!sL,!s2$!ut7J!ut4J!ut7J!ut7J!ut7J!ut7J!ut4J!ut;K!ut4Q14!s<%!z@'KO2S1mQ15fK!z@/!s8'!z@2NfMfLO3S1nO!z@+!s1$4!s-$O!#7#A!w5$L!w5-L!w5<M!w5-M!w59M!w54M!w57M!w57M!w57M!w57M!w54M!w5;N!w56!uL1N!uL-N!uL9N!uL4N!uL7N!uL7N!uL7N!uL7N!uL4N!uL;O!uL2Q14!s:%!yY'OO2S1oQ15fO!yY/!s8'!yY2RfQfPO3S1pO!yY+!s1$4!s-$!yYC!ve$P!ve-P!ve9Q!ve4Q!ve7Q!ve7Q!ve7Q!ve7Q!ve4Q!ve;R!ve4!t|-R!t|4R!t|7R!t|7R!t|7R!t|7R!t|4R!t|;S!t|0Q14!s8%!xa'SO2S1qQ15fS!xa/!s8'!xa2VfUfTO3S1rO!xa+!s1$4!s-$!xa=!v='T!v=4U!v=7U!v=7U!v=7U!v=7U!v=4U!v=;V!v=4V!v=-g04?ES1sfW!zf&g00?ZS1tg01b\S1ufWO1Q!sF'g01JFS1v!sT'!w&'WO2S1wQ15fW!w&/!s8'!w&2ZfYfXO3S1x!w&,x!w&&xO!#Dp7!#77$sfY!|\+tQ1ufZ!tj%Z!s<%v!s/'!te'ZO2S1yQ15fZ!te/!s8'!te$g04@gf]f\f[O!#?S$Ug04B<S1zg04CZS1{Q1?!sG'S1|O1Q1{f]O1!sU'!wG%Q!s@%a!s@4J!s@&J!s@4_!s@&_!s@4h!s@&h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$!v2,!#Z}$aGS1}!sZ&}!sZ-!zX+Y!sC$S1~Q16!z\,~Q1Y!sT%!|%0K!sS%20Q1K!ss'!s@$20g04E8S21f\!s\%!s$;!tk'zQ!wm%^f]f\O3S22!wm%^!wm4!s@%a!s@4J!s@&J!s@4_!s@&_!s@4h!s@&h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$f\!s;0}!sU&}!sU-!wh-22O1S23!wh/23Q1Y!sT%!wh2!sS%4Q1K!ss'!sW%4Q21!xA'!wa>!~N$_f^f]O3S2!#^]&3Q!s1%4!s-$O2O2!#Ip%!x5'`f_f^O3!x2%`!x241?faf`f_O3S26!x=%a!x=5!s@$J!s@4_!s@&_!s@4h!s@&h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$f_!x=3!sU$}!sU-!x=/6O1S27!x=07Q1Y!sT%!x=3!sS$8Q1K!ss'!sW%8Q21!w/%!x=@!wG-bfaf`O3S29!wG%b!wG5!s@$J!s@4_!s@&_!s@4h!s@&h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$f`!wG3!sU$}!sU-!wG/9O1S2:!wG0:Q1Y!sT%!wG3!sS$;Q1K!ss'!sW%;Q21!wx'!wE<!|\$cfbfaO3S2<O!|\+!s1$4!s-$O!|\,!wq'dfcfb!|\%afd!wn41?fefdfcO3S2=!wy%e!wy5!s@$_!s@4h!s@&h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fc!wy3!sU$}!sU-!wy/=O1S2>!wy0>Q1Y!sT%!wy3!sS$?Q1K!ss'!sW%?Q21!vm%!wy>!w'-ffefdO3S2@!w'%f!w'5!s@$_!s@4h!s@&h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fd!w'3!sU$}!sU-!w'/@O1S2A!w'0AQ1Y!sT%!w'3!sS$BQ1K!ss'!sW%BQ21!w\'!w%:!{|$gfffeO3S2!#c`&3Q!s1%4!s-$O!{|0!wU$hfgff!{|%Jfh!wR41?fifhfgO3S2D!w]%i!w]5!s@$h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fg!w]3!sU$}!sU-!w]/DO1S2E!w]0EQ1Y!sT%!w]3!sS$FQ1K!ss'!sW%FQ21!vS%O!{`A!vg$jfifhO3S2G!vg%j!vg5!s@$h!s@4s!s@&s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fh!vg3!sU$}!sU-!vg/GO1S2H!vg0HQ1Y!sT%!vg3!sS$IQ1K!ss'!sW%IQ21!w@'O!{D<kfjfiO3S2JO!{D+!s1$4!s-$O!{D0!w9$lfkfj!{D%_fl!w641?fmflfkO3S2K!wA%m!wA5!s@$s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fk!wA3!sU$}!sU-!wA/KO1S2L!wA0LQ1Y!sT%!wA3!sS$MQ1K!ss'!sW%MQ21!v9%O!{$?!vK$nfmflO3S2N!vK%n!vK5!s@$s!s@4u!s@&u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fl!vK3!sU$}!sU-!vK/NO1S2O!vK0OQ1Y!sT%!vK3!sS$PQ1K!ss'!sW%PQ21!v|'!zd;ofnfmO3S2Q!zd,Q!zd&Q!zd3!vu$pfofn!zd%hfp!vr41?fqfpfoO3S2R!v}%q!v}5!s@$u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fo!v}3!sU$}!sU-!v}/RO1S2S!v}0SQ1Y!sT%!v}3!sS$TQ1K!ss'!sW%TQ21!uw%!zH>!v/$rfqfpO3S2U!v/%r!v/5!s@$u!s@4v!s@&v!s@4L!s@&L!s@4H!s@$fp!v/3!sU$}!sU-!v//UO1S2V!v/0VQ1Y!sT%!v/3!sS$WQ1K!ss'!sW%WQ21!v`'!z+9sfrfqO3S2X!z+,X!z+&X!z+3!vY$tfsfr!z+%sft!vV41?fuftfsO3S2Y!va%u!va5!s@$v!s@4L!s@&L!s@4H!s@$fs!va3!sU$}!sU-!va/YO1S2Z!va0ZQ1Y!sT%!va3!sS$[Q1K!ss'!sW%[Q21!u]%!yh<!uk$vfuftO3S2\!uk%v!uk5!s@$v!s@4L!s@&L!s@4H!s@$ft!uk3!sU$}!sU-!uk/\O1S2]!uk0]Q1Y!sT%!uk3!sS$^Q1K!ss'!sW%^Q21!vD'!yL7wfvfuO3S2_!yL,_!yL&_!yL3!v=$xfwfv!yL%ufx!v:41?fyfxfwO3S2`!vE%y!vE5!s@$L!s@4H!s@$fw!vE3!sU$}!sU-!vE/`O1S2a!vE0aQ1Y!sT%!vE3!sS$bQ1K!ss'!sW%bQ21!uC%!y0:!uO$zfyfxO3S2c!uO%z!uO5!s@$L!s@4H!s@$fx!uO3!sU$}!sU-!uO/cO1S2d!uO0dQ1Y!sT%!uO3!sS$eQ1K!ss'!sW%eQ21!v$'!xl5{fzfyO3S2f!xl,f!xl&f!xl3!uy$|f{fz!xl%vf|!uv41?f}f|f{O3S2g!v%%}!v%5gO1f{!v%3!sU$}!sU-!v%/gO1S2h!v%0hQ1Y!sT%!v%3!sS$iQ1K!ss'!sW%iQ21!u%%!xP8!u3$~f}f|O3S2j!u3%~!u35jO1f|!u33!sU$}!sU-!u3/jO1S2k!u30kQ1Y!sT%!u33!sS$lQ1K!ss'!sW%lQ21!ud'!x42p+01@f~f}O3S2m!x7,m!x7&m!x73L!s[&A!s`&!x=%L!s9$!uf4!sQ%B!sV,O3S2nO1!s2&!u}1n!u}$!sW$!v$8nO1S2o!v$0oQ1Y!sW+!v'3!sV$pQ1K!sy-!s]%pQ21!u#+!x<6!u/'C!u4,O3S2q!u/%A!u/3q!u/+C!u/8qO1S2r!u/0r!u/&C!u/7!sV$s!u/&C!u//s!u/&B!u/,!x80D!u+,O3S2t!x>,t!x>&t!x>3!ub'E!sf,O3!u_%C!u_2!sO%F!sT,O3S2u!us+F!us8uO1S2v!us0v!us&F!us7!sV$w!us&F!us/w!us&E!us2!tm1G!tr,O3S2x!tm+G!tm8xO1S2y!tm0y!tm&G!tm7!sV$z!tm&G!tm/z!tm&!uL&!w`2H!tj,O3S2{!w`,{!w`&{!w`3!uH'I!sf,!|{%!uE$I!uE7!sW%J!s\,O3S2|O1S2}!uY0}!uY&J!uY7!sV$~!uY&J!uY/~!uY&I!uY0!tN4K!tS,O3S30O1S31!tN/31!tN&K!tN6!sV%2!tN&K!tN-32!tN&!u,+!w#-L!tH,O3S3!$Q{'Q!s1%4!s-$!w#'!u%4M!si,O3O1S34!t~04!t~&M!t~6!sg%N!sl,!sg%5!u7&N!u7/5!u7&!sn&g04FR!sK$fb!uE&!$#0+H1S36!sh'2Q1IQ!s5+!$AP,:Q1iO1S37O1S38O2S39!w_+!sr,IKS3:!sr1!s5'Q!sW5!ts&!sR+!s5+!sR/!t$&JeS3;!t$1;!sT1!}`-!t-'!u?%O!uN1O!tZ9!tw%O!u-1O!u-?O!u-1O!u-5!tr&O!u%1O!u%0!ys0Qp+01P!sK%3S3!#mC+!s1%4!s-$!ys'!u\1Q!u\1Q!u\?R!u\1R!u\?R!u\1R!u\<R!u\1R!u\5!tS1S!tS1S!tS?S!tS1S!tS<S!tS1!sO,!w/2Up+01T!sI%3S3=!w/,=!w/&=!w/6!tw$U!u-1U!u-?V!u-1V!u-<V!u-1V!u-3!s}1W!s}1W!s}<W!s}1!sO2!v''Yp+01X!sG%3S3>!v',>!v'&>!v'5!tI%Y!tX1Y!tX<Z!tX1Z!sO+g01nVS3?Q10Q1ap+01\O1!s3$1!up-G!#?#+]!sJ$p+01[O3S3@O1S3A!t&&A!$Ri%S3B!sc1JQ!sO%C!sO&C!$W68!sL&DO2S3E!sO$D!sO$S3!s'$G!sR-L!sR&H!sx&H!$W?'S3I!t%/UQ1Vg02h`S3Jg04L@S3KQ!s%4g02dmS3Lf0Q1bO2Q!s0%c!so$!s2%d!s2-e!s2-f!s2-g!s2+g04L]S3M!s7/N>S3N!tr$!$M|7!uG&OO2S3PQ15Q3OQ1CO2S3QO2S3R!sU-ZQ!vh%5!vh$!$@k3!sp$O2S3S!#:`'!uN%3!s60c!s62d!s62e!s62!$;A'!ua%!#M8/I!#b{$p+01^!y<,O3S3TO!$;Q$S3U!$Fv+!u$/6Q1s!ur&VO!$9^+!s9&WQ!s<%v!s6&XO!xQ$YO2O2i201zpB0120Q!{$&J!{$4!zI1f0O2S3ZQ1If0!yq&[O2S3\Q!yL5Q3JQ!yB7Q3L!|9&]O1!yE'!s8/!yM'!s:/d!s:6e!s:6f!s:6g!s:5!yp+!s:/!ys/S3]!ut$!yM0!ut%^Q15f0!yN$S3_!uj%!yA-!uR13!s>8c!s>:d!s>:e!s>:!$B+-!ue-!yq-S3`Q!yP'S3a!s='Q!xp%!xk1_!xkB!y5&]!#5b&!s5+!#4e'b!xu&S3c!sh'!ve6!sn15!sn/!}B$S3d!sR'^f0O2Q!u-Bh!u-1!tJ8!sy-!u_&!tM$S3eQ3`Q1If!$Wn4!t<:s!t<L!t&'!tp&^O!t27S3f!th'6!yv%g!}z&3W!us%X!sQ'!tV1u!tV7!ss-!tx&!u]&h!s{%f0!s=/!t&<v!t&=!sp'!tO&!w|$!t7/if0!sz9L!yt:3b!s+$GQ3\!w<&!t:23i!t_&!t0$!vR%j!t+1p+01Z!t#-\!t#0!z~,Lp!z~0!s5'!#;B'!tM$!t',g01o4S3kQ!{k-!t9$O2S3lQ!#PK$Z!#5^%mO2S3nQ!|>5\!v7%o!|A,\!tA&S3pO2S3q!s[1!#MB&!#>c$!t>%3S3rO1S3sO2S3tQ1IQ3s!si&uO2S3v!u[3!tC&w!u^,!tC,xO2S3yO2S3zO2S3{!#7]R!sp$!#7]/!s8$!#7]1!s:$d!s:6e!s:6f!s:6g!s:5!#7]2\!#7]4|!vk-!#>U$!vW$}O2S3~!ye$}!#>U$40O2S41!sU-Z!ww04!#4J,!t^$[O2S43O2S44!sX'^!#63+O2S45!#7K2!vH&3!s>8c!s>:d!s>:e!s>:!#8S2!v[&!#?F3p!{S'!#42'S46O2S47O2S48O2S49O2S4:!v]-s!uT-;!~W0!t4$!sE,!#3:+O2S4<O2S4=O2Q3kQ3nQ3{!s/$lQ3mg02;KS4>Q1CQ1\O2S4?!tl$6!w[&@!tH'\!u,&6Q1]!t~,A!s/'B!sN'!s\$Cg02<3S4Dg02<OS4E!t,%f1O3pB0000i212Ha!~4$1S4FQ4CQ4D!si']!$Tj,!sF$GQ!to&EO2S4HQ!td,E!td,F!td,I!s/'J!t#&!tO&E!tO,!tI'K!tI1F!tI3L!tI&3!wV$M!tI,38!tI+39!tI,N!s/'O!tI038!tI5P!tI0!sk,!tI'Qf1g0285S4Rg02BLg02C2!w&'O2Q4@eS4SO1S4TQ4Nf4Q!s3%UQ4If7!s3&VQ4Ap-!%0#%H@S4Wg0206S4XO1g00:JS4YQ!s3%2CSQ10f!yF$Zg021@S4[Q10!sB$D1S4\g022BS4]!s;'2mS4^g023LS4_Q4_g023lS4`g02DUS4aQ!sQ&Q4^Q!sG$Q!sB$1^S4b!sB:4LS4c!t|$257S4d!|T$!{{$eg02E9S4fg02E`!s>$;O2S4gO4g026AS4hO7S4ig02FC!t+7f3O6S4jO7S4kg01A0S4lQ4_O1Q!t\9Q!tW&4Oa!t_%V7S4mQ10Q!te&!{P$ng003DS4o!$x9$3S4pO2Q4fQ4gO4Q!tb%qO8g026!v--`O2S4rg027Cf0f2Q4R!#O<$8oS4sO2!#8G$g029Of0f!xZ$sO3dg02:;!v0%f1O3O4S4ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zB$5i264__p!s4%6S4u!yA%Q11Q3g!xx%v!#:d$!s3%w!z_-5!s+$6S4xf0Q15p+01dQ1>O2!s0$fxO3i277__arith!tK$7i287__sat17!s7$8i29!s7&5!s7$9i2:!s7&3!s7$:i2;!s7&2!s7$;!s='<!s=&4!s7$<!se'=!s=&6!s7$=!t5%Q4?Q4BQ4FQ4GQ4HQ4JQ4KQ4LQ4MQ4OQ4PQ4QQ!|S$Q!|L$Q!|E-Q4W!|-$Q!|6&Q4ZQ!{}&Q4\!yN9!{_8Q4j!z#@Q4g!yM$!yr%>O2!yU&O7Q!zfGQ4gg025ZS4yQ4p!z9+zO8Q4rQ4!xm%!vb%!vy%4!xq%!xi%!xf+f1!#Mc%!$eE%If!#@3%4{!xj5f!$e'%!x`$!xg-!x\%!wB%!w_%!w|%!x0/!w}/!wr/O4Q3kQ3qQ3z!s/$oQ3p!x-~!x-OqQ4j!wT/q!vzIS4|!|e-Zf1O2Q!|X9}f0!#Ej+fO!w@%!s5,p+01Y!v|a!{p~!{pRz!vh/!zdJS4~!zg/3[O2Q!zV7S5!$l^&G!v\,!vhr!zf&vQ3y!s/$tQ3u!#D<+3!#{M&\O1O3S51!s>,!#c`$[!s>%2Q3Ef=!sC'D!s[&]!sC%3!#Nh&!s;$^O1!sK$Z!#Ly$S54!x;YQ4|Q!z$+!t$$h!z$+!s5'p!#f:$!v>_Q1KQ3TO1S55f0O6i2>1E!u0$>f0O!v,+D!v,&!vE&6!uh&!s;%]O1Q!u\]uQ!#:8$!#gr&g!#gI%!s5,f=!uYb!uQ%!uL,n20010!s#$211000!s'$Q1`Q51Q52Q3Ff=Q!xE:[!xE'7!ug[~Q!{]/!x9'!xEs!uj3Q!w{77!#<`~!#<`pyQ!#CZ%nQ4oQ37O1O3!#<h5!#<6VIf0!#n|&!#<+>!zO,!z[~!z[;!#4u%wQ3x!#3UeLp!#:W/!s5'p+01T!#:W~!#:W:!{{3!t_'!tkrO4!s$%Q3kQ4:Q4=!vr$|Q49p+01C!s=$1Q48!s=$~Q4!$'P,3!$-_$S58!s7-Yp!#5i+9Q3Pf>!sC'!$T/$S5:!#3J&6!s=$g!#3C&;!|K3g020bS5<!{i&!|U'!{|@eQ4fQ4e!{l&!{];!#S8&6O2f0!v\%Q1Y!#8B%=!#3'1!u5,Yp!#;#+>!u<'Y!#5`&5;!xW1!xK/!xc/T!xQ$U!x]$!#3@`k!~B,i!~BP!#M0%6f1!#Tf/!~;1Y!#6x%Q1CO2!s5,p!$1#$!vT%!yZ%!yl-!~>J=!#9sK8Q59Q3Qf>Q!yO2!#Ia$CO2S5?!yY'@!vd4!yTWn!yTC4C!yL+!yD4!y/7@!y/~!y/8!#O'_!uu'S5A!#9<,5A!#9<T5?O2Q15f!yY%!#9<=!ys+!z#~!z#>!#5T%4Q47!s/$2Q43!wy~!wyO!wv@!#Su$Z!#ZR25B!#OS05B!x%RQ3^f!#vM&Z!#3&?!#OT+[!#Kj2E!#;{n!|A~!|Ag!wO%[!#XF'S5C!wF/C!|IU!#~J$!|I$[!wF>Z!#P2<E!#P2f45Q46fvfu!#>e/;Q4<fqfp!s9&1HQ3rO1fFO6Q1L!s2%JO6Q1v!s2%NO6Q1u!s2%RO!$,9$rO1fVO6Q1h!s2%ZO6Q1_!s2%^O6Q1J!s2%bO6Q1a!s2%fO6Q11Q12!s5$!s1$3!s1&4!s-$O2O2ei2?3_H!#aM$?i2@2CN!s2$@f1f0O2!~`-12!s/&i2A1H!sK$Ai2B3_H!#i]$B!sX+1!sX3!sS'C2_!s_%C!sR?212A!u0&!#w4$Op!$EU'O3S5D!uD+!s1%4!s-$!uD&D3E13!t2$Di2E3E1!#yF$E!uE=!tk'F3E1!u~%F!sSEG3E1!s3%G!umEH2E9!s2$H!sREI2E8!s2$I!sREJ2E7!s2$J!sREK2E!#8#$K!sREL2E!|r%L!sREM2E!}L%M!sREN2E!wa%N!sREO2E!x$%O!sREP2E!x#%P!sR=i2Q1a!yr$Qi2R3STR!sX$Ri2S3NL!s3%Si2T2Y!tE%Ti2U2Y!s}%U!x~EV2L!xQ%Vi2W2L!x1%W!t]21!s^5X2L!v1%X!sREY2L!tj%Y!sREZ2L!u2%Z!sRC!uRE[2R!x}%[i2\2R!t~%\!s^2!tR6]2R!t~%]!t~E^2R!t~%^!t~e_2st!s2$_i2`2nl!s2$`i2a1s!s1$ao").
Qed.

(* ===================================================================== *)
(** ** the twin side: srep_def from srep_at of a twin *)

Lemma deqs_set_strm : forall X Y c, DEQs X Y -> DEQs (set_strm X c) (set_strm Y c).
Proof.
  intros X Y c DQ. pose proof DQ as (DR & _).
  apply (DEQs_by X Y (set_strm X c) (set_strm Y c) DQ); [apply set_strm_relh; exact DR | reflexivity | reflexivity |].
  (* r16: deq_gze; set_strm keeps status and gzindex *)
  pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ0). apply (deq_gze_keep _ _ _ _ GZ0); destruct X, Y; reflexivity.
Qed.

Lemma R4_strm : forall X c, dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X ->
  dsk_ranges4 (set_strm X c) /\ dsk_legal (set_strm X c) /\ dsk_sym (set_strm X c).
Proof. intros X c H. exact H. Qed.

Lemma shape0 : forall (m : mem) L HA pv z X Y S p gh, DEQs X Y -> srep_at m L HA pv z Y S p gh -> ZdDeqParamsU.dshape0 X.
Proof.
  intros m L HA pv z X Y S p gh DQ SAt.
  destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL & _ & DZ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
  destruct (ZdDeqResetU.shape_twin X Y (proj1 DQ) DZ TL (ex_intro _ S (ex_intro _ p DIv))) as (Lh & Lp & Wp & Hs & Ss & _).
  exact (conj Lh (conj Lp (conj Wp (conj Hs Ss)))).
Qed.

Lemma srep_def_tw : forall (m : mem) L HA pv zz X Y S p gh, DEQs X Y -> dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X ->
  ZdRdiDefU.dsk_rdi X zz -> srep_at m L HA pv zz Y S p gh -> srep_def m L HA pv zz X.
Proof.
  intros m L HA pv zz X Y S p gh DQ (R1 & R2 & R3) RD SAt. exists Y. split; [exact DQ|].
  split; [exists S, p, gh; exact SAt|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3 | exact RD].
Qed.

(** r17: driver patch D2 said no: a strategy or func-class change without a flush meets an empty window *)
Lemma d2_window : forall ds level st, ZArmsD.dslp_params_d2 ds level st = false ->
  0 <= (if level =? -1 then 6 else level) <= 9 -> 0 <= st <= 4 ->
  ((st = ds_strategy ds /\ DeflateParams.cfg_func (ds_level ds) = DeflateParams.cfg_func (if level =? -1 then 6 else level))
   \/ ds_last_flush ds = -2) ->
  (negb (st =? ds_strategy ds)
   || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
  ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0.
Proof.
  intros ds level st D2 NLR STR NF CH.
  set (nl := if level =? -1 then 6 else level) in *.
  assert (CF : forall l, ZArmsD.dslp_func_class l = DeflateParams.cfg_func l) by reflexivity.
  unfold ZArmsD.dslp_params_d2 in D2. unfold Z_DEFAULT_COMPRESSION, Z_FIXED in D2. fold nl in D2. rewrite !CF in D2.
  replace ((nl <? 0) || (9 <? nl) || (st <? 0) || (4 <? st)) with false in D2
    by (symmetry; destruct (Z.ltb_spec nl 0), (Z.ltb_spec 9 nl), (Z.ltb_spec st 0), (Z.ltb_spec 4 st); try reflexivity; lia).
  cbn [orb] in D2.
  destruct NF as [(E1 & E2) | LF].
  - exfalso. rewrite E1, E2, !Z.eqb_refl in CH. discriminate CH.
  - rewrite LF in D2. cbn [Z.eqb negb] in D2.
    replace ((st =? ds_strategy ds) && (DeflateParams.cfg_func (ds_level ds) =? DeflateParams.cfg_func nl)) with false in D2.
    + apply orb_false_iff in D2 as [A B]. apply negb_false_iff, Z.eqb_eq in A. apply negb_false_iff, Z.eqb_eq in B.
      split; [exact A | exact B].
    + symmetry. apply andb_false_iff. apply orb_true_iff in CH as [C|C]; apply negb_true_iff in C; [left; exact C|].
      right. rewrite Z.eqb_sym. exact C.
Qed.

(** r17g: HZ1, DEQs' HZ without its prev_agree half.
    s2b            (the flip: DEQs' second conjunct is ZdHzNewU.HZ14; the     's              , way (B)): the
    level-0 hash on one state is ZdHzPswU.HZ1v (through the pending slide), and the switch's RDI row is
    ZdHzPswU.RDI_PARAMS_SWITCH14, which ZdHzPswU.rdi_params_switch14 PROVES (the closing texts discharge it) *)
Lemma hz1_of_deqs : forall X Y, DEQs X Y -> ZdHzPswU.HZ1v X.
Proof. intros X Y (_ & HZ & _). exact (ZdHzPswU.hz1v_of_hz14 X Y HZ). Qed.

(** the switch row's level-0 premise (ZdDeqParamsU.switch_deqs, the flip): leaving level 0 changes the compress
    function, so the call's own guard gives lookahead = 0; no new premise reaches a statement *)
Lemma sw_look0 : forall X nl st,
  ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
     ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
  ds_level X = 0 -> ds_level X <> nl -> ds_lookahead X = 0.
Proof.
  intros X nl st CC L0 NE.
  refine (proj1 (proj2 (CC _))). apply orb_true_iff. right. apply negb_true_iff, Z.eqb_neq.
  rewrite L0 in NE |- *. change (DeflateParams.cfg_func 0) with 0. unfold DeflateParams.cfg_func.
  destruct (Z.eqb_spec nl 0) as [E|E]; [congruence|]. destruct (nl <=? 3); discriminate.
Qed.

Section Sw.
  (* r17: deflateParams' switch keeps the RDI text (            's row of its own, outside rdi_apisU) *)
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.

  Lemma srep_def_sw : forall (m : mem) L HA pv zz X Y S p gh nl st,
    DEQs X Y -> ZdDeqParamsU.dshape0 X -> dsk_ranges4 X /\ dsk_legal X /\ dsk_sym X -> 0 <= nl <= 9 -> 0 <= st <= 4 ->
    ZdRdiDefU.dsk_rdi X zz ->
    ((negb (st =? ds_strategy X) || negb (DeflateParams.cfg_func nl =? DeflateParams.cfg_func (ds_level X))) = true ->
       ds_strstart X = ds_block_start X /\ ds_lookahead X = 0 /\ (nl = 0 -> ds_sym_next X = 0)) ->
    srep_at m L HA pv zz (DeflateParams.deflateParams_switch Y nl st) S p gh ->
    srep_def m L HA pv zz (DeflateParams.deflateParams_switch X nl st).
  Proof.
    intros m L HA pv zz X Y S p gh nl st DQ SH R NLR STR RD CC SAt.
    exact (srep_def_tw m L HA pv zz _ _ S p gh (ZdDeqParamsU.switch_deqs X Y nl st DQ SH (sw_look0 X nl st CC))
             (sw_R X nl st R NLR STR)
             (RDI_PSW X zz nl st R RD (hz1_of_deqs X Y DQ) NLR STR CC) SAt).
  Qed.
End Sw.

(** the state struct's address is its block's (dsk_blocks' grant), so two representations of states with the same
    blocks agree on it *)
Lemma grant_same : forall hdr L b p1 p2 n1 n2, grant_at_hz hdr L b p1 n1 -> grant_at_hz hdr L b p2 n2 -> p1 = p2.
Proof. intros hdr L b p1 p2 n1 n2 (b1 & E1 & P1 & _) (b2 & E2 & P2 & _). rewrite E1 in E2. injection E2 as <-. lia. Qed.

(* ===================================================================== *)
(** ** the z_stream's cursors and the output buffer across the switch's stores *)

Lemma bytes_at_pt : forall W (m m' : mem) A bs, bytes_at psegs m A bs -> munch W m m' ->
  (forall x, A <= x < A + Z.of_nat (length bs) -> outside W x) -> bytes_at psegs m' A bs.
Proof.
  intros W m m' A bs (Ha & Hl & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite Hm.
  - apply H. exact Hi.
  - rewrite wa_unsigned by lia. apply Hd. lia.
Qed.

(** rw_cells_transport, pointwise (an empty range needs no apartness) *)
Lemma rw_cells_pt : forall W (m m' : mem) A cs, rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside W x) -> rw_cells psegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hmono Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_pt; [exact Hb | exact Hm |]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_transport; eauto.
Qed.

(** the switch's stores lie in the state's blocks *)
Lemma blk_pts : forall L Y S p a, dsk_blocks L Y S p ->
  (S <= a < S + 5968 \/ DSLayout.p_head p <= a < DSLayout.p_head p + 2 * arr_len (ds_head Y)
   \/ DSLayout.p_prev p <= a < DSLayout.p_prev p + 2 * arr_len (ds_prev Y)) ->
  LibRepP.fp_blks L (LibInvD.def_blks Y) a.
Proof.
  intros L Y S p a ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                    & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _) Ha.
  unfold LibRepP.fp_blks, LibInvD.def_blks. rewrite EW, EP, EH, EB. cbn [LibInvD.oblk app].
  unfold HookU.HOOK_HDR, DS6u.ds6u_SIZE in *.
  destruct Ha as [Ha|[Ha|Ha]].
  - exists (ds_self_blk Y), bs. split; [left; reflexivity|]. split; [exact LS | lia].
  - exists ih, bh. split; [right; right; right; left; reflexivity|]. split; [exact LH | lia].
  - exists ip, bp. split; [right; right; left; reflexivity|]. split; [exact LP | lia].
Qed.

Lemma sw_bufs : forall L HA (m3 m' : mem) pv zz Yt S p gh X outp oc no ao cs,
  srep_at m3 L HA pv zz Yt S p gh -> munch (dp_W S p Yt) m3 m' -> wmono psegs m3 m' ->
  LibInvD.def_blks Yt = LibInvD.def_blks X ->
  (forall a, outp <= a < outp + oc -> ~ LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  Z.of_nat (cells_size cs) = oc ->
  ZdStmt2DU.zs_cursors m3 pv 0 0 no ao -> rw_cells psegs m3 outp cs ->
  ZdStmt2DU.zs_cursors m' pv 0 0 no ao /\ rw_cells psegs m' outp cs.
Proof.
  intros L HA m3 m' pv zz Yt S p gh X outp oc no ao cs SAt MU WM DB OBA SZ (C1 & C2 & C3 & C4) OB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPL & EHL & _).
  pose proof (dsk_apart_all pv S p Yt APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & A_zp & A_zh & _).
  unfold DS6u.ds6u_SIZE in *. rewrite EHL in A_zh. rewrite EPL in A_zp.
  assert (DZW : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from (dp_W S p Yt) (pv + o) n).
  { intros o n Ho Hn. unfold dp_W. cbn [disjoint_from]. clear - A_zs A_zp A_zh Ho Hn. repeat split; lia. }
  split; [unfold ZdStmt2DU.zs_cursors; split; [|split; [|split]] |].
  - eapply rw_cells_transport; [exact C1 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_transport; [exact C2 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_transport; [exact C3 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_transport; [exact C4 | exact MU | exact WM | simpl_sizes; apply DZW; lia].
  - eapply rw_cells_pt; [exact OB | exact MU | exact WM |]. rewrite SZ. intros x Hx.
    pose proof (OBA x Hx) as NB. rewrite <- DB in NB.
    unfold dp_W. cbn [outside]. rewrite <- EHL, <- EPL.
    repeat split; intros Hin; apply NB; apply (blk_pts L Yt S p x BLK); lia.
Qed.

(** the normalised twin keeps prev's length; the twin's head is u16 where the model's is (DREL's head agreement) *)
Lemma twin16_len : forall X, arr_len (ds_prev (twin16 X)) = arr_len (ds_prev X).
Proof. intros X. unfold twin16, norm16. cbn [ds_prev set_prev]. apply arr_len_init. Qed.

Lemma head16 : forall X Y, DEQs X Y -> forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536.
Proof.
  intros X Y DQ i Hi. pose proof DQ as (DR & _ & _ & _ & _ & (_ & _ & DCH) & _).
  assert (EH : ds_hash_size Y = ds_hash_size X) by ZdTwinU.deq_eq DQ. rewrite EH in Hi.
  destruct DR as (_ & _ & _ & _ & AG & _). rewrite (AG i Hi). exact (DCH i Hi).
Qed.

(** write sets: the frame and the stack below the inner call inside the statement's [lo, sp); the switch's stores inside
    the stream's blocks *)
Lemma outside_app_l : forall A B x, outside (A ++ B) x -> outside A x.
Proof. induction A as [|[l h] A IH]; intros B x H; cbn [app outside] in *; [exact I|]. destruct H as (H1 & H2). exact (conj H1 (IH B x H2)). Qed.

Lemma outside_app_r : forall A B x, outside (A ++ B) x -> outside B x.
Proof. induction A as [|[l h] A IH]; intros B x H; cbn [app outside] in *; [exact H|]. exact (IH B x (proj2 H)). Qed.

Lemma outside_app_join : forall A B x, outside A x -> outside B x -> outside (A ++ B) x.
Proof.
  induction A as [|[l h] A IH]; intros B x HA HB; cbn [app outside] in *; [exact HB|].
  destruct HA as (H1 & H2). exact (conj H1 (IH B x H2 HB)).
Qed.

Lemma frame_sub : forall W lo (sp : word), lo + 64 <= bv_unsigned sp ->
  sub_fp [(bv_unsigned sp + -64, bv_unsigned sp)] (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [lia | exact I].
Qed.

Lemma app_lo_sub : forall W lo a b, a <= b -> sub_fp (W ++ [(lo, a)]) (W ++ [(lo, b)]).
Proof.
  induction W as [|[l h] W IH]; intros lo a b Hab x Hx; cbn [app outside] in *.
  - destruct Hx as (Hx & _). split; [lia | exact I].
  - destruct Hx as (H1 & H2). exact (conj H1 (IH lo a b Hab x H2)).
Qed.

Lemma outside_blks : forall L ids x, outside (ZdStmt2DU.blk_ivls L ids) x -> ~ LibRepP.fp_blks L ids x.
Proof.
  intros L ids x H (b & blk & Hin & Lb & R). induction ids as [|i ids IH]; [destruct Hin|].
  unfold ZdStmt2DU.blk_ivls in H. cbn [flat_map] in H. destruct Hin as [<-|Hin].
  - rewrite Lb in H. cbn [app outside] in H. destruct H as (H & _). lia.
  - apply IH; [|exact Hin]. unfold ZdStmt2DU.blk_ivls.
    destruct (L i) as [bi|]; cbn [app outside] in H; [exact (proj2 H) | exact H].
Qed.

Lemma dpW_sub : forall L pv X Yt S p lo (sp : word) outp oc, dsk_blocks L Yt S p ->
  LibInvD.def_blks Yt = LibInvD.def_blks X ->
  arr_len (ds_head Yt) = ds_hash_size Yt -> arr_len (ds_prev Yt) = ds_w_size Yt ->
  sub_fp (dp_W S p Yt) ((ZdStmt2DU.strm_ivls L pv X ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]).
Proof.
  intros L pv X Yt S p lo sp outp oc BLK DB EHL EPL x Hx.
  apply outside_app_l, outside_app_l in Hx. unfold ZdStmt2DU.strm_ivls in Hx. cbn [outside] in Hx.
  pose proof (outside_blks L _ x (proj2 Hx)) as NB. rewrite <- DB in NB.
  unfold dp_W. cbn [outside]. rewrite <- EHL, <- EPL.
  repeat split; intros Hin; apply NB; apply (blk_pts L Yt S p x BLK); lia.
Qed.

(** the empty output prefix (ZdDictU's rw_CB0_cons / rw_CB0) *)
Lemma dp_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Lemma dp_CB0_cons : forall (m : mem) a n l, rw_cells psegs m a [CB n l] -> rw_cells psegs m a [CB 0 []; CB n l].
Proof.
  intros m a n l H. apply dp_CB_join; [| rewrite Z.add_0_r; exact H].
  pose proof H as ((_ & B) & W). pose proof W as (W0 & W1 & _).
  split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn in *; lia|]. intros i Hi. cbn in Hi. lia.
Qed.


(* ===================================================================== *)
(** ** deflateParams_stmtU *)

(** r17g (          item 4): the guard's fact at deflateParams' switch on Params' input (pc-inflate's GSN_PA, this
    image's form): the one input the guard settles; Section Params takes it as [GSN_PU] *)
Definition gsn_stmtU : Prop :=
  forall (m : mem) L HA pv z ds level strategy,
    srep_def m L HA pv z ds -> ZArmsD.dslp_params_d2 ds level strategy = false ->
    ZArmsD.dslp_params_c1 ds level strategy = false -> 0 <= strategy <= Z_FIXED ->   (* patch C1 *)
    (negb (strategy =? ds_strategy ds)
     || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
    (if level =? -1 then 6 else level) = 0 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 -> ds_sym_next ds = 0.

(** patch C1 (       ): the guard's fact, PROVED. At a nonzero source level C1 not refusing says the sym buffer is
    empty (ZArmsD.c1_false_sym); at level 0, DI's di_sn0 says so (DI from dsk_rdi at gzhead 0, from DIG's normalized
    twin, same level and sym_next, otherwise) *)
Lemma gsn_okU : gsn_stmtU.
Proof.
  unfold gsn_stmtU. intros m L HA pv z ds level strategy SR _ PC STR _ L0 SB LA.
  destruct (ZArmsD.c1_false_sym ds level strategy PC STR L0 SB LA) as [LV|SN]; [| exact SN].
  destruct SR as (ds' & _ & _ & _ & _ & _ & RD). destruct RD as (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
  - destruct (D0 G) as [_ I]. exact (DeflateInv.di_sn0 _ _ _ _ I LV).
  - destruct (DG G) as ((DI1 & _) & _). destruct DI1 as [_ I]. pose proof (DeflateInv.di_sn0 _ _ _ _ I) as S0.
    assert (E : ds_level (ZdRdiDefU.r_hn ds) = ds_level ds /\ ds_sym_next (ZdRdiDefU.r_hn ds) = ds_sym_next ds)
      by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz ds); destruct ds; split; reflexivity).
    destruct E as (E1 & E2). change (ds_level (ZdRdiDefU.r_hn ds) = 0 -> ds_sym_next (ZdRdiDefU.r_hn ds) = 0) in S0.
    rewrite E1, E2 in S0. exact (S0 LV).
Qed.

Section Params.
  Context {rc : runConstT}.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.

  (** the inner deflate(strm, Z_BLOCK) at next_in = NULL:             's deflate_stmtU instance (                     ),
      r2's stack premise lowered by 64 for deflateParams' frame, r3's model fact on the new state's avail_in
      (                         ); E7.1 - E7.4 discharge it *)
  Hypothesis ZD_BLOCK : forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + (ZdStmtDU.ZD_STACK_U - 64) <= bv_unsigned sp ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      ZdStmt2DU.stk_apart L pv ds lo sp ->
      ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      ZdStmt2DU.zs_cursors m pv 0 0 outp out_cap ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZdStmtDU.ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      (* E7.0f (E15 M4, ZdStmt2DU r12): the header progress lies inside the current record (ztinv's DEF conjunct holds it),
         and a non-NULL gzhead names a header whose name / comment carry their NUL and whose extra_len fits its
         extra buffer (ztinv's DEF_GZHEAD_NUL / DEF_GZHEAD_XLEN, inline as deflateBound_stmtU) *)
      DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, GzHeader.gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> Z.land (GzHeader.gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      (* r12b (E15 M1's call facts,                    ): the table's representation reads nothing deflate writes:
         the stream and its blocks, the output with the byte below it, the free stack (r9's munch form) *)
      (forall m' : mem, munch (ZdStmt2DU.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
                              m m' -> trep m' t LA HA) ->
      evt psegs
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                        (mkZCall [] out_cap z) Z_BLOCK in
           ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ ZdStmt2DU.zs_cursors m' pv 0 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                                 CB (Z.to_nat (out_cap - Prelim.zlength (zr_output zr))) junk'])
                        /\ Prelim.zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ cs_avail_in (ds_strm ds') = 0
                        /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 Z_BLOCK) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZdStmt2DU.U_DEFLATE) fc None m (seg_rom psegs)).

  (** UBSan's `(strstart - block_start) + lookahead` after the flush (                     a named hypothesis until srep_def
      carries a block_start bound) *)
  Hypothesis BS_ROOM : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    ds_strstart ds - ds_block_start ds + ds_lookahead ds < 2^63.
  (** r17: deflateParams' switch keeps the RDI text (ZdRdiStmtU's row of its own) *)
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
  (** r17g (          item 4): the guard's fact at the switch on Params' input (pc-inflate's GSN_PA, this image's
      form). It is the one input the guard settles *)
  (* patch C1 (       ): GSN_PU is gsn_okU, proved above *)
  (** r17g: the header record's extra field is bytes (ZBLK0's premise; trep's, ZdRdiProj*'s byx lemma at the top) *)
  Hypothesis TBYX : forall (m : mem) t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256)
      (match GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).


  Theorem deflateParams_stmtU_ok : ZdStmt2DU.deflateParams_stmtU srep_def trep.
  Proof.
    unfold ZdStmt2DU.deflateParams_stmtU, ZdStmt2DU.zd_pre, ZdStmt2DU.U_DEFLATEPARAMS.
    unfold Result.output, Result.prefix. cbv beta iota zeta.
    intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv level strategy outp oc z ds junk SR TR (MI & ST & LOSP & SP16 & RA2 & FRM) SA URO ATL PVI CUR OBUF OCR OBI OB0 OBS
      LVL STG GUARD PD2 PCP OBA SPH PVH2 OBH TRF HDP NXL.
    unfold ZdStmtDU.ZD_STACK_U in LOSP.
    dp_hide_disj.
    pose proof SR as SR0.
    destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4x & R4y & R4z & RD).
    pose proof (conj R4x (conj R4y R4z)) as R4. clear R4x R4y R4z.
    pose proof R4 as (R4a & (CHK & MTR0 & _) & _).
    pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & PV0 & PV8 & PVH).
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (SA2 : ZdStmt2DU.stk_apart L pv ds2 lo sp).
    { unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact SA. }
    pose proof (stk_apart_ranges L pv ds2 S p lo sp BLK SA2) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    dp_hide_disj.
    destruct (strm_ivls_explicit L pv ds2 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    assert (ER0 : ZdStmt2DU.strm_ivls L pv ds = ZdStmt2DU.strm_ivls L pv ds2).
    { unfold ZdStmt2DU.strm_ivls. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). reflexivity. }
    pose proof DIv as (WRR & LVR & _).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    unfold DS6u.ds6u_SIZE in *.
    assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ESG : ds_strategy ds2 = ds_strategy ds) by ZdTwinU.deq_eq DQ.
    assert (ELF : ds_last_flush ds2 = ds_last_flush ds) by ZdTwinU.deq_eq DQ.
    assert (EMT : ds_matches ds2 = ds_matches ds) by ZdTwinU.deq_eq DQ.
    assert (ELV : ds_level ds2 = ds_level ds) by ZdTwinU.deq_eq DQ.
    assert (EWZ : ds_w_size ds2 = ds_w_size ds) by ZdTwinU.deq_eq DQ.
    assert (WP : 0 < ds_w_size ds) by (rewrite <- EWZ, EWS; apply Z.pow_pos_nonneg; lia).
    pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
    destruct R4a as (SGR & LFR & _).
    pose proof (deqs_twin16 ds ds2 DQ WP) as DQY.
    (* the cells the entry reads *)
    pose proof (DS6u.ds6u_strm _ _ _ _ SC) as CSTRM. pose proof (DS6u.ds6u_status _ _ _ _ SC) as CST.
    unfold Segs6u.s6u_segs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    (* the blocks apart from the stack, as stk_apart lists them *)
    pose proof SA2 as SAe. unfold ZdStmt2DU.stk_apart in SAe. rewrite ER in SAe. rewrite !Forall_cons_iff in SAe.
    cbn [fst snd] in SAe. destruct SAe as (K0 & K1 & K2 & K3 & K4 & K5 & _).
    dp_hide_disj.
    assert (LOSP64 : lo + 64 <= bv_unsigned sp) by lia.
    assert (SPM : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (rewrite unsigned_lit by lia; reflexivity).
    dp_hide_disj.
    (* the entry: the frame and the state checks *)
    eapply (dp_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv S (ds_status ds2)
              (Z_to_bv 64 AddrU.f_fa_zalloc_hook) (Z_to_bv 64 AddrU.f_fa_zfree_hook)
              MI ST LOSP64 PV0 PVH PV8 S0 SH S8 PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST
              ltac:(rewrite EST; exact SOK)).
    intros m0 j a3' a4' a5' MI0 ST0 FR0 MU0 WM0.
    pose proof (frame_sub (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) lo sp LOSP64) as FS.
    assert (SAt1 : srep_at m0 L HA pv z ds2 S p gh).
    { eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; unfold dp_hide in *; clear - PVS SS WS0 PS0 HS0 BS0 LOSP;
        repeat split; lia. }
    pose proof (srep_twin16 m0 L HA pv z ds2 S p gh SAt1) as SAtY1.
    assert (URO0 : ArmStmtP.prelro_cells0 m0).
    { unfold ArmStmtP.prelro_cells0 in *. intros a Ha. rewrite <- (URO a Ha). apply MU0.
      change (bv_unsigned (?f a)) with (bv_unsigned (Z_to_bv 64 a)).
      unfold D17b.DU.RDriver_iface.PRELRO_LO, D17b.DU.RDriver_iface.PRELRO_HI in Ha.
      rewrite unsigned_lit by lia. cbn [outside]. clear - Ha ATL AL LOSP. split; [lia | exact I]. }
    pose proof (ZdReset2U.cfg_tab_cells m0 URO0) as CT0.
    pose proof SAt1 as (_ & _ & _ & _ & _ & _ & SC1 & _).
    pose proof (DS6u.ds6u_level _ _ _ _ SC1) as CLV. pose proof (DS6u.ds6u_strategy _ _ _ _ SC1) as CSG.
    pose proof (DS6u.ds6u_last_flush _ _ _ _ SC1) as CLF.
    cbn [ds_level ds_strategy ds_last_flush set_gzhead] in CLV, CSG, CLF. unfold Segs6u.s6u_segs in CLV, CSG, CLF.
    apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSG; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CLF; [|lia|lia].
    assert (CUR0 : ZdStmt2DU.zs_cursors m0 pv 0 0 outp oc).
    { destruct CUR as (C1 & C2 & C3 & C4). unfold ZdStmt2DU.zs_cursors. unfold dp_hide in PVS.
      assert (DC : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from [(bv_unsigned sp + -64, bv_unsigned sp)] (pv + o) n).
      { intros o n Ho Hn. cbn [disjoint_from]. clear - PVS LOSP Ho Hn. split; [lia | exact I]. }
      split; [|split; [|split]].
      - exact (rw_cells_transport psegs _ m m0 _ _ C1 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegs _ m m0 _ _ C2 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegs _ m m0 _ _ C3 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)).
      - exact (rw_cells_transport psegs _ m m0 _ _ C4 MU0 WM0 ltac:(simpl_sizes; apply DC; lia)). }
    assert (OBUF0 : rw_cells psegs m0 outp [CB (Z.to_nat oc) junk]).
    { eapply rw_cells_transport; [exact OBUF | exact MU0 | exact WM0 |].
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      unfold dp_hide in *. clear - OBS LOSP OCR. split; [lia | exact I]. }
    (* + 0xa4: the arguments and the flush test *)
    eapply (dp_args _ m0 F fc ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 a3' a4' a5' a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S pv level strategy (if level =? -1 then 6 else level)
              (ds_level ds2) (ds_strategy ds2) (ds_last_flush ds2)
              S0 SH S8 LVL STG eq_refl CLV LVR CSG ltac:(rewrite ESG; lia) CLF ltac:(rewrite ELF; lia) CT0).
    - (* bad arguments: Z_STREAM_ERROR *)
      intros BAD a1' a3'' a4'' a5''.
      rewrite (dpm_bad _ ds _ level strategy _ CHK eq_refl BAD). cbv beta iota.
      eapply evt_mono; [eapply dp_ret; [exact ST0 | exact LOSP64 | exact FR0] |].
      intros ms' (E & ST').
      unfold ZdStmt2DU.zd_ret. do 16 eexists.
      split; [exact E|]. split; [exact FRM|]. split; [cbn; unfold Z_STREAM_ERROR; lia|].
      split; [eapply munch_weaken; [exact FS | exact MU0]|].
      split; [exact WM0|]. split; [exact MI0|]. split; [exact ST'|].
      cbn [zr_strm zr_output zret_of_cs]. rewrite zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      change (Prelim.zlength (@nil Z)) with 0. rewrite ?Z.add_0_r, ?Z.sub_0_r.
      split; [exact (srep_def_tw m0 L HA pv z _ _ S p gh (deqs_set_strm ds ds2 _ DQ) (R4_strm ds _ R4)
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) (srep_at_set_strm m0 L HA pv z ds2 S p gh _ SAt1))|].
      split; [exact CUR0|]. split; [exists junk; apply dp_CB0_cons; exact OBUF0|].
      split; [lia|]. split; [constructor | exact (ZdHdrpU.HDRP_hpk _ _ ds eq_refl HDP)].
    - (* the flush: deflate(strm, Z_BLOCK), then + 0x170 *)
      intros NLR STR FL LFN a3'' a4'' a5''.
      rewrite ESG, ELV in FL. rewrite ELF in LFN.
      rewrite (dpm_flush _ ds _ level strategy _ CHK eq_refl NLR STR FL LFN).
      pose proof (pflush_true ds level strategy _ eq_refl NLR STR FL LFN) as PF.
      assert (GD : ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false).
      { unfold dp_hide in GUARD. destruct GUARD as [G|G]; [rewrite PF in G; discriminate | exact G]. }
      remember (DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] oc z) Z_BLOCK)
        as DG eqn:EDG.
      destruct DG as [y1 zr1].
      (* r17g: sym_next at a switch to level 0 after the flush: ZBLK0 on the input ds keeps the four fields (then the
         guard's fact on ds), empties the symbols, or leaves block_start < strstart (which Params' check refuses) *)
      assert (SNF : ds_strstart y1 = ds_block_start y1 -> ds_lookahead y1 = 0 -> (if level =? -1 then 6 else level) = 0 ->
                    ds_sym_next y1 = 0).
      { intros W1 W2 L0.
        pose proof (ZdZbTopU.zblk0_ok (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds z [] oc R4 RD ZTI ZTO ZDT
                      (Forall_nil _) ltac:(change (ZIface.zlength (@nil Z)) with 0; clear; lia) OCR GD HDP NXL
                      (fun _ => TBYX _ t LA HA (ds_gzhead ds) TR)) as ZB.
        rewrite <- EDG in ZB. cbn [fst] in ZB.
        destruct ZB as [(Z1 & Z2 & Z3 & Z4) | [ZB | ZB]].
        - rewrite Z4. rewrite Z1, Z2 in W1. rewrite Z3 in W2.
          apply (gsn_okU _ L HA pv z ds level strategy SR0 PD2 PCP STR); [| exact L0 | exact W1 | exact W2].
          apply orb_true_intro. destruct FL as [N|N]; [left | right]; apply negb_true_iff, Z.eqb_neq;
            [exact N | intros E; apply N; symmetry; exact E].
        - exact ZB.
        - exfalso. clear - W1 ZB. lia. }
      pose proof (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ (eq_sym EDG) CHK) as (BKE & _).
      pose proof BKE as BKE'. unfold DeflInvBk.bk in BKE'. injection BKE' as B1 B2 B3 B4 B5 B6 B7 B8.
      assert (DB1 : LibInvD.def_blks y1 = LibInvD.def_blks ds).
      { unfold LibInvD.def_blks. rewrite B1, B2, B3, B4, B5. reflexivity. }
      assert (EZR : zr1 = zret_of_cs (ds_strm y1) (zr_rc zr1)).
      { rewrite ZdDeqParamsU.deflate_gm_eq in EDG. injection EDG as E1 E2. rewrite E2, E1. reflexivity. }
      remember (zr_rc zr1) as e1 eqn:Ee1. subst zr1. clear Ee1.
      cbv beta iota. change (zr_rc (zret_of_cs (ds_strm y1) e1)) with e1.
      eapply evt_cut.
      { eapply (ZD_BLOCK L HA LA t m0 F fc (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -64))
                  gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 strategy) a3'' a4'' a5'' a6 a7
                  (Z_to_bv 64 AddrU.d_configuration_table) (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table))
                  (Z_to_bv 64 (if level =? -1 then 6 else level)) (Z_to_bv 64 strategy) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv outp oc z ds junk).
        all: rewrite ?SPM.
        - exact (srep_def_tw m0 L HA pv z ds ds2 S p gh DQ R4 RD SAt1).
        - apply TRF. eapply munch_weaken; [|exact MU0]. intros x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *.
          destruct Hx as (_ & Hx & _). split; [first [ (clear - Hx; lia) | (clear - Hx LOSP; lia) | lia ] | exact I].
        - exact MI0.
        - exact ST0.
        - unfold ZdStmtDU.ZD_STACK_U. lia.
        - clear - SP16 SPR LOSP. Z.div_mod_to_equations. lia.
        - rewrite unsigned_lit by lia. reflexivity.
        - exact FRM.
        - eapply stk_apart_mono; [exact SA | rewrite SPM; lia].
        - exact URO0.
        - exact ATL.
        - exact PVI.
        - exact CUR0.
        - exact OBUF0.
        - exact OCR.
        - exact OBI.
        - exact OB0.
        - unfold dp_hide in OBS. clear - OBS LOSP. lia.
        - exact GD.
        - exact OBA.
        - lia.
        - exact PVH2.
        - exact OBH.
        - exact HDP.
        - exact NXL.
        - (* r12b at the inner call: m0 differs from m only in deflateParams' frame, inside [lo, sp) *)
          intros m' MU'. apply TRF. apply (munch_trans _ m m0 m').
          + eapply munch_weaken; [|exact MU0]. intros x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *.
            destruct Hx as (_ & Hx & _). split; [first [ (clear - Hx; lia) | (clear - Hx LOSP; lia) | lia ] | exact I].
          + eapply munch_weaken; [|exact MU']. intros x Hx.
            pose proof (outside_app_l _ _ _ Hx) as Hl. apply outside_app_r in Hx. cbn [outside] in Hx.
            destruct Hx as (Ha & Hb & _). apply outside_app_join; [exact Hl|]. cbn [outside].
            split; [exact Ha|]. split; [lia | exact I]. }
      intros ms1 POST1. rewrite <- EDG in POST1. cbv beta iota in POST1.
      destruct POST1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc' & m2
                         & E2 & FRM2 & RCR & MU2 & WM2 & MI2 & ST2 & (SR2 & CUR2 & OBUF2 & OLE2 & OBY2 & AI0 & HDP1)).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      change (zr_rc (zret_of_cs (ds_strm y1) e1)) with e1 in RCR.
      rewrite SPM in MU2, ST2.
      (* m -> m2 in one write set; the frame and the table at m2 *)
      assert (MUA : munch ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]) m m2).
      { apply (munch_trans _ m m0 m2); [eapply munch_weaken; [exact FS | exact MU0] |].
        eapply munch_weaken; [| exact MU2]. apply app_lo_sub. lia. }
      pose proof (wmono_trans psegs m m0 m2 WM0 WM2) as WMA.
      assert (DW1 : disjoint_from ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -64)])
                      (bv_unsigned sp + -64) 64).
      { rewrite ER0, ER. cbn [app disjoint_from]. unfold dp_hide in *. unfold ZdStmtDU.ZSTRM_SIZE.
        clear - PVS K1 K2 K3 K4 K5 OBS LOSP SPR. repeat split; lia. }
      pose proof (rw_cells_transport psegs _ m0 m2 _ _ FR0 MU2 WM2 ltac:(simpl_sizes; exact DW1)) as FR2.
      assert (DT : disjoint_from ((ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -64)])
                     AddrU.d_configuration_table 160).
      { rewrite ER0. unfold ZdStmt2DU.strm_ivls. rewrite <- !app_assoc. cbn [app disjoint_from].
        split; [unfold ZdStmtDU.ZSTRM_SIZE; unfold dp_hide in PVI; clear - PVI; lia|].
        apply disjoint_out_img; [exact (blk_ivls_out L ds2 S p BLK) | lia | lia |].
        cbn [disjoint_from]. unfold dp_hide in OBI. clear - OBI ATL AL. repeat split; lia. }
      pose proof (ro_cells_transport psegs _ m0 m2 _ _ CT0 MU2 ltac:(simpl_sizes; exact DT)) as CT2.
      (* the new state's twin, at the same struct *)
      destruct SR2 as (y2 & DQ2 & (S2 & p2 & gh2 & SAt2) & R42x & R42y & R42z & RD2).
      pose proof (conj R42x (conj R42y R42z)) as R42. clear R42x R42y R42z.
      assert (ES2 : S2 = S).
      { pose proof SAt2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (G2 & _) & _).
        pose proof BLK as (G1 & _).
        assert (EB2 : ds_self_blk y2 = ds_self_blk y1) by ZdTwinU.deq_eq DQ2.
        assert (EB0 : ds_self_blk ds2 = ds_self_blk ds) by ZdTwinU.deq_eq DQ.
        rewrite EB2, B1, <- EB0 in G2. exact (grant_same _ _ _ _ _ _ _ G2 G1). }
      subst S2.
      pose proof (srep_twin16 m2 L HA pv _ y2 S p2 gh2 SAt2) as SAtY2.
      pose proof (shape0 m2 L HA pv _ y1 y2 S p2 gh2 DQ2 SAt2) as SH1.
      pose proof (deqs_twin16 y1 y2 DQ2 (proj1 (proj2 (proj2 SH1)))) as DQY2.
      pose proof SAt2 as (_ & _ & _ & _ & _ & _ & SC2 & _ & _ & RG2 & DZ2 & _ & _ & _ & _ & _ & BLK2 & _ & _ & DIv2).
      pose proof DIv2 as (_ & LVR2 & _ & _ & _ & _ & STR2 & LAR2 & _).
      pose proof RG2 as (_ & _ & _ & _ & SSR2 & _).
      assert (SA3 : ZdStmt2DU.stk_apart L pv y2 lo sp).
      { unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ2), DB1. exact SA. }
      pose proof (stk_apart_ranges L pv y2 S p2 lo sp BLK2 SA3) as (_ & _ & _ & PS2 & HS2 & _).
      assert (DBY : LibInvD.def_blks (twin16 y2) = LibInvD.def_blks ds).
      { change (LibInvD.def_blks (twin16 y2)) with (LibInvD.def_blks y2). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ2). exact DB1. }
      pose proof SAtY2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & BLKY & _).
      pose proof DZY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPLY & EHLY & _).
      dp_hide_disj.
      (* the cells + 0x170 reads *)
      pose proof (DS6u.ds6u_block_start _ _ _ _ SC2) as CBS. pose proof (DS6u.ds6u_strstart _ _ _ _ SC2) as CSS.
      pose proof (DS6u.ds6u_lookahead _ _ _ _ SC2) as CLA. pose proof (DS6u.ds6u_level _ _ _ _ SC2) as CLV2.
      cbn [ds_block_start ds_strstart ds_lookahead ds_level set_gzhead] in CBS, CSS, CLA, CLV2.
      unfold Segs6u.s6u_segs in CBS, CSS, CLA, CLV2.
      apply CellBridge.cell_ro_cells_C8 in CBS; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSS; [|lia|lia].
      apply CellBridge.cell_ro_cells_C4 in CLA; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV2; [|lia|lia].
      pose proof CUR2 as (_ & CAI & _). apply proj1 in CAI.
      assert (EBS : ds_block_start y2 = ds_block_start y1) by ZdTwinU.deq_eq DQ2.
      assert (ESS : ds_strstart y2 = ds_strstart y1) by ZdTwinU.deq_eq DQ2.
      assert (ELA : ds_lookahead y2 = ds_lookahead y1) by ZdTwinU.deq_eq DQ2.
      assert (EMT2 : ds_matches y2 = ds_matches y1) by ZdTwinU.deq_eq DQ2.
      pose proof DQ2 as (_ & _ & _ & BSS1 & LA1 & _).
      pose proof R42 as (_ & (_ & MTR1 & _ & BSL1 & _) & _).   (* r16: no di_live *)
      pose proof (BS_ROOM m2 L HA pv _ y1 (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2)) as ROOM.
      (* dp_post's arithmetic premises, one sentence each, first in a small context (inline lia over the whole context,
         one after a rewrite in every hypothesis, made this eapply 3.8 s u in z14) *)
      assert (PBS : -2^63 <= ds_block_start y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | (rewrite EBS, ESS in *; lia) ].
      assert (PSS : 0 <= ds_strstart y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | lia ].
      assert (PLA : 0 <= ds_lookahead y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | lia ].
      assert (PBSS : ds_block_start y2 <= ds_strstart y2) by first [ (clear - EBS ESS BSS1; lia) | (rewrite EBS, ESS; lia) ].
      assert (PSUM : ds_strstart y2 - ds_block_start y2 + ds_lookahead y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2 ROOM; lia) | (rewrite EBS, ESS, ELA; lia) ].
      eapply (dp_post _ m2 F fc' (Z_to_bv 64 (addr! (AddrU.f_deflateParams + 0x170))) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 AddrU.d_configuration_table)
                (Z_to_bv 64 (2^64 - 1 - AddrU.d_configuration_table)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                S pv (if level =? -1 then 6 else level) strategy e1 0 (ds_block_start y2) (ds_strstart y2) (ds_lookahead y2)
                (ds_level y2)
                PV0 PVH PV8 S0 SH S8 RCR NLR STG CAI ltac:(clear - PV0; lia) CBS PBS CSS PSS CLA PLA PBSS PSUM CLV2 LVR2).
      + (* deflate's Z_STREAM_ERROR *)
        intros E2' a3x. subst e1.
        replace (-2 =? Z_STREAM_ERROR) with true by reflexivity. cbv beta iota.
        eapply evt_mono; [eapply dp_ret; [exact ST2 | exact LOSP64 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DU.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      + (* Z_BUF_ERROR: input left (none) or window data left *)
        intros N2 NZ a3x a4x a5x.
        assert (SN : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 <> 0).
        { rewrite <- EBS, <- ESS, <- ELA. destruct NZ as [NZ|NZ]; [lia | exact NZ]. }
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with true by (rewrite AI0, (proj2 (Z.eqb_neq _ _) SN); reflexivity).
        cbv beta iota.
        eapply evt_mono; [eapply dp_ret; [exact ST2 | exact LOSP64 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DU.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; unfold Z_BUF_ERROR; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      + (* the level changes: the switch over the normalised twin *)
        intros N2 A0 SZ0 NL a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        change (Z_to_bv 64 (ds_level y2)) with (Z_to_bv 64 (ds_level (twin16 y2))).
        eapply evt_mono.
        { eapply (dp_sw_srep L HA m2) with (Y := twin16 y2);
            [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP64 | exact FR2 | exact SS
            | rewrite twin16_len; exact PS2 | exact HS2 | exact CT2 | exact NLR | exact NL
            | change (ds_matches (twin16 y2)) with (ds_matches y2); rewrite EMT2; exact MTR1
            | exact (head16 _ _ DQY2) | intros i _; exact (twin16_range y2 i)]. }
        intros ms' H.
        eapply ok_to_ret; [exact H | exact MUA | exact WMA | intros x Hx; exact Hx | | exact FRM2 |].
        { apply (dpW_sub L pv ds (twin16 y2) S p2 lo sp outp oc BLKY DBY EHLY EPLY). }
        intros m' MU' WM' SAt'.
        split; [exact (srep_def_sw RDI_PSW m' L HA pv _ y1 (twin16 y2) S p2 gh2 _ strategy DQY2 SH1 R42 NLR STR RD2
                        (fun _ => conj (proj1 CCy) (conj (proj2 CCy) (SNF (proj1 CCy) (proj2 CCy)))) SAt')|].
        destruct OBUF2 as (jk & OB2).
        match type of OB2 with rw_cells _ _ _ ?cs => assert (SZ2 : Z.of_nat (cells_size cs) = oc) end.
        { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. unfold Prelim.zlength in *. lia. }
        destruct (sw_bufs L HA m2 m' pv _ (twin16 y2) S p2 gh2 ds outp oc _ _ _ SAtY2 MU' WM' DBY
                    (fun a Ha => proj2 (OBA a ltac:(lia))) SZ2 CUR2 OB2) as (CUR' & OB').
        split; [exact CUR'|]. split; [exists jk; exact OB'|]. split; [exact OLE2|]. split; [exact OBY2|].
        apply (ZdHdrpU.HDRP_hpk _ _ y1); [apply ZdHdrpU.hp_params_switch | exact HDP1].
      + (* the level unchanged: the strategy alone *)
        intros N2 A0 SZ0 EL a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        eapply evt_mono.
        { eapply dp_same_sw; [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP64 | exact FR2 | exact SS | exact EL]. }
        intros ms' H.
        eapply ok_to_ret; [exact H | exact MUA | exact WMA | intros x Hx; exact Hx | | exact FRM2 |].
        { apply (dpW_sub L pv ds (twin16 y2) S p2 lo sp outp oc BLKY DBY EHLY EPLY). }
        intros m' MU' WM' SAt'.
        split; [exact (srep_def_sw RDI_PSW m' L HA pv _ y1 (twin16 y2) S p2 gh2 _ strategy DQY2 SH1 R42 NLR STR RD2
                        (fun _ => conj (proj1 CCy) (conj (proj2 CCy) (SNF (proj1 CCy) (proj2 CCy)))) SAt')|].
        destruct OBUF2 as (jk & OB2).
        match type of OB2 with rw_cells _ _ _ ?cs => assert (SZ2 : Z.of_nat (cells_size cs) = oc) end.
        { cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. unfold Prelim.zlength in *. lia. }
        destruct (sw_bufs L HA m2 m' pv _ (twin16 y2) S p2 gh2 ds outp oc _ _ _ SAtY2 MU' WM' DBY
                    (fun a Ha => proj2 (OBA a ltac:(lia))) SZ2 CUR2 OB2) as (CUR' & OB').
        split; [exact CUR'|]. split; [exists jk; exact OB'|]. split; [exact OLE2|]. split; [exact OBY2|].
        apply (ZdHdrpU.HDRP_hpk _ _ y1); [apply ZdHdrpU.hp_params_switch | exact HDP1].
    - (* no flush: the switch on the call's state, over the normalised twin *)
      intros NLR STR NF a3'' a4'' a5''.
      rewrite ESG, ELV, ELF in NF.
      rewrite (dpm_noflush _ ds _ level strategy _ CHK eq_refl NLR STR NF). cbv beta iota.
      pose proof (srep_at_set_strm m0 L HA pv z (twin16 ds2) S p gh (cstrm_of_call (mkZCall [] oc z)) SAtY1) as SAtC.
      pose proof (deqs_set_strm ds (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)) DQY) as DQC.
      pose proof (shape0 m0 L HA pv z _ _ S p gh DQC SAtC) as SHC.
      change (Z_to_bv 64 (ds_level ds2)) with (Z_to_bv 64 (ds_level (set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z))))).
      eapply evt_mono.
      { eapply (dp_sw110 L HA m0) with (Y := set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)));
          [exact SAtC | exact MI0 | exact ST0 | exact LOSP64 | exact FR0 | exact SS
          | first [exact PS0 | rewrite twin16_len; exact PS0] | exact HS0 | exact CT0 | exact NLR
          | change (ds_matches (set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)))) with (ds_matches ds2);
            rewrite EMT; exact MTR0
          | exact (head16 _ _ DQC) | intros i _; exact (twin16_range ds2 i)]. }
      intros ms' H.
      eapply ok_to_ret; [exact H | exact MU0 | exact WM0 | exact FS | | exact FRM |].
      { apply (dpW_sub L pv ds _ S p lo sp outp oc); [exact BLK | exact (ZdTwinU.DEQs_def_blks _ _ DQ) | exact EHL
                                                     | first [exact EPL | rewrite twin16_len; exact EPL]]. }
      intros m' MU' WM' SAt'.
      cbn [zr_strm zr_output zret_of_cs]. rewrite zs_call_oc.
      replace (cs_output (cstrm_of_call (mkZCall [] oc z))) with (@nil Z) by reflexivity.
      change (Prelim.zlength (@nil Z)) with 0. rewrite ?Z.add_0_r, ?Z.sub_0_r.
      split; [exact (srep_def_sw RDI_PSW m' L HA pv z _ _ S p gh _ strategy DQC SHC (R4_strm ds _ R4) NLR STR
                       (ZdRdiStrmU.rdi_set_strm ds z _ RD) (fun CH => let W := d2_window ds level strategy PD2 NLR STR NF CH in
                                  conj (proj1 W) (conj (proj2 W) (fun L0 => gsn_okU _ L HA pv z ds level strategy SR0 PD2 PCP STR CH L0
                                                                          (proj1 W) (proj2 W)))) SAt')|].
      destruct (sw_bufs L HA m0 m' pv z _ S p gh ds outp oc outp oc [CB (Z.to_nat oc) junk] SAtC MU' WM'
                  (ZdTwinU.DEQs_def_blks _ _ DQ) (fun a Ha => proj2 (OBA a ltac:(lia)))
                  ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r; apply Z2Nat.id; lia) CUR0 OBUF0) as (CUR' & OB').
      split; [exact CUR'|]. split; [exists junk; apply dp_CB0_cons; exact OB'|].
      split; [lia|]. split; [constructor|].
      apply (ZdHdrpU.HDRP_hpk _ _ ds); [rewrite ZdHdrpU.hp_params_switch; reflexivity | exact HDP].
  Qed.
End Params.
