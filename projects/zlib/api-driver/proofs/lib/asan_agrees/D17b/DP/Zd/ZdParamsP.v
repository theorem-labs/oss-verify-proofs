(*         (Part D, unit E, E7.5 P,           ): deflateParams_stmtP (ZdStmt2DP, E7.0e's twin) for srep_def (ZdRepP),
   the twin of                  the raw walks (ZdParamsRawP) + srep_def's field facts + the model
   (DeflateGz.deflateParams_pm). Memory represents a twin of the model state; the switch runs on the twin with prev[]
   normalised to u16 (twin16) and ZdDeqParamsU.switch_deqs moves the result to the model state. The model-level lemmas
   are U's text with the plain image's names (                  ); the walk-level ones follow the plain build's
   48-byte frame (ra, s0 .. s3) and registers. One Section hypothesis (deflateParams_stmtP_ok takes it as an argument):
   ZD_BLOCK, the inner deflate(strm, Z_BLOCK) at next_in = NULL, as U's (            's deflate_stmtP instance with the
   stack premise lowered by the 48-byte frame, `cs_avail_in (ds_strm ds') = 0` on the new state and the output byte
   below; ZdDeflCallP.deflate_block_ok discharges it, once its model facts are). U's BS_ROOM has no twin: the plain
   build tests `strstart - block_start == -lookahead` in 64 bits, with no overflow check. NEW.
   r16 rider (                       , E15 M3): ZdRepP r16's dsk_legal has no di_live conjuncts (two patterns), and
   DEQs r16's deq_gze is kept by set_strm (deqs_set_strm).
   r17 rider (                  ,                     item 2; RDI r3         ), U's: srep_def carries
   ZdRdiDefU.dsk_rdi LAST. The returns of the input and of the flush's result carry their own dsk_rdi; the call-stream
   returns keep it by ZdRdiStrmU.rdi_set_strm; the switch takes it from RDI_PSW (ZdRdiStmtU.RDI_PARAMS_SWITCH, a Section
   hypothesis beside ZD_BLOCK), whose class-change premise comes from Params' BUF_ERROR test after the flush
   (ss - bs + la = 0) and from driver patch D2 without it (r17e's premise
   `dslp_params_d2 ds level strategy = false`,              YES       ).
   r17g rider (                  ,           item 3): RDI_PARAMS_SWITCH r17g (                     ) takes HZ1,
   projected from DEQs' HZ, and a class-change consequent with `level = 0 -> sym_next = 0`: after the flush
   from ZBLK0 (ZdZbTopU.zblk0_ok) on the input, then the guard's fact GSN_PP (a Section hypothesis, the one input
   the guard settles), without it from that fact directly; TBYX (trep's extra-field bytes) is ZBLK0's premise. *)
(* Modified by Theorem Labs, 2026-12. Open the shared output condition at the model step. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD.   (* patch C1 (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateInv.   (* patch C1: di_sn0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRawU ZdResetRawU ZdReset2RawU ZdParamsRawU ZdReset2U.   (* image-free parts, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdUpdP ZdCellsP ZdParamsRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require ZdReset2P.   (* zlib 1.4: junk_CB4 (slid's 4 bytes), qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateInvHash DeflateParams DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeqParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdParamsP () := KReplay.lz_vm "#${$I47Corelib7Numbers7BinNums1N00!sD,4Init9Datatypes6option00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees6Malloc<!s,%Blocks5block!t[>Z00I45stdpp9bitvector;definitions2bv00K!uD?2!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:!veT8ZlibSpec6zmodel6ZIface5zstrm00!sxf<DeflateState=d!s3%_state00I!xgU2E18DSLayout7ds_ptrs!yz>4list00C;!t7T4D17b2DP2Zd6ZdRepP7srep_at!zmV3Lib3Mem7mem_invC:!t^\5DPImg5psegs!tXZ5Frame3stkC56Stdlib6ZArith6BinInt1Z3addC!|:@;bv_unsigned!|A>Z03!t3<2le!s`@2!uVZ4Step8rw_cellsK!y2A2I!vcZCells4cell00K!sje5!tv<3nat!#3Z-!sE71!tPf1!vHB1!|t25Logic2or!#7hW!~#/6p_prev!zL=mulC!#54k7arr_lenC!#54q7ds!u=%!v'dhead!tlw!s~$!|b`o!|b%!#6N`<ZdParamsRawP>cfg_tab_bytesP!yz83and!#=/?Z01!vNs:ds_matches!#4o=t!tEs<ds_hash_size!{Zrge!t}t9ds_w!tz[!#:q'ZRepP8zsrep_hz!#3m8eq!#3mfstrm!x=<6modulo!#45<pow!u]egzh_addr!wQwgz!~A$!}T`4DS6p<ds6p_scalars!|itset!tym;!ty$array!txg9TreeM!s0$tree_lens!#Dmg:dsk_range!svi7dsizesP!ssh9dsk!#7$$!ySlwindowA!svf:!sv$prev!stmhead!tjnen!stc!wO&=!wO$locks_hz!#3tdHOOK_HDR!tkh6dsk_wr!z0mapart!{tkk_inv!#@mZExec3evt!#@hm;dpp_ok_pos!s}b9!s}'P4dp_W!#5<e=!#76%!s}%Dd!s4/_switch!vhZ6MState2MS!#QT`mkR!#Q7@7Z_to_bv!#K|;!#\N&!#PUZ8PropExec7seg_rom!#Havwrap!s~s8ds_level!t#s;ds_bi_valid!#@Mvbi_buf!t$s>ds_pending_out!#JGv!t,&!t%sC!u0-buf!#J2j!xB4strstar!#L;wlooka!#R/v>ds!#?J%!v6%!#=bd9ds6p_SIZE!#K/a8!#A4&!|3w!t$&!tpa=p!yo/!}$~!t,w=ds_high_wate!#M^winser!#S3ybits!|wwhash!t'x!u,%mas!#gU=sub!uJ|!tH$!yYwash_shift!uN=div!|'wlit_buf!#4fd6ZdUpd!#JT$apart_all!#n_]5wr_atC!#Yx65proj1!sA83not!#t}:?!s<2>Riscv!#uD+wview!u$^2wa!#[w9x!#[wW!s~'3mrd!#E1C1!#Ey@D!#p2,_in!#UT$!sYA:bv_modulus!#JRjAstate!y5&table!x386eq_ind!sB88!sB%_rK!#eu;1!|S<=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!ud$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#yw<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#sx=!u'%1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#f[:1!va=bool!#lm-!sF81!tZA=!tZ0C!yQ<4find!{1<>pow_pos_nonneg!#4#74True00!sj<:pow!sf&!tU69SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mo!ua==mod!ua$boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!v{=1!#7~Y9LiaTuning9zify_done!z5<:comparison!x<>7!sL%e!#4Y?2!#4;E8!sJF5!~7I3!#3%D!t`G3!sJF6!un@!tWF!sIF5!#;O`8ZdFrameP9wr_at_sub!#<HcReset2P8junk_CB4!#Q3e!#o,$!#R&%!#OCW6MemRel4cell!t_f>!#jF$!#z&'!#Sfj!#rUi9!#m''!#A^j=!sx$!#~2%P!tqf!#m2$!#_p$!#4_X:CellBridge@cell_!$&_&_C4!#K^U5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!}WE7!$3Ce2!v@u8!|U`5!$-gr?!tm%w_C2_inPP!vvE4K!#@a?!#GR/3!#8iC5Psatz!#8H7!s{;2!s{K6!s{N1!s{K4!v@>3Pol!spM5!sOK7!#;9E7!ssD3Op2!$;495False!$>/g!$AN<3eq!#Z+tset_strategy!#6pj6dp_rowC!#IP;andb!sD=neg!u^t;set!$7^'!t&e9!t&&Lz:slide_hash!s~qclear!s~%!#4[l6dpp_sw!#|<^8evt_mono!#O?<prod!#O?>!sF$1!z+k<dp_same_srepI!#]EX=machin!$Q8'!tjk;!#~f%_sub!#{~_7outside!sk`6sub_fp!#a=<2!$;J<eqb_eq!#T[A!sf=7eqb_neq!vwldp_set!xb$!{4_7evt_cu!$+No!~p%postP!s}n@!#3o+P_spec!umZ!$'O%<!#cG'lit!sqa6ret_pc!zY`5mun!$,r[!si&wmono!w8]U!w82U4slid!x0n8dpp_j114!{kk:srep_!y-$!vX`B!$Xb&_transpor!#pI<6of_n!$^'[!#@w$:!t;%!#RqY!u-,=disjoint_from!sq`Fstk!ut,_!t#'!vubo!vu4!#5Umfin!#5U$!#:Jrpr!#m`87and!#ma;9False!sE$!#3S_;!#3S$_even!uPa!#[g'!z,$_!#3g$!{=<to!{=$!t@c!{F$P9u16!$G]f!sw,!y^$2_CB!zP`?!#^i$!zM,:!tl\8F_memset;!s,%!$@]$!svnspec!z$,5Lists7ListDef6repea!}Ta;!y#$!v&%!so`<!so%weaken!taawmono!ta&!yOi:CB0!#43$2!#@qndp!#9n$1a0!#:kpclear!urj;rw_C2z_!#dgd!#K31witch_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.   (* E7.0f: HDRP, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHdrpU.   (* E7.0f: HDRP_hpk / hp_params_switch, model level, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiStrmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdZbTopU.   (* r17: dsk_rdi, RDI_PSW, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHzPswU.   (* the flip: HZ1v, RDI_PARAMS_SWITCH14; qualified only *)
Import ListNotations.
(*      (             ): qualified ArmStmtP.x written D17b.DP.Tr2.ArmStmtP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
(*      (             ): qualified LibRepP.x written D17b.DP.Tr2.LibRepP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* image-free pieces of the U proof's imports, by their U names *)
#[local] Abbreviation cfg_good := ZdReset2RawU.cfg_good.
#[local] Abbreviation cfg_lazy := ZdReset2RawU.cfg_lazy.
#[local] Abbreviation cfg_nice := ZdReset2RawU.cfg_nice.
#[local] Abbreviation cfg_chain := ZdReset2RawU.cfg_chain.
#[local] Abbreviation slid := ZdParamsRawU.slid.
#[local] Abbreviation cfg_row_range := ZdParamsRawU.cfg_row_range.

(** a field's E1 cell as the walk's rw_cells (ZdSmallU.cell_rw_C4 on the plain image) *)
Lemma cell_rw_C4 : forall (m : mem) a v S, MemRel.cell psegs m a 4 v -> wr_at psegs m S DS6p.ds6p_SIZE ->
  S <= a -> a + 4 <= S + DS6p.ds6p_SIZE -> 0 <= a ->
  rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v S C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m a v C); unfold DS6p.ds6p_SIZE in *; lia|].
  cbn [cells_size csize]. apply (wr_at_sub m S DS6p.ds6p_SIZE); unfold DS6p.ds6p_SIZE in *; first [exact W | lia].
Qed.

(** configuration_table's cells on a pristine relro page (ZdReset2U.cfg_tab_cells on the plain image) *)
Lemma cfg_tab_cellsP : forall (m : mem), D17b.DP.Tr2.ArmStmtP.prelro_cells0 m ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP].
Proof.
  intros m PRO. apply (P_zmisc.ro_CB_pristine m AddrP.d_configuration_table 160 cfg_tab_bytesP PRO).
  - vm_compute. reflexivity.
  - unfold DP.RDriver_iface.PRELRO_LO. lia.
  - unfold DP.RDriver_iface.PRELRO_HI. lia.
Qed.

(* ===================================================================== *)
(** ** srep_at across the switch's stores *)

(** the table row the switch stores (deflateParams_switch's level branch, without the slide / clear) *)
Definition dp_row (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (cfg_lazy nl)) (cfg_good nl))
                                       (cfg_nice nl)) (cfg_chain nl).

(** strategy alone (the level unchanged): + 0x254 *)
Lemma srep_set_strategy : forall (m m' : mem) L HA pv z X S p gh st,
  srep_at m L HA pv z X S p gh -> munch [(S + 200, S + 204)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  srep_at m' L HA pv z (set_strategy X st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh st SAt MU WM HST.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6p.ds6p_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_strategy X st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (G08, as ZdParamsU         ): the 60 field cases see only the facts they use (zr14: 22.9 s u
       over the whole context) *)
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
  - unfold DS6p.ds6p_pendA in *; cbn [set_strategy ds_pending_buf]. eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [lia | exact I] | lia | right; lia | reflexivity].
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

(** the level, the row's four fields and the strategy (dpp_set's six stores): + 0x224 *)
Lemma srep_set_row : forall (m m' : mem) L HA pv z X S p gh nl st,
  srep_at m L HA pv z X S p gh -> munch [(S + 188, S + 212)] m m' -> wmono psegs m m' -> 0 <= nl <= 9 ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 nl)] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__strategy) [C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))] ->
  srep_at m' L HA pv z (set_strategy (dp_row X nl) st) S p gh.
Proof.
  intros m m' L HA pv z X S p gh nl st SAt MU WM NLR HMC HML HLV HST HGD HNC.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6p.ds6p_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_strategy (dp_row X nl) st) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (G08, as ZdParamsU         ): the 60 field cases see only the facts they use (zr14: 21.3 s u
       over the whole context) *)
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
  - unfold DS6p.ds6p_pendA in *; cbn [set_strategy dp_row set_max_chain_length set_nice_match set_good_match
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
  disjoint_from W pv 112 -> disjoint_from W S DS6p.ds6p_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  DS6p.ds6p_scalars m S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m S ds' ->
  DS6p.ds6p_prevA m' p ds' -> DS6p.ds6p_headA m' p ds' -> DS6p.ds6p_pendA m p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds ->
  arr_len (ds_prev ds') = arr_len (ds_prev ds) -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesP ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DS DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [eapply fields_munch; [exact SC' | exact DS6p.ds6p_layout_within | exact MU | exact DS | lia | unfold DS6p.ds6p_SIZE; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR' | exact MU | eapply disjoint_from_sub; [exact DS | lia | lia | lia] | lia | lia]|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6p.ds6p_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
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
  DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' ->
  DS6p.ds6p_prevA m' p ds' -> DS6p.ds6p_headA m' p ds' -> DS6p.ds6p_pendA m p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds ->
  arr_len (ds_prev ds') = arr_len (ds_prev ds) -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesP ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z ds' S p gh.
Proof.
  intros m m' L HA pv z ds ds' S p gh W SAt MU WM DZ DW DB SC' AR' PA' HD' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [exact PA'|]. split; [exact HD'|].
  split; [unfold DS6p.ds6p_pendA in *; rewrite EB in PB' |- *; eapply arr_munch; [exact PB' | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** matches := 0 (dpp_fin1a0's store) *)
Lemma srep_set_matches0 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> munch [(S + 5928, S + 5932)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_matches X 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HMT.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6p.ds6p_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_matches X 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - cbn [disjoint_from]. split; [lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [lia | exact I]].
  - (*             speed (G08, as ZdParamsU         ): the 60 field cases see only the facts they use (zr14: 21.3 s u
       over the whole context) *)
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
  - unfold DS6p.ds6p_pendA in *; cbn [set_matches ds_pending_buf].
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
  unfold DS6p.ds6p_prevA, MemRel.cells in *. unfold twin16, norm16. cbn [ds_prev set_prev]. rewrite arr_len_init.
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
     (ZdParamsRawP.slide_postP), so the write set has the 4 bytes at S + 5960 and the lemma takes that cell; the
     scalars are redone by fields_upd (cell 59 from the slid cell, the other 59 untouched) *)
  intros m m' L HA pv z X S p gh SAt MU WM RH RP CH CP HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6p.ds6p_SIZE in *.
  assert (WS0 : 0 < ds_w_size X) by (rewrite EWS; apply Z.pow_pos_nonneg; clear - WBR; lia).
  rewrite slide_hash_eq.
  eapply (srep_at_upd3s m m' L HA pv z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_zh A_zp A_zs EHL EPL. repeat split; lia.
  - cbn [disjoint_from]. 

clear - A_wh A_wp A_sw EHL EPL. repeat split; lia.
  - cbn [disjoint_from]. clear - A_hb A_pb A_sb EHL EPL. repeat split; lia.
  - clear - SC MU HSL A_sh A_sp EHL EPL S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed (G08, as ZdParamsU): do 60 as three sentences (zr14: 4.0 s u) *)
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
  - unfold DS6p.ds6p_prevA, MemRel.cells. cbn [ds_prev set_prev set_slid]. rewrite DeflateInvHash.slide_hash_loop_len.
    intros i Hi. rewrite (slide_loop_get (ds_prev X) (ds_w_size X))
      by first [clear - EPL WS0 Hi; lia | intros j Hj; apply RP; clear - EPL Hj; lia].
    apply CP. clear - EPL Hi. lia.
  - unfold DS6p.ds6p_headA, MemRel.cells. cbn [ds_head set_prev set_head set_slid]. rewrite DeflateInvHash.slide_hash_loop_len.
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
  - unfold dsizesP in *. cbn [ds_prev ds_head set_prev set_head set_slid]. rewrite !DeflateInvHash.slide_hash_loop_len. exact DZ.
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
     (ZdParamsRawP.dpp_slid1a0), so the write set has the 4 bytes at S + 5960 and the lemma takes that cell *)
  intros m m' L HA pv z X S p gh SAt MU WM CL CR HSL.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  assert (HS0 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6p.ds6p_SIZE in *.
  unfold clear_hash, NIL. cbn [ds_head ds_hash_size set_head].
  eapply (srep_at_upd2 m m' L HA pv z z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_wh A_sw EHL HS0. repeat split; lia.
  - cbn [disjoint_from]. clear - A_ph A_sp EHL HS0. repeat split; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; clear - A_zh A_zs EHL HS0; repeat split; lia].
  - clear - SC MU HSL A_sh EHL HS0 S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' 
C
.

    do 20 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed (G08, as ZdParamsU): do 60 as three sentences (zr14: 4.0 s u) *)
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

    destruct k
; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh EHL HS0 S0 SH; repeat split; lia | lia | lia].
  - unfold DS6p.ds6p_pendA in *. cbn [ds_pending_buf set_head set_slid].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; clear - A_hb A_sb EHL HS0; repeat split; lia
                      | clear - DIv; unfold dsk_inv in DIv; lia | right; clear - DIv; unfold dsk_inv in DIv; lia | reflexivity].
  - unfold DS6p.ds6p_headA, MemRel.cells. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set.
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
  - unfold dsizesP in *. cbn [ds_head set_head set_slid]. rewrite arr_len_fill, arr_len_set. exact DZ.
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
Lemma ds6p_matchesP : forall (m : mem) S p ds, DS6p.ds6p_scalars m S p ds -> MemRel.cell psegs m (S + 5928) 4 (ds_matches ds).
Proof. intros m S p ds H. exact (MemRel.fields_nth DPImg.psegs m S _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.

(** the Z_OK return through the epilogue, as the statement's zd_ret, with the earlier stores of the switch *)
Lemma ok_to_ret : forall (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    lo W Wa W' (m1 m3 : mem) (P Q' : mem -> Prop) ms,
  dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W' m3 P ms ->
  munch Wa m1 m3 -> wmono psegs m1 m3 -> sub_fp Wa (W ++ [(lo, bv_unsigned sp)]) -> sub_fp W' (W ++ [(lo, bv_unsigned sp)]) ->
  frm0 fc -> (forall m', munch W' m3 m' -> wmono psegs m3 m' -> P m' -> Q' m') ->
  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m1 0 Q' ms.
Proof.
  intros F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W Wa W' m1 m3 P Q' ms
    (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST' & HP)
    MUa WMa SA SB FRM HQ.
  unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
  split; [exact E|]. split; [exact FRM|]. split; [lia|].
  split; [apply (munch_trans _ m1 m3 m'); [eapply munch_weaken; [exact SA | exact MUa] | eapply munch_weaken; [exact SB | exact MU']]|].
  split; [exact (wmono_trans psegs m1 m3 m' WMa WM')|]. split; [exact MI'|]. split; [exact ST'|].
  exact (HQ m' MU' WM' HP).
Qed.

(* ===================================================================== *)
(** ** the switch's tails over srep_at *)

(** the state struct lies outside the image, so apart from configuration_table *)
Lemma state_apart_table : forall X S p, dsk_inv X S p ->
  S + 5968 <= AddrP.d_configuration_table \/ AddrP.d_configuration_table + 160 <= S.
Proof.
  intros X S p DIv. pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & _).
  unfold DS6p.ds6p_SIZE in IS. lia.
Qed.

(** + 0x1ac with the state represented: the row, the strategy, the return *)
Lemma dp_set_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s2' s3' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  0 <= nl <= 9 ->
  evt psegs (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 188, S + 212)] m
               (fun m' => srep_at m' L HA pv z (set_strategy (dp_row Y nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1b0))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS CTAB NLR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (state_apart_table Y S p DIv) as STB.
  pose proof (DS6p.ds6p_max_chain_length _ _ _ _ SC) as F1. pose proof (DS6p.ds6p_max_lazy_match _ _ _ _ SC) as F2.
  pose proof (DS6p.ds6p_level _ _ _ _ SC) as F3. pose proof (DS6p.ds6p_strategy _ _ _ _ SC) as F4.
  pose proof (DS6p.ds6p_good_match _ _ _ _ SC) as F5. pose proof (DS6p.ds6p_nice_match _ _ _ _ SC) as F6.
  unfold DPImg.psegs in F1, F2, F3, F4, F5, F6.
  apply cell_rw_C4 with (S := S) in F1; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F2; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F3; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F4; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F5; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  apply cell_rw_C4 with (S := S) in F6; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  eapply evt_mono.
  { exact (dpp_set m F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra' s1' s2' s3'
             lo S nl st j _ _ _ _ _ _ MI ST LOSP FR S0 SH SS NLR CTAB STB F1 F2 F3 F4 F5 F6). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & H1 & H2 & H3 & H4 & H5 & H6).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  repeat (split; [eassumption|]).
  exact (srep_set_row m m' L HA pv z Y S p gh nl st SAt0 MU WM NLR H1 H2 H3 H4 H5 H6).
Qed.

(** + 0x1e0 with the state represented: the strategy, the return *)
Lemma dp_same_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7 ra' s1' s2' s3' : word)
    (lo pv : Z) z Y S p gh st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  evt psegs (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 200, S + 204)] m
               (fun m' => srep_at m' L HA pv z (set_strategy Y st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1' a0 a1 (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1e4))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (DS6p.ds6p_strategy _ _ _ _ SC) as F4. unfold DPImg.psegs in F4.
  apply cell_rw_C4 with (S := S) in F4; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  eapply evt_mono.
  { exact (dpp_same m F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
             ra' s1' s2' s3' lo S st j _ MI ST LOSP FR S0 SH SS F4). }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST' & H4).
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  repeat (split; [eassumption|]).
  exact (srep_set_strategy m m' L HA pv z Y S p gh st SAt0 MU WM H4).
Qed.

(** + 0x1a0 with the state represented: matches := 0, then dp_set_srep *)
Lemma dp_fin_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a2 a3 a4 a5 a6 a7 ra' : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) -> ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  0 <= nl <= 9 ->
  evt psegs (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(S + 5928, S + 5932); (S + 188, S + 212)] m
               (fun m' => srep_at m' L HA pv z (set_strategy (dp_row (set_matches Y 0) nl) st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 (S + AddrP.o_deflate_state__matches))
             a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 st) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x1a4))) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros SAt MI ST LOSP FR SS CTAB NLR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct WRb as (WS1 & _).
  pose proof (state_apart_table Y S p DIv) as STB.
  pose proof (ds6p_matchesP _ _ _ _ SC) as FM.
  apply cell_rw_C4 with (S := S) in FM; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  pose proof (proj1 ST) as LO0.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  eapply (dpp_fin1a0 _ m F fc ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
            s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S nl st _ MI S0 SH FM).
  intros m3 MI3 MU3 WM3 HMT3.
  pose proof (srep_set_matches0 m m3 L HA pv z Y S p gh SAt0 MU3 WM3 HMT3) as SAt3.
  pose proof (rw_cells_transport psegs _ m m3 _ _ FR MU3 WM3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS LOSP SPR; repeat split; lia)) as FR3.
  assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -48)).
  { eapply stk_transport_disjoint; [exact ST | exact MU3 | exact WM3 |]. cbn [disjoint_from]. clear - SS LOSP. repeat split; lia. }
  pose proof (ro_cells_transport psegs _ m m3 _ _ CTAB MU3
                ltac:(cbn [disjoint_from]; simpl_sizes; clear - STB; repeat split; lia)) as CT3.
  eapply evt_mono.
  { exact (dp_set_srep L HA m3 F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7 ra'
             (Z_to_bv 64 (S + AddrP.o_deflate_state__matches)) (Z_to_bv 64 nl) (Z_to_bv 64 st) lo pv z (set_matches Y 0) S p gh nl st j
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
  dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m P ms -> sub_fp W W' ->
  (forall m', P m' -> P' m') -> dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W' m P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP) SB IMP.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_weaken; [exact SB | exact MU]|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST|]. exact (IMP _ HP).
Qed.

Lemma ok_post_pre : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W W1 W2 (m m2 : mem) (P : mem -> Prop) ms,
  dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W2 m2 P ms -> munch W1 m m2 -> wmono psegs m m2 ->
  sub_fp W1 W -> sub_fp W2 W -> dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m P ms.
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

(** + 0xdc, the switch over srep_at: the level unchanged, the strategy alone (+ 0x1e0); else from level 0 with matches,
    slide_hash (matches 1, back at + 0x114, on to + 0x1a0) or CLEAR_HASH (matches 2, memset back at + 0x1a0), then
    matches := 0; the row at + 0x1ac *)
Lemma dp_sw_srep : forall L HA (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s1r a0 a3 a4 a5 a6 a7 ra' s2r s3r : word)
    (lo pv : Z) z Y S p gh nl st (j : list byte),
  srep_at m L HA pv z Y S p gh -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev Y) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head Y) <= lo \/ bv_unsigned sp <= DSLayout.p_head p) ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  0 <= nl <= 9 -> 0 <= ds_matches Y <= 2 ->
  (forall i, 0 <= i < ds_hash_size Y -> 0 <= arr_get (ds_head Y) i < 65536) ->
  (forall i, 0 <= i < ds_w_size Y -> 0 <= arr_get (ds_prev Y) i < 65536) ->
  evt psegs (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (dp_W S p Y) m
               (fun m' => srep_at m' L HA pv z (DeflateParams.deflateParams_switch Y nl st) S p gh))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1r a0 (Z_to_bv 64 nl) (Z_to_bv 64 st)
             a3 a4 a5 a6 a7 s2r s3r s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0xdc))) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdParamsP ()) [] "#[0Wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp%dp%ep%fp%gp%hp%ip%jp%kp%lp%mp%np'2p'3p'4p'5p'6g0000g000NS10g0010O1pB1!s;%2=S11Q10Q11!s</[S12g003>S13g003\S14Q!s%1g004AS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<!t0$2Q13Q!sK%=O1S1>O1S1?!tC%S1@g004fQ!t>$5RS1A!t5$!t,&BO1Q1<O2!sk'9O1!s8$!s%~!s%&1Q11g0067g007IS1C!s6%8i!sA%!s4%:2S1DQ!uG%Eg00:RS1Ff]f_f^f8f7f6f5f4f3O9g00;_S1Gg00<bS1Hf^O2g00=iS1IQ1Hf_f;g00>jS1Jg00?GS1KQ1;f[!sL$@1S1L!wL1A!v@+MO1S1NO1S1OO1S1PO1S1QO2O4g00@OS1RQ1Jf<g00@kS1SQ!sG%TO2Q!t0%\O2!t2$AIS1UQ1HfaQ1J!sB&]O2Q1Q!sE$BNS1Vg00BnS1Wg00D2S1Xg00E6S1YQ!s%7g00EUS1Z!tt%[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1af4O2Q1VQ!t&$F4S1bfTO1!s8%Q1bfU!s3/V!s3/W!s3/^O1g00G8S1cQ1WO1O3!s$-4g00GXS1dQ!v2%:Q1S!vs4!s+/AQ1BO1S1eO1S1fO1S1g!uC%hO1!s$,S1iO2f>O2!s}$!vV$^O2f:O2O2Q!t;'g00H2S1jf:!tp$I8S1k!tM'!x6&lg00IUS1m!yp%JgS1nf<O1O2O2O2f?!t//_O2Q!ss%!t43L?S1of;O1Q1kQ1lQ!su'MES1pf=!su+@!su/`O2Q!s\%!x{&N]S1qQ1Hfe!vB1A!vN4!s%/!z>$r!v:/!s$1S1s!wq'XQ!yL:!s%~!s%~!s%~!s%~!s%iaO1S1tO1S1u!xi=!s$US1v!sKE!s$~!s$~!s$'S1wg00ObO2Q!#4^'S1xO4g00Q<S1yQ1Rg00QWS1zf;!}g$f;!}G$AQ!#<f${O1S1|!~b%y!~-$zg00R5S1}f@O1!~B&!s2$Q1l!sN%1!sQ+f0O2S1~g00SPS20f0g00SlS21fB!#3_&!s{,UIS2!sd%pfCO1f1O3S23O2Q20Q23!#6I3!s%5:!ui$24!uz22!#5U$26O2O2!#>Q$i201ipB1120!t}'~Q!tn&V[S27fC!tn2Q!ti&nfD!ti'8!ti&8Q!t%/!s|%f<Q1FfjflfkfEfDfCfBfAf@O9Q1yg00X5S29!uH-!#8_-!#5L-!#5a4!uB&:!uR';O1S2<O!xl92=!vT7!s~42;!sf9O1S2>fkfFfCfEO6!u1%Y?S2?!#8@$YYS2@fBO1fFO3Q1yQ20Q1zfC!vU%!sL'Z_S2AfC!tX$7O1S2BO2Q1z!sX%!#;n$Cg00[?S2CQ1l!z<'MO1S2DO1S2EO2S2FO2Q!sF,:O1S2GO2S2H!t;$g00[\S2Iflg00\fS2J!wm$A!t3$g00^@S2KfkfCfBg00_PS2LfDfAO2O4!sG%`kS2M!sG$D!sZ'b:S2NfDO1!s5%cQS2O!s5,daS2P!s5,enS2Q!s5,g=S2RfkfB!su,hMS2S!s91i[S2T!s91jiS2U!s91l7S2Vg00mJS2Wfm!yc%O5!sC%nTS2Xfk!s;&!uC&o`S2Y!w|$BfDO4g010oS2Z!sK&3!#=6$!s$Ag012<S2[Q1Hg013<S2\fkfjfifhfgfffbfaf`f_f^f]f\f[fZfYfXfWfHg014SS2]!t;$EO3flQ1@Q1Ff0fofnfHfGg015`S2^fFfBfAO3!|-%O9i212m'pB0121OFg017FS2_g018GS2`fKg019HS2aQ1;!#Dn+hO!#Dn$O2!te$efdfcQ!sJ$fDO2S2bfRfQ!s7&AO2!s0&@O2fPfOfNfMfLfJfI!u>4VfUfTfSOOfk!sZ%!#@43!}W/A!|f1AQ2!z_$c!|Q%dO1S2e!s2%fO1S2g!|w42S2hfjg019nS2iQ1<O1S2jflg01:PS2kQ1HO1O7O3f=Q29Q2=Q2>fmfHfEfG!}O$!||%Q2@fEO1fI!}E/F!}E-Q2AfFQ!}86FQ!|p%!|]%Q2IfoQ2JfGO1!zG&Q2KfnfFfEQ2LfGfD!|I&Q2M!s=$G!sK&NfG!{j$Q2O!s0+P!s0+Q!s0+Rfn!u2$!s\%S!s40T!s40U!s40VQ2WfpfGfFfE!{j$Q2Xfn!s6&!t_%YfIfF!sY$4Q2Z!sA&!{[H!vE-@fFO1fJ!vf/G!vf2G!vf7G!vf4pQ2JfHO1fE!vf+ofGfFQ2LfHfE!vf-ofGfH!vf+H!vf+!s0'P!s0+Q!s0+RfofF!s\+S!s40T!s40U!s40!vf$qfHfGfF!vf+o!s6&!vf'J!v[$H!vf%!sA%!vfFQ2[Q1HQ2\!~O$mflfkfj!}R'!#3?3LQ2]!t&$IO3fp!#32'sfrfLfKQ2^fJ!x/%fIfHfGO9!#3#&Q2_Q2`fOQ!~p2l!~p,!#4_'!~U&HO2S2lfVfU!s7&EO2Q2bfTfSfRfQfP!~o$!#519OOfoQ2hfnQ2jfpQ!}J/0!yL,HO1fL!yL/J!yL2J!yL7J!yL4sQ2JfKO1!ww+KfrfJfIQ2LfKfH!yL-rfJfK!yL+K!yL+!s0'P!s0+Q!s0+RfrfI!s\+S!s40T!s40U!s40!yL$tfKfJfI!yL+r!s6&!yL'MfJ!sY$!yL$!sA%!yLG!vP+K!vP2K!vP7K!vP4tQ2JfL!#5S,KfsfKfJQ2LfLfI!vP-sfK!wj+NfL!vP+!s0'P!s0+Q!s0+RfsfJ!s\+S!s40T!s40U!s40!vP$ufLfKfJ!vP+s!s6&!vP'N!vE$L!vP%!sA%!vPD!|t,sfrfqfp!||$!#=7+!||1PQ2]!t$$MO3ft!|t+wfvfPfOQ2^fN!wo%fMfLfK!|t4S!|t3p!|t,!~D+!|c&LO2S2mfZfY!s7&IO2Q2l!#<E,RfQ!~n;OOfsQ2hfrQ2jft!|t3!y6$M!y62N!y67N!y64wQ2JfO!}U-KfvfNfMQ2LfOfL!y6-vfNfO!y6+O!y6+!s0'P!s0+Q!s0+RfvfM!s\+S!s40T!s40U!s40!y6$x!#?q$!y6+v!s6&!y6'QfN!sY$!y6$!sA%!y6E!vA/O!vA7O!vA4xQ2JfPO1fM!vA+wfOfNQ2LfPfM!vA-wfOfP!vA+P!vA+!s0'P!s0+Q!s0+RfwfN!s\+S!s40T!s40U!s40!vA$y!#C6$!vA+w!s6&!vA'R!v6$P!vA%!sA%!vAB!|O,wfvfuft!|W$!#:O+!|W1TQ2]!s~$QO3fx!|O+{fzfTfSQ2^fR!w^%fQfPfO!|O4W!|O3t!|O,!}w+!|>&PO2S2nf^f]!s7&MO2Q2m!#:',VfU!~I;OOfwQ2hfvQ2jfx!#:E8AfQ!y#7R!y#4{Q2JfSO1!wR+Kfz!#Gw$LfSfP!y#-zfRfS!y#+S!y#+!s0'P!s0+Q!s0+RfzfQ!s\+S!s40T!s40U!s40!y#$|!#=J$!y#+z!s6&!y#'UfR!sY$!y#$!sA%!y#C!v#+S!v#4|Q2JfTO1fQ!v#+{fSfRQ2LfTfQ!v#-{fSfT!v#+T!v#+!s0'P!s0+Q!s0+Rf{fR!s\+S!s40T!s40U!s40!v#$}!#@M$!v#+{!s6&!v#'V!ut$T!v#%!sA%!v#@!{~,{fzfyfx!|-$!#9Y+!|-1XQ2]!s|$UO3f|!{~'p+01@f~fXfWQ2^fV!wE%!#Mi%!|%3[!|%3x!|%,!}Q+!{p&TO2S2ofbfa!s7&QO2Q2n!#98,ZfY!}{;OOf{Q2hfzQ2jf|!|%2!xh%U!xh3!u@$Q2JfWO1!w>+Kf~!#Ds$LfWfT!xk-~fVfW!xk+W!xk+!s0'P!s0+Q!s0+Rf~fU!s\+S!s40T!s40U!s40VQ2Wp+01A!#<E$!xn+~!s6&!xn'YfV!s\$!xn$!sA%!xnA!un+AQ2JfXO1fU!un'!xF%WfVQ2LfXfU!uq,!s@'X!ut+X!ut+!s0'P!s0+Q!s0+R!s_%V!s_+S!s73T!s73U!s73!v$'B!#?I$!v$'!sM%!s9%!v''!ux%X!v'%!sA%!v'>!{q+!{6'}f|!{|$!#8~+!{|1\Q2]!s}$YO3!v`%!{w-Dp+01Cf\f[Q2^fZ!wP%!#Jz%!{z3_!{z3|!{z,!}M+!{i&XO2S2pfffe!s7&UO2Q2o!#8c,^f]!}w;OO!{H&hf~Q2j!xe&!#9'0!x{$CQ2JfZO1!z>+!x{$C!#Cm$Lf[fX!x{1CfZf[!x{+[!x{+!s0'P!s0+Q!s0+!x{$CfY!s_+S!s73T!s73U!s73!x{'E!#;s$!x{/C!s9&!x{']fZ!s_$!x{$!sA%!x{?!uk+Df[fZQ2Lf\fY!uk1Df[f\!uk+\!uk+!s0'P!s0+Q!s0+!uk$DfZ!s_+S!s73T!s73U!s73!uk'F!#>b$!uk/D!s9&!uk'^!u`$\!uk%!sA%!uk<!{f0!z}%p+01Bp+01Ap!{z&!#8r+!{z1`Q2!#SF$]!{r%E!{r/Hp+01Gf!{O$^f^!wB%!#Ix%!{r3c!{r2!tL$!{u+p!}Q/!{g&\O2S2qfjfi!s7&YO2Q2p!#8Z,bfa!}{;!{x%DQ2h!ug$!{{&E!{{3!xx$Ff]f\Q2Lf^f[!xx1Gf^f_!xx+_!xx+!s0'P!s0+Q!s0+!xx$Gf]!s_+S!s73T!s73U!s73!xx'I!#;W$!xx/G!s9&!xx'a!~v$_!xx%!sA%!xx=!uO+Hf_f`!uO+`!uO+!s0'P!s0+Q!s0+!uO$Hf^!s_+S!s73T!s73U!s73!uO'J!#>&$!uO/H!s9&!uO'b!uD$`!uO%!sA%!uO:!{G0!zR%p+01Fp+01Ep!#7Z+!#8H+!{R1dQ2]!t0$a!{J%I!{J/Lp+01K!#h_$^fb!w#%!#Hs%!{J3g!{J6E!{J0!}58!{E&`O2S2rfnfm!s7&]O2Q2q!#86,ffe!}_;!{V%H!{V&G!{V&I!{V3!xk$Jfafb!xk+c!xk+!s0'P!s0+Q!s0+!xk$Kfafc!xk/!s7/T!s73U!s73!xk'M!#:q$!xk/K!s9&!xk'e!~:$c!xk%!sA%!xk;!u<%d!u<+!s0'P!s0+Q!s0+!u<$Lfbfd!u</!s7/T!s73U!s73!u<'N!#=1$!u</L!s9&!u<'f!u1$d!u<%!sA%!u<8!{#0!z/%!wn$p+01Ip!{;0!#7a5!{;1hQ2]!t:$e!{3%M!{3/Pp+01O!#dz$^!#r^$O3!#G}%!{33k!{36I!{30!|y8!zz&dO2S2!z\$!s7&aO2Q2r!#7I,jfi!}H;!{3%L!{3&K!{3&M!{33Nff!xd+g!xd+!s0'Q!s0+!xd$Ofefg!xd/!s7/T!s73U!s73!xd'Q!#9s$!xd/O!s9&!xd'i!}^$g!xd%!sA%!xd9!u0%h!u0+!s0'Q!s0+!u0$Pfffh!u0/!s7/T!s73U!s73!u0'R!#<#$!u0/P!s9&!u0'j!t}$h!u0%!sA%!u06!zl0!yh%p+01N!wj$p!{$0!#7-7p!{$:lQ2]!tD$i!zx%Q!zx/!u^$S!#b~$^!#nG$O3!#F{%!zx3o!zx6M!zx0!|r8!zg&hO2S2tfvfu!s7&eO2Q2s!#6k,nfmp!}AF!{+%P!{+&O!{+&Q!{+3Ofj!xp+k!xp+k!xp/Sfifk!xp/!s7/T!s73U!s73!xp'U!#9?$!xp/S!s9&!xp'm!}M$k!xp%!sA%!xp7!t|%l!t|+l!t|/Tfjfl!t|/!s7/T!s73U!s73!t|'V!#;?$!t|/T!s9&!t|'n!tq$l!t|%!sA%3!zl@!vJ%p+01!tx$Qp!{$0!#6s;!{$CpQ2]!tN$m!zx%U!zx/!u0$W!#aO$^!#lK$O3!#E{%!zx3s!zx6Q!zx0!|~8!zg&lO2S2ufzfy!s7&iO2Q2t!#6X,rfqp!}MR!{+%T!{+&S!{+&U!{+3Pfn!x|+o!x|/Wfmfo!x|/!s7/T!s73U!s73!x|'Y!#9-$!x|/W!s9&!x|'qfn!s_$!x|$!sA%3!zx8Qfp!tp/Xfnfp!tp/!s7/T!s73U!s73!tp'Z!#:z$!tp/X!s9&!tp'r!te$p!tp%!sA%3!zl>!u\%p+01V!w:$p!{$0!#6s;!{$BftQ2]!tL$q!zl%Y!zl/!tG$[!#`:$^!#jh$O3!#E9%!zl3w!zl6U!zl0!|~8!z[&pO2S2vf~f}!s7&mO2Q2u!#6@,vfup!}M^!zx%X!zx&W!zx&Y!zx3Qfr!x|/[fqfs!x|/!s7/T!s73U!s73!x|']!#8|$!x|/[!s9&!x|'ufr!s_$!x|$!sA%3!zl6!td$\frft!td/!s7/T!s73U!s73!td'^!#:d$!td/\!s9&!td'v!tY$t!td%!sA%3!z`<!yD%p+01Z!vz$p!zt0!#6g;!ztBfxQ2]!tJ$u!z`%]!z`/`p+01_!#^x$^!#iJ$O3!#Df%!z`3{!z`6Y!z`0!|r8!zO&tO2S2wp!yq+!s=&qO2Q2vp!#6$2zfyp!}M^!zl%\!zl&[!zl&]!zl3!vm$^ftfv!x|/_fufw!x|/!s7/U!s73!x|'a!#8f$!x|/_!s9&!x|'yfv!s_$!x|$!sA%3!z`4!tQ$`fvfx!tQ/!s7/U!s73!tQ'b!#:;$!tQ/`!s9&!tQ'z!tF$x!tQ%!sA%3!zM:!y1%!v@$!v[$p!za0!#6H;!zaBf|Q2]!tH$y!zM%a!zM/dp+01c!#]M$^!#g{$O3!#D/%!zM2p!#UC+!zP0]!zP0!|b8!z9&xO2S2xp!yU+!s=&uO2Q!zg%!#5d7f~f}p!}F^!zY%`!zY&_!zY&a!zY3!t,$bfxfz!xu/cfyf{!xu/!s7/!xu'e!#8B$!xu/c!s9&!xu'}fz!s_$!xu$!sA%3!zF2!t>$dfzf|!t>/!s7/!t>'f!#9\$!t>/d!s9&!t>'~!t3$|!t>%!sA%3!z38!xo%!ur$!v5$p!zG0!#5s;!zGFAQ2]!tI$}!z6%e!z6/!wR$gp!#\3,^!#fE$O3!#C?%!z<6D!z<6a!z<0!|Q8!y}&|O2S2yp!y8+!s=&yO2Q!zS%!#54;!zK,!};[!zB%d!zB&c!zB&e!zB3!sv$ff|f~!xq/g!{f%@!xt2ip!#7e&!xw/g!s<,!xz&p+01B!|S'@!y$$!sJ,3!zA0!t=$hf~p+01A!t=2!#qM$!s`&!t@/h!s?0!tC-C!s:&!st%!tF'!sP+3!zL6!y,,fp+01ep!z`0!#5r;!z`FEQ2!s[$!tM%p+01B!zU%i!zU/lp+01kp!#[U,!t=$C!vJ%p!#C$1!za6H!za6e!za0!}#8!s\%!t%$O2S2zp!yZ+!zd&}O2Q!z{%!#5?;!zs,!}l[!zd%h!zd&g!zd&i!zd3!sg$!x},C!y?2mp!#7k0!yB/k!sB3!yE-Fp!|y0D!yH+!sV/3!zl-!t?'np!#910!t?/l!sB3!t?-G!t'1E!t?+!sV/3!zb4!y:,!v=%p!zv0!#6I;!zvFI!zb&!tN,F!z3%m!zb-2!zg$op!#[?,!t%$!#e6,!s[%!#B|-!zh6L!zh6i!zh0!}C8!zh,EO2S2{p!y^+!s@,BO2Q!{&%!#5h;!zz,!~3[!zk%l!zk&k!zk&m!zk3!y;&!vT%!#7~,!y;/!vk$!#8G,!y;/J!s^1H!y;+!sV/3!zR+X!t:+!#9D,!sv/K!sb1I!sv+!sV/3!z11!xa-!{R$!|p$!zE,!#6-;!zEFM!z1&!tL,J!yT$21!z1/4p+02!#kV$p!yQ%!sm$!#dS,!z1%!#BT-!z16P!z16m!z10!|j8!yo,IO2S2|p!x|+!s@,FO2Q!zK%!#55;!z@,!}Z[!z1$20!z1&o!z1%21!z13!xr$!uE$!#7H,!xr/N!sB1L!xr+!#7},!xr$!sX+O!sD1M!sX+!#8\,O3!yJ0!wz+!tY$21!y^1!#4n;!y^FQ!yJ&!tJ,N!yJ%5!yJ/8p+027p!#Y-,!v|$!u@$!uY'p!#A\1!yJ6T!yJ521!yJ/!|'9!y0,M!yp%!x:%!s=,JO2Q!ya%!#3i;!yV,!|p[!yG%4!yG%23!yG&5!yG3!tP$!vD$!v',O!xQ+!#6=,!sU%Zp!#6X0!#<n$!$D#%!%-~$!$po%}g01;XS2~p+01R!$u?&!s5+!$uB'!sd+zg01=0S30!sW0!s5+Q!$vC,!sW,>IS31!sW1!s5'Q1SQ18O1S32!s_6?eS33!s_,20Q!s5+!$p5%32O2S34!sb+!s_&A?S35!t@-!$Fr%Q!s;+g01B^S36!sJ+g01D9S37!s[4zg01E]S38!s@1!sC,G9S39!ts19!ts1!$rJ$2cO1S3:O1S3;O2S3<!u'-!t++g01HVS3=!t;0!$L?&Q!}G%P!w_&!$LG'!sF,o!sF81d!sL$0Q1!#<b$!wJ%!#3b$Qg01J5S3>O2S3?!$x2%!sE$!$z#C!$m+02DO1S3@O1!s$?S3A!tP&!uq,?!vD01fO1S3BO1S3CO2S3D!sO&!u9,g01KBS3E!ua&!uC'Q!s8+!%0z&1LJS3F!vh+O2S3G!uW-3A!sY,!t^/GQ!tC6!wA,!t>+!wS-!%2@+Q!#3j$!t?&O2S3H!tA1!sn-!tA,H!tA9o!tA4o!tA8p!tA2I!tA2o!tA6IQ!vy9MdS3J!vy4J!vy3O1S3K!vy0L!vy2J!tC6L!tC,!|N,PPS3M!sq+!sN$!s5'Q!{o-O!}H0QnS3N!s[1!s5'!|[,O2!s$O!#;c/9!#:@/26p+025p!#;|&!#BM@!#;|@V!#;c%!#?^+S!#;c$:!#;c-=p+02<p!#9e'!#;c%Tp!#7{,p!#@Q0!#;c6Y!#;c56O!#;c-!uK,!#>I,!#;L+RO2S3!#^^$p!#^[$!s@'OO2!s3,N!#<2$!#AU;!#<++!vEK!#<12!#;p$9!#;p%8!#;p%:!$R>2!y8$2}!#:a%TO!#:p/T!#:p7!#:\%UO!#:k/U!#:k7!#:W%!sR,!s5'Q!#:^4!#:J%!sR%!#:Y'!sR$!#:N0!#:4%!s{&!#:I0!sU$6!sE,!#:?$!sQ0z!{W&!s;,!s>+9!tO1!s5'Q!#9r5U!||+!sn+!#9m1S!#9mAS!#9mATO!#9m,TQ!#9h$P!#3</!sM&!ti,P!#5o7!#7]$SO!#8J2S!#4O&Q!#8E$!u@$O2S3Q!#8E6S!#3\/3Q!#8E=!t9/!v'-!#8E3!t?&O2S3R!#8E6!tA2R!#8E=!tA0o!tA8p!tA2S!#8E6!tA2S!vo9J!vo4J!vo2K!vo0T!#8;6!t92T!#8;3!#8#%!|L,!s5'!z8/O!{?/N!sV1!s5'!{X/!s$O!t[1!~F$VO!~U0V!~U?!sR,!s5'!~U=!sR%!~U+V!~U<!s{&!~U1V!~U+!sE%!~U%!sQ0!~U'!s;,!~U1!tO,!s5'!~U7V!wC+!sn+!~U2T!~UBT!~UBUO!~U-U!~U&U!~U4U!ti/U!~U>TO!~U3T!~U2V!zd'V!~U7T!zd1V!~U>!t9/!v'-!~U4!t?&O2S3W!~U7!tA2W!~U>!tA0o!tA8p!tA2X!~U7!tA2X!~U>!vo0J!vo2K!vo0Y!~U7!t92Y!~U;!|L,!s5'!z8/O!{?/N!sV1!s5'!{X/!s$M!#C^/!#B6'2;p+02:p!#Cr/!#Xa@!#Cr@Z!#C^%!#Uu+W!#C^$>!#C^-Ap+02@p!#[}'!#C^%Xp+!#]&&!#C^$!#Vh,!#C^6]!#C^5:O!#C^-!#F?7!#C7+VO2S3!tQ$!#BG$!s@,SO2Q!#Cx$!#Wb;!#Cc'!#G/[!#CT$=!#CT%<!#CT%>!#CT7!#7Q'XO!#7Q/X!#7Q>YO!#7Q/Y!#7Q>!sR%!#7Q'Y!#7Q;!s{&!#7Q0Y!#7Q'!sE%!#7Q$!sQ0!#7Q&!s;,!#7Q0!tO,!s5'!#7Q6Y!|?+!sn+!#7Q1W!#7QAW!#7QAXO!#7Q,X!#7Q%[!#7Q3X!ti/[!#7Q=WO!#7Q2W!#7Q1Y!#3`&\!#7Q6W!#3`0\!#7Q=!t9/!v'-!#7Q3!t?&O2S3]!#7Q6!tA2]!#7Q=!tA0o!tA8p!tA2^!#7Q6!tA2^!#7Q=!vo0J!vo2K!vo0_!#7Q6!t92_!#7Q:!|L,!s5'!z8/O!{?/N!sV1!s5'!{X/!s$M!tY1!}p$ZO!~#0Z!~#?!sR%!~#+Z!~#<!s{&!~#1Z!~#+!sE%!~#%!sQ0!~#'!s;,!~#1!tO,!s5'!~#7Z!vm+!sn+!~#2X!~#BX!~#BYO!~#-Y!~#&`!~#4Y!ti/`!~#>XO!~#3X!~#2Z!z6'a!~#7X!z61a!~#>!t9/!v'-!~#4!t?&O2S3b!~#7!tA2b!~#>!tA0o!tA8p!tA2c!~#7!tA2c!~#>!vo0J!vo2K!vo0d!~#7!t92d!~#;!|L,!s5'!z8/O!{?/N!sV1!s5'!{X/!s$K!#BP/!#A$'2?p+02>p!#Bd/!#_I;!#BdE^!#BP%!#w#+[!#BP$B!#BP-Ep+02Dp!#]4'!#BP%\p+!#],&!#BP$!#wr,!#BP6a!#BP5>O!#BP-!#E17!#B6+ZO2S3ep!#AC'!s@,WO2Q!#Bj$!#^=;!#B_'!#Ey[!#BP$A!#BP%@!#BP%B!#BP;1p+01\O!#6{/\!#6{>]O!#6{/]!#6{;!sO%1!#6{0]!#6{'!sE%!#6{$!sQ0!#6{&!s;,!#6{0!tO,!s5'!#6{6]!{i+!sn+!#6{1[!#6{A[!#6{A\O!#6{,\!#6{%f!#6{3\!ti/f!#6{=[O!#6{2[!#6{1]!#32&g!#6{6[!#320g!#6{=!t9/!v'-!#6{3!t?&O2S3h!#6{6!tA2h!#6{=!tA0o!tA8p!tA2i!#6{6!tA2i!#6{=!vo0J!vo2K!vo0j!#6{6!t92j!#6{:!yw&R!s5,!z8/O!{?/N!sV1!s5'!{X/!s$K!tW1!}B$^O!}Q0^!}Q<!sO%1!}Q1^!}Q+!sE%!}Q%!sQ0!}Q'!s;,!}Q1!tO,!s5'!}Q7^!v?+!sn+!}Q2\!}QB\!}QB]O!}Q-]!}Q&k!}Q4]!ti/k!}Q>\O!}Q3\!}Q2^!y`'l!}Q7\!y`1l!}Q>!t9/!v'-!}Q4!t?&O2S3m!}Q7!tA2m!}Q>!tA0o!tA8p!tA2n!}Q7!tA2n!}Q>!vo0J!vo2K!vo0o!}Q7!t92o!}Q;!yw&R!s5,!z8/O!{?/N!sV1!s5'!{X/!s$I!#AL/!#?|'2Cp+02Bp!#A`/!#]7;!#A`D1b!#AL%!#w2+_!#AL$F!#AL-Ip+02Hp!#[+'!#AL%`!vc$p!#B%'!$3w-!#AL6e!#AL5BO!#AL-!#D,7!#A2+^O2S3!y\$!#@?$!s@,[O2Q!#Af$!#@O$p!#\54!#A['!#Du[!#AL$E!#AL%D!#AL%F!#AL;!v2$`O!#6M/`!#6M;aO!#6M5a!#6M'!sE%!#6M$!sQ0!#6M&!s;,!#6M0aO!#6M/a!#6M8a!{;+!sn+!#6M1_!#6MA_!#6MA`O!#6M,`!#6M%q!#6M3`!ti/q!#6M=_O!#6M2_!#6M1a!~\'r!#6M6_!~\1r!#6M=!t9/!v'-!#6M3!t?&O2S3s!#6M6!tA2s!#6M=!tA0o!tA8p!tA2t!#6M6!tA2t!#6M=!vo0J!vo2K!vo0u!#6M6!t92u!#6M:!yw&R!s5,!z8/O!{?/N!sV1!s5'!{X/!s$I!sz-!|f$bO!|{6b!|{+!sE%!|{%!sQ0!|{'!s;,!|{1!s>%!|{+b!|{9b!ui+!sn+!|{2`!|{B`!|{BaO!|{-a!|{&v!|{4a!ti/v!|{>`O!|{3`!|{2b!y2'w!|{7`!y21w!|{>!t9/!v'-!|{4!t?&O2S3x!|{7!tA2x!|{>!tA0o!tA8p!tA2y!|{7!tA2y!|{>!vo0J!vo2K!vo0z!|{7!t92z!|{;!yw&R!s5,!z8/O!{?/N!sV1!s5'!{X/!s$G!#@H/!#>x'2Gp+02Fp!#@\/!#[/;!#@\D1f!#@H%!#s~+c!#@H$J!#@H-Mp+02Lp!#X|'!#@H%d!va$p!#@}'!$8J/!#@H5i!#@H5FO!#@H-!#C%7!#@-+bO2S3{p!#?;'!s@,_O2Q!#@b$!#Z,;!#@W'!#Cq[!#@H$I!#@H%H!#@H%J!#@H2!#5w,dO!#5w5e!#5w'eO!#5w+eO!#5w5!s;,!#5w0!s>%!#5w'e!#5w8e!ze+!sn+!#5w1c!#5wAc!#5wAdO!#5w,d!#5w%|!#5w3d!ti/|!#5w=cO!#5w2c!#5w1e!~-'}!#5w6c!~-1}!#5w=!t9/!v'-!#5w3!t?&O2S3~!#5w6!tA2~!#5w=!tA0o!tA8p!tA140!#5w6!tA140!#5w=!vo0J!vo2K!vo/41!#5w6!t921!#5w:!yw&R!s5,!z8/O!#5w3!sV,!s5'!{X/!s$G!sx'!|d'f!|d+fO!|d,!s2%1!|d1!s;,!|d1!s>%!|d+f!|d9f!uR+!sn+!|d2d!|dBd!|dBeO!|d-e!|d%42!|d4e!ti-42!|d>dO!|d3d!|d2f!xs'3!|d7d!xs13!|d>!t9/!v'-!|d4!t?&O2S44!|d7!tA24!|d>!tA0o!tA8p!tA25!|d7!tA25!|d>!vo0J!vo2K!vo06!|d7!t926!|d;!yw&R!s5,!z8/O!|d4!sV,!s5'!{X/!s$E!#?[/!#>3'2Kp+02Jp!#?o/!#Y>;!#?oD1j!#?[%!#q1+g!#?[$N!#?[-Qp+02Pp!#W3'!#?[%h!v_$p!#@8'!$4Q/!#?[5m!#?[5JO!#?[-!#B<7!#?A+fO2S47p!#>N'!s@,cO2Q!#?u$!#X<;!#?j'!#C+[!#?[$M!#?[%L!#?[%N!#?[5!#5`&h!#5`'hO!#5`+!s2%1!#5`0iO!#5`8!s>%!#5`'i!#5`8i!zN+!sn+!#5`1g!#5`Ag!#5`AhO!#5`,h!#5`%8!#5`3h!ti-48!#5`=gO!#5`2g!#5`1i!}o'9!#5`6g!}o19!#5`=!t9/!v'-!#5`3!t?&O2S4:!#5`6!tA2:!#5`=!tA0o!tA8p!tA2;!#5`6!tA2;!#5`=!vo0J!vo2K!vo0<!#5`6!t92<!#5`:!yw&R!s5,!z8/O!#5`3!sV,!s5'!{X/!s$E!sv-!s]$jO!|79!s>%!|7+j!|79j!t}+!sn+!|72h!|7Bh!|7BiO!|7-i!|7&=!|74i!ti-4=!|7>hO!|73h!|72j!xF'>!|77h!xF1>!|7>!t9/!v'-!|74j!zt,?!|77!tA2?!|7>!tA0o!tA8p!tA2@!|77!tA2@!|7>!vo0J!vo2K!vo0A!|77!t92A!|7;!yw&R!s5,!z8/O!|74!sV,!s5'!{X/!s$C!#>o/!#=G'2Op+02Np!#?'/!#We;!#?'D1n!#>o%!#>G$p+01k!#>o$R!#>o-Up+0!%Ad$!#UZ$!#>o%l!v]$p!#?L'!$0p/!#>o4!$jh&!#>o/NO!#>o-!#AP7!#>U+jO2S4!uG$!#=b$!s@,gO2Q4!#Vc@!#>~'!#B@[!#>o$Q!#>o%P!#>o%R!#WL8!xY$lO!#538mO!#53/m!#538m!yy+mO!#538k!#53Ak!#53AlO!#53,l!#53%C!#533!$m<+RQ4C!#53=kO!#532k!#531m!}B'D!#536k!}B1D!#53=!t9/!v'-!#533m!#3p+E!#536!tA2E!#53=!tA0o!tA8p!tA2F!#536!tA2F!#53=!vo0J!vo2K!vo0G!#536!t92G!#53:!yw&R!s5,!z8/O!#533!sV,!s5'!zr,O!#51AO!{x7nO!{x0n!{x9n!tf+!sV%!{x5l!{xBl!{xBmO!{x-m!{x&H!{x4m!ti-4H!{x>lO!{x3l!{x2n!x/'I!{x7l!x/1I!{x>!t9/!v'-!{x4n!z],J!{x7!tA2J!{x>!tA0o!tA8p!tA2K!{x7!tA2K!{x>!vo0J!vo2K!vo0!%&c7!t92L!{x;nO!{x0!z82O!{x4!sV,!s5'!zr,O!{vC!#>'-!#<['2Sp+02Rp!#>?/!#V5;!#>?E2!#>'%!#l7+o!#>'$V!#>'-Yp+0!%B3+21!#>'$!#<,$!#S{$!#>'$o!sq,!#>'65!#>'5RO!#>'-!#@d7!#=i+nO2S4Mp!#<v'!s@,kO2Q!#>E$!#U3;!#>:+!#ATZ!#>'$U!#>'%T!#>'%V!$/s;!tT$0O!#4t-20!#4t721!yb'21O!#4t8o!#4tAo!#4t@20O!#4t+20!#4t%N!#4t220!ti-4N!#4t=oO!#4t2o!#4t0!u@%O2S4O!#4t6o!}'1O!#4t=!t9/!v'-!#4t2!t?'O2S4P!#4t6!tA2P!#4t=!tA0o!tA8p!tA2Q!#4t6!tA2Q!#4t=!vo0J!vo2K!vo0R!#4t6!t92R!#4t9!yw'R!s5,!z8/O!#4t2!sV-!s5'!zr,O!#4tB!{J/2!t8+2O!{J8!|'$!{J>!sF5!{J2!v_+!s3$!{J&S!{J4!vF0S!{J=!}r&!{J-!tP%!{J-2!wY'T!{J6!sf%!t9,T!{J=!t90!v'-!{J42!z/,U!{J6!tA3U!{J=!tA1o!tA8p!tA2V!{J6!tA3V!{J=!vo1J!vo2K!vo0W!{J6!t93W!{J;2O!{J0!z82O!{J4!sV,!s5'!zr,O!{HA!#=>-!#;n+Wp+02Vp!#=R/!#T\;!#=RE6!#=>$!#ir,3!#=>$Z!#=>-!sI$!tX$!#RQ$!#=>%!%B1,!s[%!$&E-!#=>59!#=>5VO!#=>-!#?w7!#<|'2!x/$!u~$!#<1$!#=>+oO2Q!#=X$!#SZ;!#=M+!#@gZ!#=>$Y!#=>%X!#=>%Z!#TC4!xR%4!y4+4O!#4F83!#4FA3!#4FA4O!#4F,4!#4F%Y!#4F3!$GJ-4Y!#4F=3O!#4F23!#4F15!|U'Z!#4F63!|U1Z!#4F=!t9/!v'-!#4F35!#3'+[!#4F6!tA2[!#4F=!tA0o!tA8p!tA2\!#4F6!tA2\!#4F=!vo0J!vo2K!vo0]!#4F6!t92]!#4F:5O!#4F/5!z8+5O!#4F7!sV,!s5'!zr&!ur+!s$;Q!{+54!{+B4!{+B5O!{+-5!{+&^!{+45!u?-4^!{+>4!{+44!{+26!w;'_!{+74!w;1_!{+>4!{+44!{+86!yi,`!{+7!tA2`!{+>4!{+44!{+8!tA-a!{+7!tA2a!{+>4!{+44!{+2!vo+b!{+7!t92b!{+;6!{+16!{++6!{+96!{+16!{++6!{+A!#<J/!#:z+[p+02Zp!#<^/!#R{;!#<^E:!#<J%!#gM+7!#;m$^!#<J-ap+0!#;e$!$tg&^p!%:u0!s[%!$#4-!#<J5=!#<J5ZO!#<J-!#?'7!#<J+6O2S4cp!#;='!s@,3O2Q!#<d$!#Qy;!#<Y+!#?sZ!#<J$]!#<J%\!#<J%^!%jo2!#4$06!#4$A7!#4$A8O!#4$,8!#4$%d!#4$38!z;-4d!#4$=7!#4$37!#4$19!|7'e!#4$67!|71e!#4$=7!#4$37!#4$79!~e,f!#4$6!tA2f!#4$=7!#4$37!#4$7!tA-g!#4$6!tA2g!#4$=7!#4$37!#4$1!vo+h!#4$6!t92h!#4$:9!#4$09!#4$'9!#4$89!#4$09!#4$'9!#4$A!zb58!zbB9O!zb-9!zb&i!zb49!u^/i!zb>8!zb48!zb2!'uk%S4j!zb78!vq1j!zb>8!zb48!zb8:!yG,k!zb7!tA2k!zb>8!zb48!zb8!tA-l!zb7!tA2l!zb>8!zb48!zb2!vo+m!zb7!t92m!zb;:!zb1:!zb+:!zb9:!zb1:!zb+:!zb?!#;b/!#::+_p+0!#:7$!#;v+!#QG;!#;vE>!#;b%!#e++;!#;,$b!#;b-ep+02dp!$n},!tQ$!%4/,!s[%!#|#-!#;b5A!#;b5^O!#;b-!#>C7!#;H+:O2S4!zi$!#:U$!s@,7O2Q!#;|$!#PE;!#;q+!#?3Z!#;b$a!#;b%`!#;b%b!#;b;!{$$:!#3^A<O!#3^,<!#3^%o!#3^3!#gy-4o!#3^=;!#3^3;!#3^1!+%r%S4p!#3^6;!{m1p!#3^=;!#3^3;!#3^7!+'3'S4q!#3^6!tA2q!#3^=;!#3^3;!#3^7!tA-r!#3^6!tA2r!#3^=;!#3^3;!#3^1!vo+s!#3^6!t92s!#3^:=!#3^0=!#3^'=!#3^8=!#3^0=!#3^'=!#3^?!z@5=O!z@-=!z@&t!z@4=!u</t!z@><!z@4<!z@2>!vO'u!z@7<!vO1u!z@><!z@4<!z@8>!x},v!z@7!tA2v!z@><!z@4<!z@8!tA-w!z@7!tA2w!z@><!z@4<!z@2!vo+x!z@7!t92x!z@;>!z@1>!z@+>!z@9>!z@1>!z@+>!z@=!#:v/!#9N+cp+02bp!#;2/!#Os;!#;2EB!#:v%!#bd+?!#:A$f!#:v-ip+0!#7s$!$iS&^p!%,Y0!s[%!#xr-!#:v5E!#:v5bO!#:v-!#=W7!#:\+!}$$yp!#9i'!s@,;O2Q!#;8$!#9y$p!#Nq4!#;,+!#>GZ!#:v$e!#:v%d!#:v%f!#d~2!#3<0!+<u&!tf$?Q3>O!$^S32?!yL/!sO$@!sO%!#3C<?!#3C3?!#3C1A!{R'z!#3C6?!{R1z!#3C=?!#3C3?!#3C7A!~$,{!#3C6!tA2{!#3C=?!#3C3?!#3C7!tA-|!#3C6!tA2|!#3C=?!#3C3?!#3C1!vo+}!#3C6!t92}!#3C:A!#3C0A!#3C'A!#3C8A!#3C0A!#3C'A!#3C=!ya/A!yaC@!ya4@!ya2!+8+%S4~!ya7@!up1~!ya>@!ya4@!ya8B!xF+50!ya7!tA150!ya>@!ya4@!ya8!tA-1!ya7!tA21!ya>@!ya4@!ya2!vo'52!ya7!t922!ya;B!ya1B!ya+B!ya9B!ya1B!ya+B!ya;!#9|/!#8T+gp+02fp!#:8/!#N5;!#:8EF!#9|%!#`>+C!#9G$j!#9|-mp+02lp!$ct,!t8$!%#5,!s[%!#uX-!#9|5I!#9|5fO!#9|-!#<]7!#9b+BO2S5!t8$!#8o$!s@,?O2Q!#:>$!#M3;!#:3+!#=MZ!#9|$i!#9|%h!#9|%j!$e26p+02C!~]CC!~]4C!~]2E!zl'4!~]7!+B9054!~]>C!~]4C!~]8E!}B,5!~]7!tA25!~]>C!~]4C!~]8!tA-6!~]7!tA26!~]>C!~]4C!~]2!vo+7!~]7!t927!~];E!~]1E!~]+E!~]9E!~]1E!~]+E!~]<!yG8D!yG4D!yG2F!uV'8!yG7D!uV18!yG>D!yG4D!yG8F!x+,9!yG7!tA29!yG>D!yG4D!yG8!tA-:!yG7!tA2:!yG>D!yG4D!yG2!vo+;!yG7!t92;!yG;F!yG1F!yG+F!yG9F!yG1F!yG+F!yG9!#8|/!#7T+kp+0!#4S$!#98+!#L;;!#98EJ!#8|%!#]X+G!#8G$n!#8|,31p+030p!$^%,!s|$!$xV,!s[%!#r2-!#8|5M!#8|5jO!#8|-!#;]7!#8b+FO2S5<p!#7o'!s@,CO2Q!#9>$!#K9;!#93+!#<MZ!#8|$m!#8|%l!#8|%n!#Kz<!}[&F!~C4F!~C2H!yK&!~@6!yf2!sh'G!sh2I!sM&!~^=GO!~^3G!~^8I!}C,=!~^7G!|01=!~^>!tA0o!tA8p!tA2>!~^7!tA2>!~^>!tA/!s8+!~^0!t;&S5?!~^7!t92?!~^;IO!~^0I!~^+IO!~^8!sV,!s5'!~^&!ur+!s$1!x^3H!x^2J!x^DH!x^4H!x^8J!wC,@!x^7H!v01@!x^>H!x^4H!x^8!tA-A!x^7!tA2A!x^>H!x^4H!x^2!t;&S5B!x^7!t92B!x^;J!x^1J!x^+J!x^9J!x^1J!x^+J!x^7!#8<-!#6l,!v'$!wk$!#8P+!#JS;!#8PEN!#8<%!#7l$p+02KO3p+032!#8<-5p+034p!$X:,!sh$!$q{,!#8<$!#nd-!#8<5Q!#8<5nO!#8<-!#:u7!#7z+JO2S5!#\S,!s@,GO2Q!#8V$!#IQ;!#8K+!#;eZOO!wS$!#8<$30!#8<$32!%0F8!}Z$J!}Z2L!}ZDK!}Z4K!}Z8M!|?,D!}Z7K!{+1D!}Z>K!}Z4K!}Z8!tA-E!}Z7!tA2E!}Z>K!}Z4K!}Z2!t;&S5F!}Z7!t92F!}Z;M!}Z1M!}Z+M!}Z9M!}Z1M!}Z+M!}Z8!x08L!x04L!x08N!vm,G!x07L!uZ1G!x0>L!x04L!x08!tA-H!x07!tA2H!x0>L!x04L!x02!t;&S5I!x07!t92I!x0;N!x01N!x0+N!x09N!x01N!x0+N!x05!#6b/!#5:'3!#5V$!#6v0!#H9;!#6vER!#6b%!#W\+!&k|$36!#6b-9p+0!tx%!$Q^&^p!$jZ0!#6b$!#jP-!#6b5U!#6b43!vE$!#6b&!#9C8!#6H+NO2S5!wi$!#5U$!s@,KO2Q!#6|$!#G7;!#6q+!#:3Z!#6b$5!#6b%4!#6b%6!#Gx=!|<%N!}+4N!}+8!&t9%!#H$2!sk-!yj,!sp'O!sp8Q!sp+!}O=O!}O4O!}O8!sr+S5!$sm6!sn%!|<,!$sm=!tA0!s8+!}O0!t;&S5!$sm6!t93!$sm:!sl%!}O,Q!}O+Q!}O9Q!}O1Q!}O+Q!}O6!wG2!&|L72R!wGF!&{}32!&{}7!sr,S5M!wG7!&z`05M!wG>!&{x32P!wG2!&{s&5N!wG7!t92N!wG;!&{n02!&{n'2R!wG9!&{i02!&{i'2!&{i3!#5n/!#4F'37!}@$p!#6&/!#Ek;!#6&E!&{I%!#TN,!&^4$3!&{I-!uI$3!#C`,!#5n%!$c2,!#5n$!#fB-!#5n5!&{I53!&{I/!#8O8!#5T+RO2S5Op!#4a'!s@,OO2Q!#60$!#Di;!#5}+!#9?Z!#5n$!&{?%3!&{?%3:!#ER7!|C%R!|C8T!|CF!&s{32!&s{72!&s{+5P!|C7!&rh05P!|C>!&s{32!&s{1!t;'S5Q!|C7!t92Q!|C;!&s{02!&s{'2!&s{82!&s{02!&s{'2!&s{3!vi9!&l732!&l772!&l7+5R!vi7!&j|05R!vi>!&l732!&l71!t;'S5S!vi7!t92S!vi;!&l702!&l7'2!&l782!&l702!&l7'2!&l71!#4+/!~\+3!}h$:p!#4@/!#C5;!#4@E!&ko%!#P>,!&Oh$3!&ko-3Ap+03@p!$CL,!~B$!$Zl,!#4+$!#aJ-!#4+5!&ko53!&ko/!#6e8!#3j+VO2S5!t?$!~w%!s@,SO2Q!#4F$!#B3;!#4;'!#7U[!#4+$!&ko%3!&ko%3>!#Bt>!t4$V!{e4V!{e8!&Wo%!#Bt3!sk,!yf,!sp'!&e=72!&bI'!|0>!&dn32!&dn1!sl'S5U!|07!&dn05U!|0;!&dn02!&dn'2!&dn82!&dn02!&dn'2!&dn1!v$3!&]>72Z!v$F!&\o32!&\o1!sl'S5V!v$7!&\o05V!v$;!&\o02!&\o'2!&\o82!&\o02!&\o'2!&\o/!#30/!}`+3?!zZ$p!#3D/!#@O;!#3DE!&\O%!#Ld,!&AL$3!&\O-3Ep+03Dp!$;^,!}2,!#>=$!#30$!#\>-!#305!&\O53!&\O/!#5i8!~n,ZO2S5Wp!}{+!s@,WO2Q!#3J$!#?M;!#3?'!#6Y[!#30$!&\O%3!&\O%3B!#@68!sr$Z!z|8\!z|F!&Tp32!&Tp12!&Tp&5X!z|7!&Tp05X!z|;!&Tp02!&Tp'2!&Tp82!&Tp02!&Tp'2!&Tp/!uJ9!&Li32!&Li12!&Li&5!'&e62!&Li05!'&e:2!&Li02!&Li'2!&Li82!&Li02!&Li'2!&Li,!}F0!{v+3C!xp$p!}Z0!#=i;!}ZE2!&LI%!#H<,!&2J$3!&LI-3Ip+03Hp!$3$,!sV$!{H$!#;W$!}F%!#Vz-!}F6!&LI53!&LI/!#4#8!}+,^O2S5!~N$!|9%!s@,[O2Q!}`%!#<g;!}U+!#4o[!}F%!&LI%3!&LI%3F!#z@>!y^$^!zF4^!zF2!&:G&!zC6!yZ2!sh'!&EL12!&DE&!za:!&D}02!&D}'2!&D}82!&D}02!&D}'2!&D},!ta3!&=212b!taA!&<c02!&<c'2!&<c82!&<c02!&<c'!sV'!|B2!zr+3G!wl$p!|V0!#:{;!|VE2!&<C%!#DR,!%{1$3!&<C-!uK$3Lp!$&F,!|#$!$?$,!|B%!#QN-!|B6!&<C53!&<C/!~{9!|$,b!sL%!{2%!s=,_O2Q!|Y%!#9v;!|N+!#3h[!|?%!&<@%3!&<@%3J!#rC8!yZ$b!yZ2d!yZA!&4F02!&4F'2!&4F82!&4F02!&4F'!sV'!vJ$1gQ!#X\$!+ZJ%!sj&|g01SHS5[!v5$!so'!s5+Q1S!'b-$5!&nE+!s_$2Bg01TbS5]!s_1!s5'!&r^,!$gO%7!s@'!'_l$!t@-!$|:,g01V?S5^!sB&g01WYS5_!sd-1S!'g{$!s\/Q!%>I$!t'-]!t':X6S5`!sR'5_!s_-!s~7g01YSS5a!t\,[1S5bQ1J!u_-!$ik$S!,[U,5c!sl3[NS5d!tq2_!sj/!tK+!uM0!xd%!%|>+!u|+O2S5e!sP/!yt&F!wS,!sF7!#[#$!sF%!sr,!sM5p!sM-1!sM<!{2%!xi&!,oC$6O1S5fQ!ub+O2S5gO3!uE'!x3+5g!+Oy4O!#>b6Np!#3{-!t@$!|a$!#5_$!#?$@!#5_?2k!#5F%!#<9+h!#5F$O!#5F-Rp+03Qp!#3H'!#5F%ip!#GE'!#5F$!#=+,!#5F6n!#5F5K!#5F/!uK,!#8+,!#5/+gO2S5hp!#4A'!s@,dO!'^]+2c!ss%!#>0;!#5g'!vEK!#5l3!#5S$N!#5S%M!#5S%O!%[B8|!~D&i!#3^0iO1Q!#3V4!{u&j!#3Q0j!#3Q;j!#3Q1j!~s3!#3L$j!~G&!sZ+!#3G=j!#3G1!sy5`!sy/1!sy@!#3=$!sR$!#38,j!#38&!#3'1!|B&j!~~5j!~~Cj!~~2!u+$S5i!~~;!w$%!sF7!~~%j!~~-j!~~=j!~~-j!~~=!x>&kQ!~v+!tn&j!~v2!vH$j!~v>!yB5k!yB1k!yB<k!yB2k!yB9k!yB/k!yBAk!yB2k!yB9k!yB/k!yBAk!yB2k!yBAk!yB5k!yBCk!yB2!u+$S5k!yB;!w$%!sF7!yB%k!yB-k!yB=k!yB-k!yB=k!yB4!tn&l!yB2!vH$l!yB;!#98/!#7h'3Pp+03!#4m$p!#9L&!#Gv@!#9L?2o!#98%!#E2+l!#98$S!#98-Vp+03Up!#N2'!#98%mp!#O7'!#98$!#E},!#98532!#985O!#98/!#;q7!#8i+kO2S5mp!#7y'!s@,hO2Q!#9R$!#81$p!#Fw4!#9='!#<a[!#9-$R!#9-%Q!#9-%S!#9-7!~>+m!~>1m!~><n!~>2n!~>9n!~>/n!~>An!~>2n!~>9n!~>/n!~>An!~>2n!~>An!~>5n!~>Cn!~>2!u+$S5n!~>;!%wA$!sF7!~>%n!~>-n!~>=n!~>-n!~>=n!~>4!tn&o!~>2!vH$o!~><!xl2o!xl2o!xl9o!xl/o!xlAo!xl2o!xl9o!xl/o!xlAo!xl2o!xlAo!xl5o!xlCo!xl2!u+$S5p!xl;!%py$!sF7!xl%o!xl-o!xl=o!xl-o!xl=o!xl4!tn&q!xl2!vH$q!xl9!#8&/!#6Z'3Tp+03Sp!#8>/!#JU;!#8>E3!#8&%!#^f'30!#8&$W!#8&-Zp+03Yp!#H@'!#8&$!#bb$!#H9$!s[%!#_Y,!#8&66!#8&5S!#8&/!#:c7!#7h+oO2S5rp!#6u'!s@,!yv$mp!#II>!#89+!#;SZ!#8&$V!#8&%U!#8&%W!%>-8!tB$1!}h131!}h832!}h-!s3$!}h=!sE$!}h-32!}h8!sy+1!sy@!}h$!sR%!}h,!sU%!}h<!tP/_!sX/!}h>!sG%!}h,!u+%S5s!}h:!sF%Q!sF7!}h$!sF&!sr,!}h9!sM'1!sM<!|A%2!}h3!tn't!}h1!vH%t!}h:!xC23!xC/3!xCA3!xC23!xC93!xC/3!xCA3!xC23!xCA3!xC53!xCC3!xC2!u+$S5u!xC;!%k<$!sF7!xC%3!xC-3!xC=3!xC-3!xC=3!xC4!tn&v!xC2!vH$v!xC7!#7'/!#5[+Xp+03Wp!#7?/!#HH;!#7?E7!#7'$!#Wu,4!#6N$[!#7'-!yk$!sN$!u+$6!#7'%5p!#F6'!s[%!#fE,!#7'6:!#7'5W!#7'/!#9d7!#6i'33O2S5wp!#5v'!s@,0O2Q!#7E$!#GF;!#7:+!#:TZ!#7'$Z!#7'%Y!#7'%[!#7'7!}?%5!}?/5!}?A6!}?26!}?96!}?/6!}?A6!}?26!}?A6!}?56!}?C6!}?2!u+$S5x!}?;!%kg$!sF7!}?%6!}?-6!}?=6!}?-6!}?=6!}?4!tn&y!}?2!vH$y!}?8!wm27!wm27!wm97!wm/7!wmA7!wm27!wmA7!wm57!wmC7!wm2!u+$S5z!wm;!%e<$!sF7!wm%7!wm-7!wm=7!wm-7!wm=7!wm4!tn&{!wm2!vH${!wm5!#6+/!#4\+!s5$[p!#6@/!#FJ;!#6@E;!#6+%!yI%p+038!#5O$_!#6+-bp+03!xG$!#D?$!#6+%9p!#D8'!s[%!#fq-!#6+5>!#6+5[!#6+/!#8e7!#5j+7O2S5|p!#4w'!s@,4O2Q!#6F$!#EH;!#6;+!#9UZ!#6+$^!#6+%]!#6+%_!#F18!y8$9!|i29!|i9:!|i/:!|iA:!|i2:!|iA:!|i5:!|iC:!|i2:!zy%}!|i;!%e[$!sF7!|i%:!|i-:!|i=:!|i-:!|i=:!|i4!tn&~!|i2!vH$~!|i6!wD2;!wD/;!wDA;!wD2;!wDA;!wD5;!wDC;!wD2;!uT$60!wD;!%_%$!sF7!wD%;!wD-;!wD=;!wD-;!wD=;!wD4!tn&1!wD2;O1Q61!wD3!#5,/!#3]+!wN$_p!#5A/!#DL;!#5AE?!#5,%!#Qv+<!#4P$c!#5,-fp+03ep!#BA'!#5,%!wL$!#B:$!s[%!#bp-!#5,5B!#5,5_!#5,/!#7f7!#4k+;O2S6!sO$!#3x$!s@,8O2Q!#5G$!#CJ;!#5<+!#8VZ!#5,$b!#5,%a!#5,%c!#D38!uh$=!|@/=!|@A>!|@2>!|@A>!|@5>!|@C>!|@2>!zP%3!|@;!%_A$!sF7!|@%>!|@->!|@=>!|@->!|@=>!|@4!tn&4!|@2>O1Q64!|@4!vn2?!vn2?!vnA?!vn5?!vnC?!vn2?!t~%5!vn;!%XT$!sF7!vn%?!vn-?!vn=?!vn-?!vn=?!vn4!tn&6!vn2?O1Q66!vn1!#4-/!~^,!sm$cp!#4B/!#BN;!#4BEC!#4-%!#Ny+@!#3Q$g!#4--!|v$ip!#@C'!#4-%!~0$!#@<$!s[%!#^t-!#4-5F!#4-5c!#4-/!#6g7!#3l+?O2S6!vQ$!~y%!s@,<O2Q!#4H$!#AL;!#4=+!#7WZ!#4-$f!#4-%e!#4-%g!#4-8!u<$A!{j2A!{jAB!{j5B!{jCB!{j2B!yz%8!{j;!%Xu$!sF7!{j%B!{j-B!{j=B!{j-B!{j=B!{j4!tn&9!{j2BO1Q69!{j2!v=2C!v=5C!v=CC!v=2C!tM%:!v=;!%R=$!sF7!v=%C!v=-C!v==C!v=-C!v==C!v=4!tn&;!v=2CO1Q6;!v=/!#3#/!}W,!zY$gp!#3;/!#@H;!#3;EG!#3#%!#Kt+D!~J%k!#3#-!v9$mp!$7A,!t3$!}%$!#>6$!s[%!#Zp-!#3#5J!#3#5g!#3#/!#5`7!~e,CO2S6!#MQ,!s@,@O2Q!#3A$!#?F;!#36+!#6PZ!#3#$j!#3#%i!#3#%k!#3#8!u7$E!{95E!{9CF!{92F!yI%=!{9;!%L[$!sF7!{9%F!{9-F!{9=F!{9-F!{9=F!{94!tn&>!{92FO1Q6>!{90!u_2G!u_2G!so%?!u_;!%K0$!sF7!u_%G!u_-G!u_=G!u_-G!u_=G!u_4!tn&@!u_2GO1Q6@!u_,!}p0!|H,lp+03kp!~+0!#>2;!~+FK!}p&!#H_+H!};%o!}p-42p+04!ua$!#<#$!}p&!$Do,!s[%!#V\-!}p6N!}p6k!}p0!#4Q7!}V,GO2S6Ap!|c+!s@,DO2Q!~2%!#=0;!~#,!#5AZ!}p%n!}p&m!}p&o!}p8!z[%I!z[2!%PD$!zX:!%KB%!sU-J!sU9!zg%J!zg-J!zg=J!zg-J!zg=J!zg4!s8$S6B!zg2JO1Q6!-|b,!uB9K!uB4K!uB?K!uB-K!uB=K!uB-K!uB=K!uB4!s8$S6C!uB2KO1Q6!,O=%!}%1!{Y,40p+03op!}=0!#<4;!}=FO!}%&!#EZ+L!|L$43!}%/6p+045p!$$x,!sc$!$<`,!}%%!#RX-!}%6R!}%6o!}%0!#3b7!|g,KO2S6!#G7,!s@,HO2Q!}C%!#;2;!}8,!#4RZ!}%$42!}%%41!}%%43!}%8!z>/M!z>4M!z>?N!z>-N!z>=N!z>-N!z>=N!z>4!s8$S6E!z>2NO1Q6!-}a'!ti9O!ti-O!ti=O!ti-O!ti=O!ti4!s8$S6F!ti2OO1Q6!,R'&!|#/!zW+44!wQ$!#8n0!#:C;!|;FS!|#&!#BZ+P!|#%7!|#/:p+049p!#yt,!yO$!$4],!|#%!#NQ-!|#6V!|#543!|#/!~`9!{e,OO2S6Gp!zr+!s@,LO2Q!|A%!#9A;!|6,!#3PZ!|#%6!|#&5!|#&7!|#>!ye%Q!ye-Q!ye=R!ye-R!ye=R!ye4!s8$S6H!ye2RO1Q6H!ye&!t@8S!t@-S!t@=S!t@4!s8$S6I!t@2SO1Q6IO!,Y41!yU,48!vO$p!{90!#8?;!{9FW!z}&!#?g+T!z}%;!z}/>p+04=p!#rm,!z}$!$+W,!z}%!#JO-!z}6Z!z}67!z}0!}^8!zc,SO2S6Jp!yp+!s@,PO2Q!{?%!#7=;!{4,!~N[!z}%:!z}&9!z}&;!z}?!y<$U!y<-U!y<=V!y<4!s8$S6K!y<2VO1Q6KO3!#@V5!so$W!so4!s8$S6L!so2WO1Q!s;%!z'-!x[+4<!uU$p!z?0!#6C:!z?G[!z'&!#<i+X!z'%?!z'/Bp+04Ap!#kk,!x<$!#|V,!z'%!#Fb-!z'6^!z'6;!z'0!|d8!yi,W!#?Q$!xs%!s=,TO2Q!zB%!#5>;!z7+!}Q\!z$%>!z$&=!z$&?!#?$>!xh$Y!xh4!%8/$!xe1!%/~%!sJ+!%5Q$3g01\m!u6+!#8P+[p+02<O5!%hH$3YO1!tE-Fp+03\!yu%M!s>$!xY%!sK&kQ!%JD03!$~?'1!%1[$3]!sP6!|D$!%#+%S6N!t7$!w9$_!tJ0!ui$!$|7%!$u2$!/]u%p+03eQ1SQ2<O1S6OO2S6P!sS%2!sH,b!&Ty$6Q!sU$!#83&!sj%6Pf7!sR'f7f6O2S6R!sN9!&~U'f5f4O2S6S!sN93!sN+3f!uN$T!sN91!sN+1f0O2S6U!sN7Q!tn'!te%b!sE4!te&!t\%!sE5!t\&!tS%!sE5!tS&!tJ%!sE3R!t',f7!sB4!t$+!sB6!s}+!sB4S!s^-5!sB4!s^,!sB&!s?%T!s?-!$5|5!s$1i222BnpB2122i231B!s1$3i242H!s=%4i251H!s1$5i262P!s=%6i271P!s1$7i282W!s=%8i291W!s1$9!z;3^Q!z3%Vp!$0-&!s@'[!z3&W!sM$O!u_1V!|q&!%@3'!%rM&!}i$6MO2S6X!s_9!},%!s_/!s8+!}<6!%;J'S6Y!sv:o!sv4o!sv8p!sv2Z!uO:J!uO4!s8'!~,0!sp&S6[!sn7W!v?3!v,%[!sM4!v,2!u\%!sM6!u\1!u3%!sM5!u32!tj%!sM3X!tC5!t|/!sR3!tH3!sR>!tM4!sR<Y!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$?!#??/C!#=t/4@p+04?p!#?X&!#Fb@!#?X@`!#??%!#Cs+!-uD$4D!#??-Gp+04Fp!#=A'!#??%!s'$!#;4$!#??$!sq-!#??6!-u_54@O!#??-!uK,!#A},!#?$+\O2S6!#oC,!s@,YO!#Fk,X!#?f$!#Ej;!#?`'!vEL!#?e2!#?L$C!#?L%B!#?L%D!%=X5!#4l&`Q6O!te%!+oP-3!+oP$!sG$O!y{0!sE%a!#5d%]!zv&!%FD'!#55']O!#?70!+[^%S6!wc$a!s{16]!zf&!sn/!s8+!#5D5!st&O2S6_!sv:o!sv4o!sv8p!sv2`!sv9!|?%!u^0J!u^2K!u^0a!sn6!#9A&!#9#$b!v[3!v:%!#5x2b!v:3!ui%!sM6!ui1!u@%!sM5!u@2!tw%!sM3^!tC5!t|/!sR3!tH3!sR>!tM4!sR<_!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$?!x63b!{k&c!u8&!%G,/!s8'!{k0!#G#'!~M%!s{16c!u$&!sn/!s8+!{k6!st&O2S6e!sv:o!sv4!s8'Q6NO2S6f!s_9!vB%!%IN33!%IN1!uG,g!sn6!vD%_!{T&h!vD3!u{%_!tJ2h!u{3!uR%!sM6!uR1!u@%!sM5!u@2!tw%!sM3d!tC5!t|/!sR3!tH3!sR>!tM4!sR<e!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$=!#=}/!#<U'4Ep+04Dp!#>9/!#V\@!#>9?3d!#=}%!#Sp+!/'w$4H!#=}-Kp+04!u>$!#ZY$!#=}%b!u>$p!}q$!st$!#Tc,!#=}6!/+:54DO!#=}-!#@^7!#=V+`O2S6ip!#<f'!s@,]O2Q!#>?$!#U];!#>&'!#AN[!#=s$G!#=s%F!#=s%H!#=s=dQ6OO2!z1&!+l+33!+l+1!#T#$!#>4$!+^1+!y_%P!yv&aO!#4J2a!#4J7!+Yo%O2S6!sL$!#Rs3!zE&!sv0o!sv8p!sv2k!sv9!{O%!sv/!s8+!#4a/!sp&S6l!sn7Q!v9&a!vK4a!vK2!sn+mp!#Sv6!vN3!u}%!sM6!u}1!uT%!sM5!uT2!u3%!sM3m!tC5!uE/!sR3!tH3!sR>!tM4!sR<j!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$=!t;,!{w%f!#=I%n!t6&!%Yj'!{5+b!{58!%TU%O2S6!tE$f!t'16n!t]&!sv0o!sv8p!sv2p!sv9!ug%!sv/!s8+!{50!sp&S6q!sn6!uk%c!#<p%r!w{&!s{0E!s{2F!s{0s!sf$!tk2r!v[3!v2%!sM6!v21!ua%!sM5!ua2!u@%!sM3s!tC5!uE/!sR3!tH3!sR>!tM4!sR<o!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$;!#=7/!#;g'4Ip+04Hp!#=K/!#TO;!#=KD3h!#=7%!#pB+!/9{$4L!#=7-Op+04Np!#R:'!#=7%!#E3$p!}]$3p!#q50!#=76!/:>54HO!#=7-!#?p7!#<u+dO2S6tp!#<&'!s@,aO2Q6ip!#SC>!#=F'!#@`[!#=7$K!#=7%J!#=7%L!#=7=h!#=7$!y/%!+hK33!+hK73!+d<'!sh$O!~P6i!#5=%u!y`&eO!#4E2e!#4E7!+Wu%O2S6v!sn$!t'16u!zj&!sv/!s8+!#4E/!sp&S6w!sn6!#72&!#4E$x!|~&!s{0E!s{2F!s{0yp!#625x!vS&e!ve4e!ve8!uc-z!sv:!v[1!v2%!sM5!v22!ui%!sM3y!tl36z!un/!sR3!tH3!sR>!tM4!sR<z!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$;!x|3j!zq&{!sc&fO!zq3f!zq8h!x4,|!sn$!u>2{!tm&!sv/!s8+!zq0!sp&S6}!sn6!ts%g!zq&~!w%&!s{0E!s{2F!s{/70!sf$!tk2~!vq&!uc0j!uc8n!uc171!sv:!v[1!v2%!sM5!v22!ui%!sM270!tl371!un/!sR3!tH3!sR>!tM4!sR<1!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$9!#<_/!#;7'4Mp+04Lp!#<s/!#S1;!#<sD3l!#<_%!#gK+!/Gb$4P!#<_-Sp+04Rp!#P~'!#<_%!uc%p!}2$3p!$#l0!#<_6!/G}54LO!#<_-!#?@7!#<E+hO2S7!sO$!#;R$!s@,eO2Q!#<y$!#R/;!#<n'!#@0[!#<_$O!#<_%N!#<_%P!#<_=l!#<_%!x\$!+dv33!+dv73!+b&'!sh$O!~w6m!#So%!s3$iO!#3q2i!#3q1!+V/%S7!wk$m!sx7j!#3q$74!|%&!s{0E!s{2F!s{05p!#4n474!{q&!sn/!s8+!#3q5!st&O2S76!sv:o!sv4o!sv8p!sv27!sv9!v[2!v:%!sM35!u=376!v?/!sR3!tq177!sR>!tM4!sR<6!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$9!yK3n!zE/jO!zE3j!zE2!+TT%S78!sc$!sx7k!zE&9!v+&!s{0E!s{2F!s{0:!sf$!v-29!ut&!sn/!s8+!zE6!st&O2S7;!sv:o!sv4o!sv8p!sv2<!sv9!v[2!v:%!sM3:!u=37;!v?/!sR3!tq17<!sR>!tM4!sR<;!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$7!#;_/!#:7'4Qp+04Pp!#;s/Jp!#QY9!#;sE0!#;_%!#e7+!/TI$4T!#;_-Wp+04Vp!#ON'!#;_%!yb$!},&!#6r$!sq,!#;_543!#;_5PO!#;_-!#>@7!#;E+lO2S7=p!#:R'!s@,iO2Q!#;y$!#PW;!#;n+!#?0Z!#;_$S!#;_%R!#;_%T!#;_<40!#3A-!+a533!+a513!+_V%!s`$O!#487!#3>$>!z}&mO!#3>2m!#3>1!+Ss%S7?p!#4;47>!zm&!sn/!s8+!#3>5!st&O2S7@!sv:o!sv4o!sv8p!sv2A!sv9!vF%m!vX4m!vX2!u^+B!sn7?!u^37@!v`/!sR3!u:17A!sR>!tn27B!sR<@!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$7!yj3o!yj&C!u0&nO!yj3n!yj14!+R;%S7D!sf$!u22C!tx&!sn/!s8+!yj5!st'O2S7E!sv:o!sv4o!sv8p!sv2F!sv9!vQ%!u^0J!u^2K!u^0G!sn7D!u^37E!v`/!sR3!u:17F!sR>!tn27G!sR<E!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$5!#:I/!#8y+Up+04Tp!#:]/!#OC;!#:]E4!#:I$!#bI+41!#:I$X!#:I-[p+04Zp!#M8'!#:I$42!u6$p!|#$!s[$!#xP-!#:I57!#:I5TO!#:I-!#=&7!#:/'40O2S7!uG$!#9<$!#:I+mO2Q7!#NA@!#:X+!v;K!#:]2!#:I$W!#:I%V!#:I%X!#:I=!+be$!z%%4!+b/34!+b/14!+\_%!s`$O!#3]442!#3]%I!y{%41O!~m241!~m8!+QX%O2S7!sn%!{,2I!zJ%!sv1o!sv8p!sv2K!sv9!{T$!sv0!s8+!~m0!sp&S7L!sn6!vF+1!vF2!s\+M!v#37!sY-!tc2M!u[37K!sR>!u727L!sR<J!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$5!yA33!yA&N!t-&2O!yA32!yA8!+Om%O2S7!{T$3!u82N!tU&!sv0o!sv8p!sv2P!sv9!u_%!sv/!s8+!yA0!sp&S7Q!sn6!yA+2!yA2!s\+R!v#37O!sY,!tc2R!u[37P!sR>!u727Q!sR<O!s~6!td-!sR2!s~5!sR2d!ti'!sO5!t5,!s$3!#9O/!#8#+Yp+04Xp!#9c/!#M3;!#9cE8!#9O%!#_9+5!#8r$\!#9O-_p+04^p!#K$'!#9O%6p+!#Jy&!s[%!#th-!#9O5;!#9O5XO!#9O-!#<07!#9O+4O2S7Sp!#8B'!s@,1O2Q!#9i$!#L1;!#9^+!#<xZ!#9O$[!#9O%Z!#9O%\!#9O=!+_h$!y#&!+]w34!+]w74!+Yh'!sh$O!#3<56!#3<%T!yX&5O!~D35!~D8!+O%%O2S7!v~$6!{32T!zb&!sv/!s8+!~D0!sp&S7V!sn6!~D+5!~D2!s\+!$Y3%!u/1j!u/8n!u/2X!t&,!u42W!v+37U!sR>!u`27V!sR<X!s~6!u5-!sR2!s~5!sR2d!ti'!sO5!t5,!s$3!xp37!xp&!$Z'%46O!xp36!xp88!vg,Z!vw%!u61!$ZO%!sv0!s8+!xp0!sp&S7[!sn6!xp+6!xp2!s\+\!v5&!u/0j!u/8n!u/2]!t&,!u42\!v+37Z!sR>!u`27[!sR<]!s~6!u5-!sR2!s~5!sR2d!ti'!sO5!t5,!s$1!#8]/!#75+]p+04!#8q1!#KG;!#8qE<!#8]%!#\7+9!#8$$`!#8]-cp+04bp!$\e,!t[$:p+!#I5&!s[%!#pf-!#8]5?!#8]5\O!#8]-!#;>7!#8C+8O2S7!tI$!#7P$!s@,5O2Q!#8w$!#JE;!#8l+!#<-Z!#8]$_!#8]%^!#8]%`!#8]=!+\a$!xT&!+YU34!+YU74!+Va'!sh$O!~k6:!#L,%!t2%O!}p39!}p2!+L;%S7!y^$:O!}p99!}p2!s\+!$XA%!t70!s8+!}p6!s_&O2S7a!t&,!tD17`!uy&9!v349!v38!s{-b!s{>!v127_!sR<a!tO37b!u^/!sR2!s~5!sR2!sO%b!sO7!t5,!s$1!xD3;!xD/:O!xD3:!xD2!+J?%S7!}T$;O!xD9:!xD2!s\+!$Vo%!t70!s8+!xD6!1Zj'S7e!t&,!vG2!$W@%!s{1o!s{8p!s{2f!s{>!v127c!sR<e!tO37f!u^/!sR2!s~5!sR2!sO%f!sO7!t5,O!#7]:!#65+ap+04`p!#7q/!#IU;!#7qE@!#7]%!#YK+=!#7$$d!#7]-gp+04fp!$VE,!tG$!$p$,!s[%!#ld-!#7]5C!#7]5`O!#7]-!#:>7!#7C+<O2S7!t[$!#6P$!s@,9O2Q!#7w$!#HS;!#7l+!#;-Z!#7]$c!#7]%b!#7]%d!#7]==!}@/!+Tw34!+Tw14!+S@%!s`$O!}=9=!}=2!+Ho%S7!$bK%4=O!}=3=!}=8?!|@,i!t&,!{@2!$by%!s{1o!s{8p!s{2j!s{>!ut%=!v-4=!v-2!uS+k!ss<i!tp37j!v#/!sR2!tG27k!sR3!sO%j!sO7!t5,O!#6z9!ts&>!wi2!+Fw%S7!$Uh%4>!wi4>!wi8@!vl,m!t&,!uK2!$V<%!s{1o!s{8p!s{2n!s{>!uw%>!wi4>!wi2!uS+o!ss<m!tp37n!v#/!sR2!tG27o!sR3!sO%n!sO7!t5,O!#6G8!#4w+ep+04dp!#6[/!#G?;!#6[ED!#6G%!#VC+A!#5j$h!#6G-kp+04!uE$!$OU&!tB$!$hJ,!s[%!#hb-!#6G5G!#6G5dO!#6G-!#9$7!#6,+@O2S7!x}$!#5:$!s@,=O2Q!#6a$!#F=;!#6V+!#9pZ!#6G$g!#6G%f!#6G%h!#6G9!yo&!+Tm14!+Ou'j!sD&!|b2!+T27!s\'!#kz'@!zA3!t>+A!t>2!+F?%S7!$Wz%4AO!}$3A!}$8!s_&O2S7r!t&,!{_2q!{6&!s{/!s8+!}$0!tV+s!ss;!uy+A!uy8!t^-t!uA37r!sa,!tp2t!tp37s!sR3!sO%r!sO7!t5,O!#6:>B!w;2!+D3%S7!$UU%4B!w;4B!w;8D!u[,v!t&,!uI2!$UZ%!s{0!s8+!w;0!tV+w!ss;!w;+B!w;8!t^-x!uA37v!sa,!tp2x!tp37w!sR3!sO%v!sO7!t5,O!#5d6!#4<+ip+04!}C$!#5x+!#EF;!#5xEH!#5d%!#SJ+E!#5/$l!#5d-!tm$!v<$!$HZ&!#TA+!#C4$!s[%E!sq,!#5d6K!#5d5!1eI+p!#8E:!#5J+DO2S7yp!#4W'!s@,AO2Q!#5~$!#DD;!#5s+!#95Z!#5d$k!#5d%j!#5d%l!#5d@!+QS14!+Es'o!sD&!|42!+OU7!s\'!#5d'D!{<6!s@%E!t>2!+B|&!z4%E!|O4E!|O2!sV&S7z!sw,!|O:E!|O8G!|O,!$YN%!tD0!s8+!u\6!sa-|!t2,!tL17{!uA37z!sR3!sO%|!sO7!t^,O!#53<!+K214H!vb0F!vb4F!vb2!sV&S7}!sw,!vb:F!vb8H!v#,!$YU%!tD0!s8+!vb6!sa,80!t2,!vb2~!uA37}!sR3!sO$80!sO7!t^,O!#4Z4!#32+mp+04lp!#4n/!#CY;!#4nEL!#4Z%!#PG+IO3p+050!#4Z,5!s8$2p!$AU,!sr$!u<%p!#57+!#`t-!#4Z5O!#4Z5lO!#4Z-!#7;7!#4@+HO2S81p!#3M'!s@,EO2Q!#4t$!#BW;!#4i+!#8'Z!#4Z$o!#4Z%n!#4Z$50!#4Z@!+MH14J!{^0H!{^4!+JV1!sV,!st'!{[:I!{[8K!zx,!#5u&I!{[4I!{[8!sa-3!t2,!tL18!u>'I!u>4I!u>2!su&S84!ss3!sp%3!sp384!u#/O2!un:J!un8L!u3,!$V<%4J!un4J!un8!sa-6!t2,!un2!$Ve%!s{0!s8+!un0!su&S87!ss3!sp%6!sp387!u#/O!~j2!}B,51!z<$p!~~0!|J3p!~~NP!~j&!#Lj+M!~j%4!~j/7p+056p!$9v,!|I$!$O},!~j%!#\%-!~j6S!~j550!~j0!#5K7!~P,LO2S88p!}]+!s@,IO2Q!#3+$!#?];!~y,!#6;Z!~j$53!~j%52!~j&4!~j;!xi%!+Hb74!+DS'!xf&!+H#34!+H#7!s^/!t+'!|2:M!tF8O!sf+!z@%M!{24M!{22!sX&S89!t#,!{2-!t~+M!t~8!t><89!s^,O!~F;!+B874P!sz2N!u:4N!u:2!sX&S8:!t#,!u:7N!u:8!t><8:!s^,O!}j3!|B+55!y<$!}~0!#=o<!}~FT!}j&!#Hp+Q!}j%8!}j/!|l$:p!$29,!{5$!$GF,!}j%!#WL-!}j6W!}j64!}j/!#4K8!}P,PO2S8!s0$!|]%!s@,MO2Q!~+%!#<m;!}y,!#5;Z!}j%7!}j&6!}j&8!}jA!+D574R!xv2!+B^34!+B^1!sX'!s|,!z37Q!z38S!t;2Q!t;4Q!t;2!+:8'!s|'!|c&g01^@S8<Q1H!y-'4SQ3>!0To$!s>,!#?T%RO!#@J0!+7L$!sR3!uH%!+>87!sX&!sZ6o!sZ8p!sZ?!ua%R!ua2!tb'!sO-2@!sO'6OO4O!#>z&!}H/!{x+59!xr$p!}\0!#<M;!}\FX!}H&!#E^+U!}H%<!}H/?p+05>p!$&|,!{x$!$??,!}H%!#S0-!}H6[!}H68!}H0!#4%7!}-,TO2S8=p!|;+!s@,QO2Q!}b%!#;K;!}W,!#4qZ!}H%;!}H&:!}H&<!}H/p+039!xL,!tz$U!zq5!$b~%4U!zq2W!zq6!$bb%!sR%!zq4W!z=8!$bF%!sZ5p!sZ?!zq%U!zq2W!zq3>!zq&U!zq3!st/?!uX&V!uX2X!uX6!$b\%4V!uX8X!t|8!$bd%4!+;s7!sZ<!uX%V!uX2X!uX3?!uX&V!uX0!}I0!{y+!xR$5<p!}]0!#<+:!}]G\!}I&!#D=+!%l}$5@!}I/Cp+05Bp!#|h,!{U$!$8',!}I%!#Ow-!}I6_!}I6<!}I0!#4&7!}/,XO2S8!~y$!|<%!s@,UO2Q!}c%!#;&;!}X+!#4r[!}I%?!}I&>!}I&@!#;k1!xG+!$hx%4!/w;14Z!zT6!$gx%4Y!zT8[!yx8!$h'%!sZ5p!sZ?!zT%Y!zT2[!zT3B!zT&Y!zT1!sr/!$h&%4!%|[74\!tN8!$gf%4!%|?7!sZ<!u&%!%{{1!sT&!u&-C!u&&Z!u&-!|V0!{-+5A!x$$p!|j0!#;:;!|jF!%w2%!#C%,!%_V$5!%w2-5Gp+05!xr$!{v'!zS$!|[,!}3%!#Mc/!|V6!%w255!%w2/!#378!|<,\O2S8?p!{I+!s@,YO2Q!|p%!#:8;!|e+!#4#[!|V%!%w$%5!%w$%5D!|V;E!y~&!/e074^!yJ8F!y~&!%ty74_!sZ:!y~%!%t]1!sT&!y~-F!y~&]!y~/!sp/!$ki%4^!tL8`!tL8G!tL&!%mU1!sT&!tL-G!tL&^!tL+!{J0!yz+5E!vt$p!{^0!#9;;!{^E4!%hW%!#A',!%Qi$5!%hW-5Kp+05!u@$!#p]&!{E$!$&#,!{J%!#KC-!{J6!%hW55!%hW/!~'9!{0,`O2S8!vG$!z=%!s@,]O2Q!{d%!#89;!{Y+!~s\!{J%!%hW%5!%hW%5H!{J;!$jg&!/Rm74b!yH8!#LP&!%f<14c!yH3J!yH&a!yH,!sn/!$gY&!%^u14d!sn3K!sn&b!sn&!z60!xf+5I!u`$p!zJ0!#6s;!zJE4!%YV%!#=p,!%C@$5!%YV-5!w6$Np!#j9,!z+$!#zQ,!z6%!#H1-!z66!%YV55!%YV/!|o9!yt,d!sL%!x~%!s=,aO2Q!zM$!#5n<!zB+!}\\!z3%!%YS%5!%YS%5L!z3;!$nk&!/@$14f!xg3N!xg&e!xg&g01_AQ1R!,f3$4kO2S8AQ1!+CQ&!vW+!+1'&!29J%!&ED$R!ug$f0O2Q20f0!sW0LO2S8B!w3&!#TE&_\S8CQ2?Q1?g01`5!tc&Qg01a2S8Df1O1O3Q2iQ1>O1O3O1g01b0S8EQ1>Q1>!sa+bJ!sa&RQ8Df2O1O3g01cIQ1>f0O2O3i2:1b!y&$:!x\$!2p=%;1apB112;!$D{%O3Q8Ag01ck!u,,!ut'zQ8B!uP$Q8Bg01d^Q1!$P$%g01eGp!#3r33JO4!#X:'!s@$Q!/1a$sO!#cp'sQ1!0w]4BO1S8F!0w#%8G!s,%HO2S8I!sm$!tB&faS8J!wB$!#3W,!'~y%1!xQ,S!#4/%!%>Q'f0O2S8KO4i2<1z!v3$<f8!&T>$4kO1p+01FO6!sh,!$ob&!%FZ+!sR+!yd%!tT4!%6A%1!#[12kO1Q8K!|V%!-gg&!y8'PO2!sL,!wk%012<p+04^!t?&l!tk%GO6!t#3j!ti2!%@x%p+04o!t62!%Lp'4!%><&!u65m!u6/!+e?/4!-t>34l!uK&!+e$5!tV+!uA'2E!to&m!uA%H!uA&!t21k!t24k!uV2!%3f&!tA6k!uL<n!uL+!t$-m!u4'3D!tv/B!t7&n!tv%IO6!uj4!t^/!%-Z&3D!tH8o!x~3!s;$!{u&o!tj-!t1-n!yB,4o!vc,fd!tA&o!th%J!x{-!s]$!s|/!%;#34m!u/2o!y?,n!vU950!{35j!sa&!#F4451O1O2S8LO!#bi+o!tT4o!w;'!sp+!uW-Q!ti%50!uW%K!{T0j!v9'!tH5!%6P'!vq@!us-!sX'!s|,!ux-8LQ!#3L-Y!sK%50!u0%4!tz&B!&hT$51!tz%P!#3=-X!vF4!sR+!#3=4!u8$2!w0951!#3=,6O!~,1V!u6'!s~&!#3=,e!t?&2!tk%Q!vg450!ti22!x|+55!t62U!t6+0O!|o6!u6$3O!#3=6j!uQ-!tJ-2!#3=8j!tV/!}E+S!to&3!uA%R!#3=2!uw,!vW4!uV/!-\F&!tA61!uL<4O!#3=0j!sp&!#3=6P!t7&4!tv%S!#3=+!uj+!t^/!-Ux&!#3=4!tH$5O!#3=455!~?&j!tj-!t1-4!yB-5!|d-n!tA&5!th%T!#3=054!s|/3!s|4!'ty1!th%!t3%4!vU:6!{3:5!~Z+o!uZ-!}\,55!}\2!-L;'j!tH/!uL%5!t^&6!uL%U!{I54!u02!$rx'op!v^3o!sV21!sV0!w6,O2g01g=S8MQ1!':3'[!ty+S8N!um$!+9z$!sD$1|O2S8Of!#>2$f0!s['\O2S8PO2O2S8Q!uI%g01g[S8RQ1RQ8OQ8N!tn%8NQ8P!tG$h6S8S!s{%!tD,Q1cg01h]S8TO1Q1DQ8TO1g01iIS8UQ11!s3%gS8V!s3'jES8Wg01jiS8X!s;'kTS8Yg01l3S8ZQ8Zg01lSS8[g01m3S8\!+W+$m^S8]!uY$zO2S8^g01nAS8_Q!s<&lO2S8`O4g01nhS8aO7g01oHQ!t6&Q8[O2S8bg01ojS8cf0f2g020\S8dg0216S8eg021VS8fO2S8gQ2?Q!s9$26f0f!z+$fO3dg022b!tU%f1O3S8hO4S8ii2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?!#3H&!u'$jf0i2@7__arith!sG$@S8kg023AS8l!y+$EO2S8mQ8j!yM$z!s7$!sk&2F!#H%&S8n!s/'o!sN&!t0%pg023iS8qg024ES8r!sz%f1O3pB0000i2A2Ha!xz$AS8sQ8pQ8q!t9'FO2S8t!39H,AS8ug024iS8vp!#zv$BO2S8w!sX%p!#ry&!se%!sA$x!s4'Ap!#q5$BO2!3:D,!u&$yQ!uc%3CO2S8z!uc,3C!uc+!#5O$!sV%{!s/'|!t~&!uN%3C!uN,!uH'}!uH03DO2S8~!uH090!tL&!'Co&5<O!'Co/S91!t`,!sK+!']K0!wY+!'Da/5!'\g2!un192!u50!s\+!'YU/S93!uL494!wn1!tC$93!t/0!sN$5!uQ'!t\'O2S96!uD-!t>'!u73!s>$!$Yq%!u&17!u&1!sO$A!3?s$!tr18!tr6!sU+!ty59!ty&2GO2S9:!{W-G!tk,H!xr+9;!s/'<!t_02G!tX5=!tX1HO2S9>!tL1?!z@';O2S9@!z@-;!z@,<!tL,A!s/'B!z@1;!tL5C!z@1<O2S9D!tL1E!tL'!z+$F!tL-!yp,34!tL,G!s/'H!tL12!tL5I!tL14O2S9J!tL1KQ8v!#:+%DO!#6N%9L!sX&!s>+O!zk$!~&'!s>&F!sV&!y;3M!z6'[p+05!'HM$9N!z6-!s>$H!z65!s>$I!z67O!z61!sO$J!z67P!z67!sU'!z65Qg025ZS9RQ!'[S&5I!u|+SQ5cO2S9T!st&9S!#54'!s?%U!s4'!'\:+5K!se+V!'\=$!u@2W!w6$j!ux&!sQ&X!w6'j!v8,!w60j!u8&!w68Yg026KS9ZQ!tB&S9[Q!#[2%1Q5cQ1zO3S9\O1S9]!&}O&!t~'L!tS+^Q1JQ1kQ5cQ5bQ9^!u5&Q2A!s3,O3!tC'_g026lS9`!sC'S9a!x<&!s4%b!#Zj+2A!t>,M!t>+c!sO&d!xu%9d!vN0S9eg027SS9fQ!sQ+gQ20!uG&2S9h!#Hb%5c!t00N!t0+i!s]&j!w~%9j!s_$!t0,kg028:S9lQ!sQ+mQ9\!vW'!xD-O!sz+n!sO$!vq$!sm'og028`S9pQ!sD&S9q!sm,!ti/!1V;&S9r!sm%9r!sm,sg029FS9tg029bS9uQ!sL&S9veS9wQ9vQ9!%9V%!t_-x!xY,1l!xY&yO1S9z!s<'j!tI+J!#ED%5b!s</l!xU'!s:3!tj,{Q9`!sE2S9|!~1$y!ze3Q!sG+}!xH&}!zu0S9~Q9f!sS3:!30j$!u8$2S:1!#N-&l!t#,!1^r&S:!#Mf%:2!x?1:3Q9l!sS44Q9y!xA-!sD$!1Gu/!sd'5Q9p!sF2S:6!sd,!tW+!1=++!s5'!sk,7Q9tQ9u!sP2S:8eS:9Q:8!x1$op+05U!sB+:Q!ws,!sA$V!ws3!s<,!ws,!s:2!tQ,;!ws$!sE0S:<!ws4!sG$!1-t&S:=!ws%:=!ws1:>!ws$!sS2?Q!wh3!sG$!0|i&S:!3eP%:@!wh2A!wh$!sS2B!wh1!sD$Y!wh7C!wh$!sF0S:D!wh1!sD$Z!sd+!s5'!sk,E!wh'!sP0S:FeS:GQ:FQ9Zp+05\!#FA$:H!|n,2B!|n%:IO1S:J!s<%p+05]!wt&2BQ5b!s7%!#Fh$!#Fw%!s5'!tS,KQ9`!s@,S:L!#;P&!s4$M!wp/p+05^!s?&N!wk&N!#Gp/S:OQ9f!sN/PQ20!t}&2S:Q!wq&2B!su&_!sM&R!wl&R!wl2SQ9l!sN/TQ:I!wg+p+05`!31s+!sZ'UQ9p!sA,S:V!sZ,!tC%a!s?&W!s3$!s_,X!wV%!sI/YeS:ZQ:Yf4Q8dg02:mS:[g02;SS:\!vE'O2S:]Q:MeS:^O1S:_!vS3b!st&`!vS&`!s]+af;Q8dQ:[Q!su%!{X%S:bQ8jeS:cO1S:d!|<6b!yC+eO2S:f!s}$e!se+gfBQ!sc%h!#5n5!0C%&S:i!t_&i!s`+jfI!t_0!#;P$S:kQ9beS:lO1S:m!#<?8f!s}+!#9s%:o!t,&o!sm+pf4Q8qQ8pfPf0f1O!#Wx$;S:q!#?M,!#Ab,iO1O2S:rO2S:s!#qk$S:tfQ!uT&uQ!#CO-i!#CO9j!sk%v!ym,wf7!tU&V!tU1xQ8pQ9J!t8'yfW!t8&zQ9Gf:!s[&[!s[1{!s[$D!s['|f\!s[&}Q9Af=!s[&`!s[1~!s[$>!s[&;0fa!s[%;1Q9;f@!s[&e!s[0;2!vD4]p+06!#[d'!sr%3ff!sr&4!v>'!sM,Q!#Mw366!#Eg-S;5fC!tL&j!tL16!tL4!#P9%68O!#P9-;7O2S;8!t_,9fk!t_&:!sf&;7O!#Qb869!sq1;O2S;!#L`+;=fF!tk&o!tk1>Q8pQ8~!tA'?fp!tA&@Q8{fI!s[&u!s[1A!s[$t!s['Bfv!s[&CQ8n!#6}$6>!}s%;DQ!#6g,6?!#6g16?!sM&E!#6j&!s8+F!#6m,;G!#6m$!sC+HQ!#6b36@!sB&I!vB%;I!#35&;!#MI%S;K!#6e$!sQ+LQ!#6Z36A!sB&M!#6Z$;M!#6Z0;N!#6Z$!sN+O!#6Z16B!#6Z3;P!#6Z$!sA&S;Q!#6Z16C!s?&R!s3$!s_,S!sz&!sF'T!sY,D!s9&UQ11!#?{'6!#Oj';V!#?{16EO!#?{5!s<%!#?{0!s:+S;W!wK/X!#?~'!sH-Y!#?~76!#Pj&S;Z!wU&Z!#6'&;[!sw'\!#@%'!sV-]!#@%76G!sG+^!w_&^!w_2_!#@%'!sS-`!#@%46!#Nv&!wi0a!#@%'!sF+S;b!#@%46!#Pn&!s5,!sk,c!t3,!#Q=';d!se0!#Ok&S;e!x#'jp+06!#Q-';fQ!#Iq06LO!#Iq56L!x#1!s:0S;g!x#/h!#It'!sH-i!#It76!#OF';j!x#&j!t5&!st'k!#It'!sS-lQ!#Ii66!#O2';!/w/%;m!w|2n!#Ii'!sS-o!#Ii46O!w|7p!#Ii'!sF+S;q!#Ii46!1~5+!s5'!sk,r!t3,!#M3';s!se0!#LU';t!w|'!#=V%6!#Jk'5cO2S;uQ!#TR36!#JH';v!#TR/;v!#=x%Q2A!s3'S;w!x%/xQ9`!sA,yQ!#TE96!#JG';!#Tn%;{!x,&{!#?+&;|!s{'}Q9fQ!sO+~Q!#T896!#JN'<0!sR%<!#og%<1!x41<2Q9lQ!sL+3!#T376!#JO'<4!#T33<5Q9pQ!s?&S<6!#T-76!#JS'<7!sh%<7!sh,8Q5bQ!s?&S<9!sb3Z!wn0<:Q11f5Q:lO1S<;!vs$!3}U$!vM'<<f=!#:u$<=!w:+f!3}G$f8!{z&S<>fE!sL&?!sL,@!sL%@!sL+@fMQ:^O1S<!$8/'zfH!sL%H!#:F&<Bp-!4#2$cQ!#qQ02<4S<CQ11f1O2S<DQ!#qQ'2<RS<E!#p<+YQ8Z!s%$[g02=6S<F!sB7Q8W!s=9\Q11!#qP&|O2S<Gg02=ZS<Hg02>AS<I!sA$5O2S<JO4Q8aO7S<Kg02>dS<L!s{7f3O6S<MO7Q2iQ8ZO1Q<KO8Q8bQ8i!#q,$!#py$!#pp$i2B4__x1pB012Bi2C4__p!s4%C!v<'!v^%|f0O2!'WW'|!#@-$1!#aR&B!s+$Cf0Q!,CH&6`O!,CH$!s5,p+03gO3!#qq$i2D3H24!s3$Di2E3H29!s3$Ei2F3H3!s@%Fi2G3H3!s@%Gi2H2r2!s2$Hi2I2q!s2%Ii2J3H4!s3%Ji2K3H41!s3$Ki2L3H40!s3$L!sk'M3H38!s3$Mi2N2r!sR%Ni2O2q!s2%Oi2P3H37!s3$Pi2Q3H36!s3$Qi2R3H35!s3$R!tr'S3H3!uN%Si2T2r!t?%Ti2U2q!s2%Ui2V3H3!tr%Vi2W3H3!t:%Wi2X3H3!sM%X!s+$Ei2Y3H2!tr%Yi2Z1r!s1$Zi2[1q!s1$[i2\3H2!tp%\i2]3H2!tp%]i2^3H2!tp%^!s+$Di2_3H2!tp%_i2`7__sat!tO&`i2a!s7&!tS%ai2b2z!#va$bi2c!sC%!t]&ci2d!s7&!tK%d!sN'e!s=&!tU%ei2f!s7&!tY%f!sN'g!s=&!xP%gi2h!s7&!tn%!tF+i!s=&!vR%ii2j!s7&!u,%j!sN'k!s=&!u3%ki2l!s7%1!yL%l!sN'm!s=&!u>%mi2n!s7&!u>%n!sN'o!s=&!u,%oi2p!s7&!u#%p!sN'q2H!tA%qi2r2H!um%ri2s3H1!u&%si2t3H!t?&t!|G%!#OT%cO1O2ei2u3H!uW&ui2v3H!uS&vi2w3H!uI&wi2x3H!uE&x!ss%i2y3H!u0&yi2z3H1!tO%zi2{3H!u3&{i2|3H!u/&|i2}3H1!w+%}!to'~3H1!tB%~i303H1!tB$30i312H!tA$31i322H!u<$32i332H!tF$!{X&ri342H!t>$34i352H!t=$35i362H!sJ$36i372H!u^$37i382H!tA$!}<&!{8%5i39!w/&!sO%9i3:!s7&!sl%:!sN$!wF%oi3;!sC&!un$3;!s=$!x3%m!s+$!xg%k!s+$!yC%!#5W$!yw%g!s+$!zS%e!s+$!{/%ci3<!yg&!ut%<!s=$a!s+$`O5Q!$'g$!$'d+5\Q8kQ8mQ8oQ8sQ8uQ8wQ8yQ8zQ8|Q8}Q90Q91Q92Q94Q95Q96Q97Q98Q99Q9:Q9<Q9=Q9?Q9@Q9BQ9CQ9EQ9FQ9HQ9IQ9KQ9LQ9MQ9NQ9OQ9PQ9QQ9TQ9WQ9XQ9YQ9[Q9_Q9aQ9eQ9gQ9kQ9mQ9oQ9qQ9sQ!#i|%xQ9{Q9|Q9~Q:0Q:3Q:4Q:5Q:6Q:7Q!#e=$::Q:;Q:<Q:>Q:?Q:AQ:BQ:CQ:DQ:EQ!#`w$:HQ:KQ:LQ:OQ:PQ:SQ:TQ:UQ:VQ:XQ:ZQ:YQ:_Q:aQ:dQ:gQ:hQ:jQ:mQ!#YG&:qQ:tQ:uQ!#X%&:xQ:yQ!#W],:{Q:|Q!#W9,:~Q;0Q!#Vm,;2Q;3Q;4Q!#UX&;6Q;9Q;:Q!#S|&;>Q;?Q!#SX,;AQ;BQ!#S4$;DQ;GQ;HQ;KQ;LQ;NQ;OQ;PQ;QQ;SQ!#OW$!#OJ$;VQ;XQ;YQ;\Q;]Q;_Q;`Q;aQ;bQ;cQ!#K,$!#Js$;fQ;hQ;iQ;kQ;lQ;nQ;oQ;pQ;qQ;rQ!#FY$!#FG$;uQ;xQ;yQ;}Q;~Q<2Q<3Q<5Q<6Q<8Q!#A{$<:!s+$;Q<<Q<=Q<>Q<?Q<@Q<AQ!#@@:Q!#@1+Q!#@+8Q!#@#9<M!#@&@<JQ<H!#@0%5\!$@i$aO7S<N!#?G-N!#?G<!#??$!#?71f1!$6$$!,[#&Rf!t+%!#?7:!#64&6!'F$$!#?78!s+$D!s+$E!s+$F!s+$G!s+$!'lX$I!s+$J!s+$K!s+$L!sJ-M!s+$N!s+$O!s+$!'lw$Q!s+$R!sz-S!s+$T!s+$U!s+$V!s+$!'m8$!#=Z%!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#=4%!s+$_!s+$`!s+$!#3s$b!s+$c!s+$d!s8-!#4\$f!s8-!#4z$h!s8-!wP%j!s8-!#5^$l!s8-!#5|$n!s8-o!s+$p!s8-!#7A$!#?d$s!s+$t!#Ch'5c!#Ch%!t_%u!s+$v!s+$w!s+$!#:I%!s+$y!s+$z!s+${!s+$|!s+$}!t%-~pB21!#?j$!#@%$!#Ae$!#9^&!s2$!#9R%!s+$!#8G$!#:&$!#9@/!s8$!#7d$!#9&/p!#8wop!#8l5O4!$?q%7!z\$26!4=A$!$>-$!s@+!#Gk$!s5+Q!$>e$Q!$?Z/]p+058O1O2S<O!#HV+!sD%2BO2S<Pf0O2S<Q!|[%!1Im$S<R!|{$<Q!$?M$<PQ<O!#PT%O!sJ$!#:_%!,SG&58O1!#:_3lQ!$@g&<S!$,_+1|!#d='8O!#QC+T!s/'U!$,L/1|!$,E3<V!$,E/8OO2S<W!~T-AS<X!$/4&\O2S<Y!$/,,\!tL,P!tL,Z!s/'[!$-r0\!tL5\!tL1PO2S<]!tL1^Q!$<Z$=!w%&_!sS%!s9$O2Q!$<O1!#dM$!#4f,!tW$`!#>9/!$;51AO!$;50<a!$;55!+cu1!#hQ75!+a'2!tT2b!v,1!s\'D!s\/S<c!vD5d!$215<!$0h0!sN$e!$;5/!+`@$<f!$;52D!#l<85EO!$3}4<g!u&1!sO$F!$3}5<h!tr6!sU+!ty5i!#BGG!$7?'!#b&'<!{`+!s>'!$7?7!#b&&!uE3k!$7?/L!v@%l!$7?2MO!#rn8N!v@7mQ!$7?4O!v@7nQ!$7?:O!v@7oQ9R!$1L'<!uX'9iO2Q!$6u-!$00%!td3q!$6c+!#c%'<r!vZ'j!u\,!$6c4O!vZ:sQ9Z!$1G'<t!#`t4!$/1+<u!#`t/<u!tr&Q2A!s3,!#]N+vQ9`!s>'S<w!#`q:!$/8+<x!sR&y!wn%<y!u{0S<zQ9fQ!sL+{!#`n:!$/L+<|!sR&}!#7@%}!#`n1~Q9lQ!sL'=0!$5{8!$/S'=1!#`+$!#`n,=2Q9pQ!s?&S=3!$5v8!#dW'=!#aX%=4!sh,5!$'~%!sB&S=6eS=7Q=6!$5l+!tP,8!#jc1!t%%!$5V3!t?'!#jc,!s:-!tJ,9!$5V+!tr,:!$5V8!#ea'=!$Dl%=;!yh0S=<!$5V+!sS,=!#j`7!$1&+=!4q3%=>!wb1=?!$5K+!sS,@!$5K5!2/?/!sd'A!$5K+!#ev'=B!$5K5!$1G+!s5'!sk,C!$5K/!#e|'=DeS=EQ=D!$5K+!$0}'=F!$5K2[O!$5K6[!wh1!s:2!tQ,G!$5K+!sE'S=H!$5K8!1op&S=!#xz%=I!wh2J!$5K+!sS,K!$5K8]!sG+L!wh&L!wh2M!$5K+!sS,N!$5K5^!wh7O!$5K+!sF'S=P!$5K5!1bp+!s5'!sk,Q!$5K/!sP'S=ReS=SQ=R!$5K%!$17%=T!#}L-!~B%!$55-!$0h$O2Q:`!wJ/U!$5'%!$1/%=V!#}<45c!sB&W!w@&W!#@A/S=X!$4x%!sN'Y!#}945d!sB&Z!w6&Z!w62[!$4m%!sN'\!$4m2e!s?$!w+0]!$4m%!sA%S=^!$4m2f!s?$!s0$!s\,_!$4j+!sF%S=`eS=aQ=`Q!$4?4g!sI&bO2S=c!uu$!vh'S=dQ!$3y7!-6l&S=e!vP&!$3v'=fQ!$3o7!1-A&S=gO2S=h!s\$g!s\+iQ!$3Q:!,}R&S=j!#6a%k!tB&k!#9X%S=l!#Y0'!$3@7!$o>%S=m!$+L%=nQ!$361n!#?F9o!#>F-S=o!#Z0^!$1f7!,C-$=p!t2$!tj$qQ!$1b1:!#DL86!,?K$=r!tm,s!#[3'!$1T:!$[j/S=t!uS&!tG$uQ!$1J'=t!#Gw96!$\-9S=v!#\F<8pQ<]!t4'wQ;CQ<ZfLQ!$1=$z!$1=/=x!sT$W!sT'yf{!#tx$=zQ<TfO!s[%p+01@!s^1{Q;Bp+01A!sU&|!$1l+!$0B$S=}!$1l/J!#3F16J!#3F&!$-I$!s5%S=~!#3S,>0!$1i%!sC&>1!$1i5!4Z6$S>!#KZ%>2!|\'>!sm+4!$1i%!sQ'5!$1i5L!sB&!$uE%>6!#3V0>7!$1i%!sN'8!$1i2M!s?&9!#3Y->:!$1l%!sD';!$1l2!$CL$S><!s3$!s_,=!s}&!sF'>!sY,!4SM$S>!sl$!$1l'!$%2'>@!$1l2!$O^3!s<,!$1l1!$O^5>A!$1i+!$%Q'>B!$1i8!#F~'>!$f6%>C!#3z&>!$^1%S>E!$1i+!sV,F!$1i8!#Fo'>G!w_&G!w_2H!$1i+!sS,I!$1i5!$OV6>J!$1i+!#G0'>K!$1i5!$OV+!s5'!sk,L!t3,!#ET'>M!se0!#D`'>NQ!$1i-!#D&'>O!$1i2WO!$1i6W!w|1!s:2!tb,P!$1f+!#D@'>Q!$1f8!#C{'>R!w|&R!sv&!st'S!$1f+!sS,T!$1f8!#D%'>!2hh%>U!wy2V!$1f+!sS,W!$1f5Z!wy7X!$1f+!#Dx'>Y!$1f5!2?-+!s5'!sk,Z!t3,!#DY'>[!se0!#C{'>\Q!$1f1!#BD'5cO2S>]!$1f5!1t\&S>!$_:0>!$_:-!s3&S>_!x%/`Q9`!sA,a!$1f;a!t1+b!sR&c!x,&c!#Os0>dQ9fQ!sL+e!$1c;!$LJ'>f!sR&g!x1&g!x12hQ9lQ!sL+i!$1c8!$L\'>j!#Os3>kQ9pQ!s?&S>l!$1c8!1_c&S>m!sh%>m!sh,n!vn$!s?%S>o!sb3e!wk1pQ!#o$~!#o$0!$0%E!#7i$qQ<HQ!$/l+>rQ!$/L/>r!#o'QQ1RQ2B!$/<-2B!$/<?!vH$!-Dn&!s5,!'?|$!#o'~!#o'~!#o'1i3=!#|'$!#ki%=i3>!s7&!#l$$!vp%bi3?!s=&!#}q$?i3@!s7&!#lb$!v$%!#nC$!#o{~!#o{m!#jp'hO1!#o{~!#o{~!#o{up!x=+3?!s+$!xq$3=!$&%+!vS$8!|#$!#nH2<SQ<UQ<VQ<XQ<YQ<[Q<\Q<^Q<_Q!#k-1<aQ<bQ<dQ<eQ<fQ<gQ<hQ!#fxI<jQ<kQ<lQ<mQ<nQ<oQ<pQ<qQ<rQ<sQ<tQ<vQ<wQ<zQ<{Q<~Q=0Q=2Q=3Q=5Q!#^Q$=8Q=9Q=:Q=<Q==Q=?Q=@Q=AQ=BQ=CQ!#Z3$=FQ=GQ=HQ=JQ=KQ=MQ=NQ=OQ=PQ=QQ!#Um$=TQ=UQ=VQ=XQ=YQ=[Q=\Q=]Q=^Q=_Q!#RG'!#Qt$!#QG$!#Po$!#P7,!#Oi$!#O7`!#Ni$!#N4,!#MY$!#Ly>!#Lm0=xQ=yQ!#LI,={Q;BQ!#L'$=}Q>0Q>1Q>4Q>5Q>7Q>8Q>:Q>;Q>=Q!#HN$!#HA$>@Q>AQ>BQ>EQ>FQ>HQ>IQ>JQ>KQ>LQ!#D#$!#Cm$>OQ>PQ>QQ>SQ>TQ>VQ>WQ>XQ>YQ>ZQ!#?V$!#?D$>]Q>`Q>aQ>dQ>eQ>hQ>iQ>kQ>lQ>nQ!#:{$!#:a~!#:a3!$&cN32!$&c+>s!#:^-s!$&cY!-L\&Rf!t+%!#:^:!#55&6!-T^%!#:^~!#:^~!#:^?pB213!vZ$!#:H&p!#4g+!#:2~!#:2y!#:/'!xI$!#:2~!#:2~!#:2~!#:21O4!%Cb%8!%Dd$o!$'G'<P!s@,!#Cv%!s5'!$&Z%!~v[g02?HS>t!#Ful^Q8_!#Fj-u!#Fj$!#GRE3AO2S>v!#GR1w!#3o-u!#3oHS>x!v/'!%NL+f0O2S>y!#GX&3A!s7%z!#_z&f1O2S>{!#424S>|f!/6p/5!'6d+!wN%!'+L&26!#kY'8O1f<!#4I&!#a'%!s@%!$0S$>xQ!s}/jp+05!'4V+!$0n$!'6-&>!0H`$!sL,f7!t$3j!y4-1!s%-!$Uu3?lS>~Q11Q!s+%!$V%$4O2S?0f2Q!%Hc%O4f!sA'3O2S?1O4S?2!#9YB!y\:!xh?g02@JS?3!tY$!$V/$!-y]%2S?4g02@mS?5!y9$`!sG'6O2S?6O3S?7O3!yC1?8!y~A!t7&JQ!sz34!tC+9O3S?:O3S?;Q<HQ?4!t&+<!zG/!ua9?<Q?8O7!zcCi3A4__x2pB013Ai3B4__x3!s4$Bi3C4__x4!s4$C!x;1!%PP%f!,MS%!wb%=O2S?>!{2$??!sG&0!sG&!uH$@O2S?Af2O2S?BO!&C,+f!z'&!s@%CO2S?D!sy%E!sG&3!sG&!y5$FO2S?G!sy%H!#=A43A!s+$!s2%Cf0!{%&<O!#}+&:O!-3q%!s:%o!s:&f5O!$OV$@!%S$,o!{t21!{t-!{l,!#WZ%}!sV,!sF%!{c:!{X0!uj$If1Q!{B%J!{Bv!z+,!$^d%iO2S?KO3S?L!yq$9!yq&!slG?9!zr,?4O3S?MO3S?N!{f0O7S?O!zb+?O!#6'F3A!z6%S?P!z$60!u+&!,6$'?Df0O!v[$R!y_0iO2!vr%S!sL$>f!$1_2!y;0S?Tf0!xE&=!x|+;O!y5%f=O4!y%2!sE$!%gh,5!'>M35:!yE2!'>G%!t#%!#;h,!y-;!x|$!#5V'S?U!y%Z!#H7:!$cx84O6S?V!xpB;!#HR+26O2S?W!x_+Q!#;f0!zdW!t+-1sO2S?X!#5I'Y!zYHX!sd&8HO2O3S?Z!#7;1[O7S?\!zKM2CS?]!wu-dQ1yf!z<%!04I'>z!#4x'?D!u-&^Q1RQ8I!#4Q$_!z<;2CS?`f0!#=%/!'=#$!yN%>!zN+<O1f@!zI4!zk,!z,0!'9/'!%y<%8I!sO,!s?$?]Q!tF/j!s[+!#6$%?!#6$'=O1f;!tF6j!tc&!#>b/>!tF6j!{f-g02APS?ap+05f!sW$Q1i!|`&>!%{+0!3sH$hO1O1S?b!3s1'?cO2S?dQ5ffX!#XoG!$E]$!%#[%?e!u5$zp!&2m%!$E]1!5`m$!wr-000S?f!%U:&!sh$gQ8jQ8x!vX&<!$Gg+?h!s/'i!$?B/2B!$?;3?j!$?;/<PO2S?k!y8-AS?l!$F{>JO!$F{0?m!$F{5KO!$F{ELO!$F{>?n!$F{8M!s\/S?o!uX5p!$Am5?o!#7,1AS?q!$F{/!$Ca$?r!$F{2!$Ca5!s>$!$Ca6?s!$F{5!$Ca6?t!$F{;!$Ca6?u!$b+0!#_59!$F{'!#xg'?v!t0&!s>+!$F{7!#wl&!uE3w!$F{/U!v@%x!$F{2VO!$-[8W!v@7y!$F{5X!v@7z!$F{;X!v@7{Q!%W7-!#xQ'?!$B^%?}!so&?|!$G51!sZ+!#wA'?~!#sU/!u0&@0!$GG+!#zd'@1!v~'j!v$,!$GG4X!v~9@2Q9ZQ!t=&S@3!$GG5!#x@'@4!#vU/@4!#vU,!s3+!#s2'@5Q9`!s>'S@6!$GG;!#x['@!$~C%@!5{e%@8!#vR0@9Q9fQ!sL+:!$GG;!#y='@;!sR&!11H%@<!#vR0@=Q9lQ!sL+>!$GG8!$>;'@?!#vR3@@Q9pQ!s?&S@A!$GG8!$>?'@B!sh%@B!sh,!$Bd&!sB&S@DeS@EQ@D!$GG+!tP,F!$GG2!t%$!$GG3!t?'!$$A,!s:-!tJ,G!$GG+!tr,H!$GG8!$?d'@!$B]%@!$B]1@J!$GG+!sS,K!$GG8!#}C'@!$B]%@!$B]1@M!$GG+!sS,N!$GG5!#}'&!w^0O!$GG+!#}K'@P!$GG5!#|o&!s5,!sk,Q!$GG/!#}A'@ReS@SQ@R!$GG+!#|f'@T!$GG2dO!$GG6d!wh1!s:0S@U!wk/V!$GJ+!sH,W!$GJ8!#|p&S@XO2S@Y!wn$X!wn2Z!$GM+!sV,[!$GM8!%Kn'@!3CJ%@\!wn2]!$GM+!sS,^!$GM5g!wn7_!$GM+!$Aj'@`!$GM5!2Hp+!s5'!sk,a!$GM/!$B#'@beS@cQ@b!$GM%j!#@S$@d!$GM/kQ!$GM1k!#A>%!#AM%!s5'!t=,e!$GW%!s@%S@f!$GW5!#Ag%@g!|:&g!#B;/S@h!$GW%!sN'i!$GW5m!sB&!%d7%@!%d71@k!$GW%!sN'l!$GW2n!s?$!w60m!$GW%!sA%S@n!$GW2o!s?$!s0$!s\,o!$GW+!sF%S@peS@qQ@p!$GW460!sI&r!ur&r!ur&S@s!$GT76!1xs&S@!$B4%@t!zq&S@u!$GT761!sY+v!sY&v!sY+w!$GQ:6!1d^&S@!$Y]%@!$Z'%@!$Z'&S@z!$GQ?67!#>9'12;S@{!$GN1!sF%!#?q468!#>q-S@|!#w=+|Q:zQ9A!#w=';0Q:}Q9;!#w=':yQ;1Q9G!$GN@C!tg1}!$GK2C!#Dt86D!tg1~!$GHCFO!#F}-A0!tD-A1!$GH+A0!#HD9!%Hv$!$GH5A2!#yM98pft!$FK/A3Q8pQ?k!tE'4fu!$FT$A5Q?h!#yq+wQ=zQ<Z!#yq'=yQ=|Q<TfRQ!$GM'E!t$16!$GM%F!sw&7!$GM+U!{>%A8!$GM/V!#3F16V!#3F/!s5+!|\+A9!$GJ%!s@%SA:!$GJ5!$Sg$SA!$\{%A;!#3F0A<!$GG%!sN'=!$GG5X!sB&!$\q%A!$\q1A?!$GG%!sN'@!$GG2Y!#3F3AA!$GD%!sA%SAB!$GD2Z!#3F&6Z!s\,C!sw&!sC%SAD!sV,[!s9&EQ!$GA-!#DC'A!$\_2!$={$!$GA3!#Cz&!#<>,!$>M+AG!wE/H!$GD+!sH,I!$GD8!#BX'AJ!wO&J!t5&!st'K!$GA+!sS,L!$GA8!#BB'A!%Ve%A!%Ve1AN!$GA+!sS,O!$GA5!3?n/!sd'P!$GA+!#B_'AQ!$GA5!36W+!s5'!sk,R!t3,!#BV'AS!se0!#B0'ATQ!$GA-!#AX'AU!$GA2cO!$GA6c!w|1!s:2!tb,V!$GA+!#BH'AW!$GA8!#AZ'AX!wy&!#A61AY!$GA+!sS,Z!$GA8!#AW'A!,pb%A[!wy2\!$GA+!sS,]!$GA5f!wy7^!$GA+!#At'A_!$GA5!#At+!s5'!sk,`!t3,!#A{'Aa!se0!#AK'AbQ!$GA1!/ZZ/SAc!$GA5!2MF&SAd!#Oj/Ad!#Oj,!s3+!tg,eQ9`!s>'SAf!$G>;m!t-+g!sR&h!x&&h!#Oj0AiQ9fQ!sL+j!$G>;!/Qg&SA!$^C$SAl!x-&l!x-2mQ9lQ!sL+n!$G>8!/Lp&SAo!#Oj3ApQ9pQ!s?&SA!&#'87!#@r'A!&#'%A!&#'+As!vk$!$tU%At!sb31!wh1uQ!$3[<Q1!$#`?!$3#E!#p91?!tA$vO3SAw!#p3'!#gc>!tP$Rf0!#nr$!se%x!#>`%Bf0p+076O!%Cq$!$E~~!$E~~!$E~,D!$EE%!$-T$Di3E!s7&!$-k$!sx%!$2\$!$2nFap!$,{+!$2n~!$2n`p+060!#i/$6!xQ'y!$2v~!$2v~!$2v~!$2v1!s+$!y%$3D!#l,G?eQ?fQ?gQ?iQ?jQ!#j51?mQ?nQ?pQ?qQ?rQ?sQ?tQ!#f#I?vQ?wQ?xQ?yQ?zQ?{Q?}Q@0Q@1Q@2Q@3Q@5Q@6Q@9Q@:Q@=Q@>Q@@Q@AQ@CQ!#]4$@FQ@GQ@HQ@JQ@KQ@MQ@NQ@OQ@PQ@QQ!#Xn$@TQ@VQ@WQ@ZQ@[Q@]Q@^Q@_Q@`Q@aQ!#TJ$@dQ@eQ@fQ@hQ@iQ@kQ@lQ@mQ@nQ@oQ!#Pr'!#PJ$!#Ou$!#OH$!#Nh,!#NE$!#Mk`!#MH$!#Ln,!#L;$!#K[;A3QA4Q!#K7OA6Q;BQ!#Jq$A8QA9QA:QA<QA=QA?QA@QAAQABQACQ!#GH$!#G;$AFQAHQAIQAKQALQANQAOQAPQAQQARQ!#By$!#Bg$AUQAVQAWQAYQAZQA\QA]QA^QA_QA`Q!#>P$!#>>$AcQAeQAfQAiQAjQAmQAnQApQAqQAsQ!#9x$!#9^{!#9X$Aw!%IG&fO2SAzO3SA{Q<HQ?L!#9^MQ1JQAx!sj$Q?Q!#9]~!#9]~!#9]ApB213!s2$!#9G~!#9G~!#9GA!x4$y!x4%!#9M&!3&'$!#9J~!#9J~!#9J~!#9J<!}H3!$/j%!}MI8^Q<HQAz!}4B!#\C&fO2f!%aO$@O!'Lw,fQ?dQ5fO4g02Bap+05g!$$q%?Q?c!sZ$!$RVZ!$1\Q!$RmA!$7`%!$16n!#4n%W!$8[G!$GD$!#G{'!$?QDp!$T#/d!$T&&Q?Q!$0X51J!$7t$!#B{$|!#6c%!$ES&RQ3AQA|!#Lu+!$0h+2C!$/?&p!'@h$p!'3>%31O!$F#%O4Q8EQ1!s%%U!xf&h!xT&@!tA$!7%B,]!&ha$!6xS'A~O4i3F2bspB013FO2!st6!$/=&A!st%A~!&ue$3F!'5M/h!yu$p!$/u&ep+05dp+05cp+05_p+05^p+0!#xd%p+0!#}T$Zp+05Yp+05Xp+05Wp+05Vp+05Up+05Tp+05!5EP%!'64,!5=7$5!5EP-5lp+05kp!'4<'!'5M$!';c$!'6d$!s[%!'7#,!'5M55!5EV55!5EV/!uK-bp+05!|e$!-\9+5A!sL%!'7+$!s=,>O!-=2+5=!sJ%Mp+05Lp!'9&4!'6X+!vBKSp+05Rp+05Qp+05!5E`$5!5E`%5!5E`%5!5E`2!xT/k!xT&C!xT,Q?PQ!$?8$7p!&\[&!sn$D!$?8$E!$7m5!sE$!&sc-!/1@%!$6i,!/3@1!%O^'!$4x$O2g02D!s4$mp!x<-!vF$!v2$CO2SB0p+04WO5g02EASB1!u<&m!tQ&EQ1SQ8GO1SB2O2Q1]Q27QB0O1!sX$F!y+$n!sx+E!t,&G!tR&SB3p+04XO5Q!t$+n!t$&F!$8',A!51R$B4!$7y%B5!t:&1QB3!t:&G!wk$o!t,+F!t:&!s{$E!'&i$Y!t7/o!t7&G!t7&2d!t&%6O2Q1!+^J%5F!t+&Hbp+060!sw+G!t+&!y]$F!t+%Z!t+-!#P9&5H!,X&%!-:X%5G!sw&Iop+061!sj+H!sw&!ta%O2SB7p+04[!sz/1!sz&I!$;>6!s+%g!$;='B8!s1,9!vM%1}QB7!tN&KEp+062!tA+I!tN&!|0$HO2SB:p+04\!tN/!#@6%5J!tN-!78,%SB;!t2%30QB:!t2&LSSB<g02MfSB=p+063!sg&KQB2O2SB>!zX&LO1f5!$=2M!6YG$SB!#=-%!s9$!$=24S!#mU/!#\e%B@!#Pi;!$;x1WO!$;x0BA!$;x5X!sK/SBB!#r]9!$4T$!sN,C!tf5D!$;~8Z!s_1E!$6p3BF!$6p5BEO2SBG!#;0/ASBH!$<%/Y!sy%I!$<%2Z!#v385[O!$8g4BJ!$<%5\!$8g5BK!$<%;!-bu$BL!t|3M!$<+P!#ll'BN!t3&!s>+!$<+7!#l?&!uH3O!$<+/b!tk%P!$<+2cO!$<+8d!vC7Q!$<+5e!vC7R!$<+;e!tV%S!vC3T!$<//!#lI'BU!#df$BV!sr&BU!$</1!&SJ%!ty3!&k{,!#n4'B!&k{0cO!$;u8e!vo:YQ9Z!t='SBZ!$;u5!#l/'B[!#k1/B[!s[&\!#k4$!s6&!#k4,B]Q9`!sN,^!$;x;!#lz'B_!sR&!&Xz%B`!#k40BaQ9fQ!sL+b!$;x;i!sx+!&kz%B!3t$%Bd!#k40BeQ9lQ!sL+f!$;x8!0PH&SB!#lW%Bh!#k7-BiQ9pQ!sB+j!sk,=kQ=j!sN,k!%\&&!%3z%BleSBmQBl!$;a+!t9,n!$;a2kO!$;a6!#p<&!#ta,!s:-!tJ,o!$;a+!%Mw'Bp!$;a8!#pm'Bq!wO&q!yT0SBr!$;a+!sS,s!$;a8!#p['Bt!wK&t!wK2u!$;a+!sS,v!$;a5!#pT'Bw!wG0x!$;d+!sI,y!$;d5!#pF'Bz!s8,!sn,{!$;g/!sS,|eSB}QB|!#~O+!#pM'B~!#~O21O!#~O61!wn1!s:2!tQ+C0!#~L+!sE'SC1!#~L8!05l&SC!$Ox%C2!wn1C3!#~L+!sS,4!#~L8!01E&SC!'@W%C5!wn1C6!#~L+!sS,7!#~L5!$4F'C8!wn/C9!#~O+!sI,:!#~O55!sD+;!s8,!sn,<!$;g-!sS-=eSC>QC=!$/G%7!#?r$C?!$/G/8Q!$/G18!$/G08!$/G2C@!$/G%!'31%CA!$/G59!sB&!#?M%CB!$/G0CC!$/G%!sN'D!$/G5!'3`$SCE!wF&E!wF2F!$/G%!sN'G!$/G2!$0d$SCH!w<0I!$/J%!sD'J!$/J2<!s?&K!s3$!s_,L!$;m'!sI+MeSCNQCM!$;m5!%xk%CO!ux&!%P3$O2SCP!$;m8=!w~+Q!sY&Q!z}&SCR!$;m8!/jV&SCS!sY&S!sY+T!$;m;!/^X/SCU!sa&!#<v$O2SCV!$;j@!+`#&C!%WL&CX!$;m2D!#?Z86EO1O2SCY!x3,Z!$;psPO!$;p-C[!$;p2P!#Dc86Q!tj%!&3$'SC]!$;sCSO!#Fr-C^!tG/_!$;s+C^O!#H<8!%QU$!sg,`O2SCa!tP,b!#oDx!~n%!%g8%Cc!~n0c!~n3c!~n1c!~n4d!~n&!%gD%Ce!~n6!%ft%Cf!z'&f!~n2g!~n&!sN'h!~n6!%g+%C!3kt%Ci!~n2j!~n&!sN'k!~n3!%g4%Cl!~n0!$GZ%!sD+!$GZ26!%gH%C!}\$g!s_,p!s}&!sF'q!sY,h!s9&rQ!$;=-!#C`'Cs!#;l2iO!#;l6!#C?&!#;l-!s:,!tX,t!#;l+!#Cr'Cu!#;l8!#B1'C!$H%%C!$H%&!st'w!#;l+!sS,x!#;l8!#As'Cy!w\&y!w\2z!#;l+!sS,{!#;l5!#Ap'C|!wf0}!#;l+!sI,~!#;l5!#Ac'D0!s8,!sn+D!t9-!sP,2!sh0!#Ad'D3Q!$;@-!#A1'D4!#E]1!$2W$!#E]2!$2m'O!#E]+!s:-!tb,5!#E]'!$3H+D6!#E]7!$3,'SD!&s7%D7!x#1D8!#E]'!sS-9!#E]77!#A6'D:!x#%D:!x#1D;!#E]'!sS-<!#E]47!#A3'D=!x#/D>!#E]'!sI-?!#E]47!#A3'D@!s8,!sn,A!t9,!sP,B!sh0!#A&'DCQ!$;F07!2xu'5cO2SDD!#O;479!sd+E!#O;/DE!#;Y%Q2A!s3,!tg,FQ9`!s>'SDG!#O8:7!06M&SDH!sR&!$_J%DI!#O80DJQ9fQ!sL+K!#O8:7!03%&SDL!sR&!$EI%D!$EI1DNQ9lQ!sL+O!#O877<!su+P!sO&Q!x80RQ9pQ!sB+S!$;I8!#@N'DT!sO&UQDT!sk,V!vq$!sB'W!se3!#@Z'DX!sI&YQ!$$o[!#tQ:u!#sG'!#vjE!$;q1B!xj$SDZ!#rq&8!$%8D>!x}'1Jf!sh%SD[!wc'!$%C-Cp+06eO!&ZC$!$%H~!$%H~!$%H~!$%H~!$%HVz!$%@%=!xD&\!$;g~!$;g~!$;g~!$;gbB?Q!#i|=BAQBDQBFQBHQBIQBJQBKQBM!#eV0!#en-!#eb,BNQBOQBPQBQQBRQBTQBVQBWQBXQBYQBZQB]QB^QBaQBbQBeQBfQBiQBjQBkQ!#]:$BnQBoQBpQBrQBsQBuQBvQBxQByQB{Q!#Xn$B~QC0QC1QC3QC4QC6QC7QC9QC:QC<Q!#TJ$C?QC@QCAQCCQCDQCFQCGQCIQCJQCLQ!#Pl'!#PD$!#Oo$!#OB$!#Ne,!#N?$!#Mb>:yQ:}Q9G!%Zk<!#M?$!#Lb,!#L/$!#KIzCcQCdQCeQCgQChQCjQCkQCmQCnQCpQ!#Gr$!#Ge$CsQCtQCuQCwQCxQCzQC{QC}QC~QD1Q!#CH$!#C6$D4QD5QD6QD8QD9QD;QD<QD>QD?QDAQ!#>q$!#>_$DDQDFQDGQDJQDKQDNQDOQDRQDSQDVQ!#:;$!#9vu!%?kGg02ONSD!%7O$`Q13Q2DO1O3!%Gi$!s>,;O3SD^!%7b&D_!#:yH!t4%DZQAz!sw&^!#:nM1!%?R%!7FL'SD`!s;%QD[!$8/$2H!#:~;]!#:~~!#:~~!#:~~!#:~~!#:~]JQD\!x?,!#:y~!#:y~!#:y~!#:y;O7Q1qQ!$#-&B>!8=t&2P1SD!1ik&!$#5'O2O1!$6>+O4QB<!sb&4!$#j%LQB5O2SDb!%@O%M!$#jQR!#W3$Dc!#@G$!s9$!$#j4T!#Z0/!#I'&d!$#jAB!t$$e!#yj+B!'r>+!#}l/!st$f!#~x8[O!#^C-Dg!#yd3D!&Z%6DgO2SDi!#3t/ASDj!#~x/Z!sy%k!#~x2[!#a;,!#}f/!tv$l!#~i5]!#{L5Dm!#~i;]!tG%n!tm3o!#~iP!$kj'D!#b`&!s>+!#zx$:f!u11q!#~R/c!tT%r!#~R2d!uu/S!uu3s!#~C5f!uu7t!#~C;f!tG%u!uu3v!#~C/!$jp'Dw!#OZ%!zR'Dw!#~C-B\!tq3y!#~;+!$#0'Dz!vA'j!uZ,!#~;4!$kO&!sy3{Q9Z!#}6'D|!#U~+B_!#Ul/!#|_&D}O2QB!&MB-D~Q9`!sF+E0!#Ug/B!'j1%B!'j11E1Q9f!#|b'E2!#UJ2!#|7&E!/bm%E3!#U80E4Q9l!sL,5!#U8/!#|I&E6!#T~-E7Q9p!sB,8!%:58!#_S'E9!sO&:QE9!sk,;!#s|%!sE+<eSE=QE<!#}U+!#a#'E>!#}U2!t+$!#}U3!tB'O2QBq!vx-E?!#}F+!tf,@!#^g/BtO2SEA!w&$t!xP0SEB!#}7+!#a2'EC!#}78!#a;'ED!w8&D!w82E!#}7+!sS,F!#}75!#an'EG!wF0H!#}7+!sI,I!$ru5!#aK'EJ!s8,!sn,K!#}7-!sS-LeSEMQEL!#hI+!#aF'EN!#hI22O!#hI62!wP,C!#^3-EO!#h:+!#aM'EP!wP0C5!#h$%5!wM2Q!#h$+!#aH'ER!#h$8!#`y'E!'wH%ES!wM2T!#h$+!sS,U!#h$5!#aT'EV!wM0W!#h$+!sI,X!#h$5!0~P&SEY!s8,!sn,Z!#|n/!sS,[eSE\QE[!#p~%!#{v%E]!#p~/9Q!#p~19!#p~&CB!w>/^!#pt%!#{x%E_!#pt/C!+2b%CE!#pg0E`!#pg%!#{k%Ea!#pg5!#{P%E!/t;%Eb!w/2c!#pg%!sN'd!#pg2!#{U%Ee!v}0f!#pg%!sD'g!s],COp+06=!sR,h!#|J+!#|#%EieSEjQEi!#|J5!'\6%E!&Wp%E!%<s&SEl!#|J8!#b;'Em!sY&m!zY&SEn!#|J8!0d2&SE!'eQ%Eo!sY+p!#|J;B!s\&!#5i%!$2O%Eq!#8B%SEr!#|J4!#{U%12;SEs!#|82EO!#|88!0Nh$Et!wl,u!#|8g!#{F%!t[$v!#|%2Q!#|%9!03u$Ew!t[,x!#|%4!#zv%!t$$y!#{b,`!sy3!#{b&UO!#DE-EzO2SE{!t1,|!#{b~!#zj%E!&XB0d!}b3d!}b+f!}b/~!}b&!#zl%F0!}b1!'mA%Ci!}b1F1!}b&!#z_%F2!}b6!#zD%F!#>L%F!#>L1F4!}b&!sN'5!}'-q!}U/F6!}U&!#z]%F7!sP-rp+06h!sR,8!uf&!#zv%F!'SO%p+06!u;%SF:Q!#{1-!#y}'F;!#9f2j!#9f7j!#9f,v!vj-F<!#9f+!#z+'F=!#9f0!%C,%Cy!#9f0F!'{,+!#yr+F!'{,8!#yR+F!'{,%F!'{,1F!'{,+!sS-!&pd,D!%+f/F!'zv+!#yf+F!'zv,D!-|P%6n!#9B,FE!v1,!#?B'FF!#:+/!#>q'FGQ!#zD,!#y8+FH!#zD2!$<33!s<,!w:%D7!w:/I!#z5+!#>w'FJ!w:0D:!w:%D:!w:2K!#y{+!#>^'FL!#y{8!#>C'F!#tm%F!#tm1FN!#y{+!sS,!%;8,DB!w:0P!#yi+!#>Q'F!%;%,D!,&7%7!$;F-FR!v1,!#>F'F!%:r'!s>$!#=k'F!%:r&!#xF&FU!#JH+DH!#JH/!#wo%O2QDI!v}/VQ9`!#x4'FW!#JE/DM!vv&M!#JE0FXQ9f!#wo'FY!#JE2!#wD&F!&pN%F!&pN1F[Q9l!sL,\!#Ij+DW!va0]Q9p!#wM'F^!sN-YQDX!sN,_!uX$!#wR%F`Q!#wu1!#<,'Fa!sI&bQ!#wu~!#wuT5O2O3SFc!#wu\5O2SFd!w%'!#cu-Dp+06fO!#wu~!#wu~!#wu~!#wu~!#wud>!xD&e!#wu~!#wu~!#wu~!#wubDcQ!#b/=DeQDfQDhQDjQDkQDlQDmQDo!#wuGDpQDqQDrQDsQDtQDvQDxQDyQDzQD{QD|QD~QE0QE1QE2QE4QE5QE7QE8QE;Q!#WZ$E>QE?QE@QEBQECQEEQEFQEHQEIQEKQ!#ST$ENQEOQEPQEQQERQETQEUQEWQEXQEZQ!#OQ$E]QE^QE_QE`QEaQEcQEdQEfQEgQEhQ!#L?'!#Ko$!#KB$!#Jm$!#J8,!#I|$!#IG>!#wuD!#I3$!#HV,!#HB$!#G\zE}QE~QF0QF1QF2QF4QF5QF6QF7QF8Q!#D^$!#DQ$F;QF<QF=QF>QF?QFAQFBQFCQFDQFEQ!#@y$!#@g$FHQFIQFJQFKQFLQFNQFOQFPQFQQFRQ!#=7$!#<}$FUQFVQFWQFXQFYQF[QF\QF]QF^QF_Q!#:;$!#9vu!#vrPFc!#vrX!#v`'Fd!#v`>Dp+06^!#9i~!#9i~!#9i~!#9i~!#9i]JQFe!#v`~!#v`~!#v`~!#v`Q4QDb!%,f%!#v[+!#u~&!#v[2g02Q5SFf!sb&5!#v`%MQB6O2SF!0,4%!$wLS!$v~$SFh!#?2$!s9$!#v`4U!#UE/!#Gn&i!#v`BCO2SFj!#v`,!+l]+!#uT/!st$k!#v`8\O!#YA-Fl!#r%3F!#tx6FlO2SF!#tq2Fo!#v`/[!sy%p!#v`2\!#[r,!#u]/!tv$q!#v`5^!#si5Fr!#v`;^!tG%s!tm3t!#v`P!%c4'F!#__&!s>+!$vK7!%b_+!uH1v!#vw/d!tk%w!#vw2e!v4/u!sj3x!#vw5g!v47y!#vw;!2K2$Fz!v43{Q9R!$tI'F|!s`&:n!#ve-D}!t_3}!#ve+!#wR'F~!vF'j!uH,!#ve4g!vF9G0Q9Z!#uz'G1!#ve,c!#ve0!#uh%G2O2QBd!#SF,G3Q9`!sF,4!#SF/E!90g%E3!#SF0G5Q9f!#u}'G6!#SF/=k!#S;$=k!#S;0G7Q9l!#v#'G8!#vZ/!#uN&G!'8//G:Q9p!sB,;!#vZ8!#[W'G<!sO&=QG!$gQ+G>!#mh%!sE+?eSG@QG?!#vZ+!#\q'GA!#vZ2!t+$!#vZ3!tB'O2QBt!vm/B!#vZ+!tf,C!#[4/EDO2SGD!vw$D!#[70GE!#vZ+!#]H'G!'7d0Bz!$tY%z!v~2G!#vH+!#]l'GH!#vH4!#u2+GI!w40J!%j?+!sI,!'7U,@!z}&61!#[7,GL!#v6/!#]y'GMeSGNQGM!#cN+!#]Y'GO!#cN23O!#cN63!w+,C5!w+/P!#cN+!#]`'G!'6~0E!$kL%ES!w%2R!#cN+!#]m'GS!w%0C!9;+$QC;!w%2!#u|,!#]s'G!#u|6!#]y'G!#u|/G!#u|,!sI,!#u|6!1p_&SGY!s8,!sn,!#u|0!sS,[eSG\QG!#u|&!#u6%G!#u|0:!#k@2!+~u&QCE!w+/!#u|&!#uE%G!#u|0Eb!w#&b!#k@0G!#u|&!#u8%G!#u|0CK!vz&K!vz2b!#k3%!#u8%Gc!#uo2!#tz%Gd!vp0e!#k@%!sD'f!s],Ekp+06>!sR,g!#uo+!#uL%GheSGiQGh!#uo/;F!uQ%;!&M~&SGj!#ub8!#`$'G!#v=%Gk!z,&SGl!#ub8!9A;&SG!#v=%G!#v='Gn!#ub;C!s\+!%oc%Gp!sd&p!#7B%SGq!#ue4!#u&%12;SGr!#ue2F!#ue9!+yG$G!#>K'SGt!#ueg!#u&%!t[$u!#ue2R!#ue9!1%B$G!+]{+Gw!#ue4!#ty%!t$$x!#ue+Ez!sy3!#ue&VO!#CJ-GyO2SG!#=}'SG{!#ue~!#tw%G|!}K0e!}K3e!}K+i!}K/}!}K&!#u-%G~!}K0F!#=H%F3!}K1H0!}K&!#ty%H1!}K1!,O}%Co!}K1H2!}K&!#u-%H3!|l,F!#=A/H4!}>&!#u+%H!#v&,F:p+06i!sR,6!uY&!#uE%H7Q!#uX'!&>7%H8Q!#uX-!#t['H9!#902k!#907!%3A,Cy!v]-H:!#90+!#tt'H;!#90/F!+J;$QF@!#900H<!#90+!#>o'H!'g|0D!,Tv%D0!vg2>!#90+!#>V'H!$kF,FF!vl0@!#8v+!#>F'HA!sU-!,kA%6!%2B-HB!uw,!#>@'HC!#9N-!#u-+HDQ!#uF-!#=N'HE!#uF2!$4B3j!#t>-O2QD:!w$/F!#uF+!#>/'HG!w$1!#qN%FM!w$2H!#uF+!#=n'HI!w$1!#yH%D!#yH1HJ!#u4+!#=n'H!#@L,FS!w$0L!#u4+!#=a'HM!sU-T!sD&!$3d-HN!uw,!#=V'HOQ!#u4-!#<{'HP!w$&!#tL&HQ!#u4,L!#u40!#t:$O2QDM!vk/RQ9`!#tW'HS!#Hl/F!+`G%FZ!#Hl0HTQ9f!#tL'HU!#Hl/D!'PE%D!'PE1HVQ9l!#tY'HW!#H9+F`!vV0XQ9p!#tY'HY!sN-bQF!+s{+HZQ5bQ!#t^&H!'Oc'!#u%&!#;L'H\!sI&]Q!#u%~!#u%T6O2O3SH^!#u%\6O2SH!&jp1!#b>$Ep+06gO!#u%~!#u%~!#u%~!#u%~!#u%d?!xD&`!#u%~!#u%~!#u%~!#u%bFhQ!#`P=FjQFkQFmQFoQFpQFqQFrQFt!#u%GFuQFvQFwQFxQFyQF{QF|QF}QF~QG0QG1QG3QG4QG5QG6QG7QG8QG:QG;QG>Q!#V%$GAQGBQGCQGEQGFQGGQGHQGJQGKQGLQ!#RG$GOQGPQGQQGRQGSQGTQGUQGWQGXQGZQ!#NV$G]QG^QG_QG`QGaQGbQGcQGeQGfQGgQ!#KQ'!#K6$!#Ja$!#J4$!#IT,!#I@$!#Hc>!#u%D!#HO$!#Gr,!#G^$!#FxzG|QG}QG~QH0QH1QH2QH3QH4QH5QH6Q!#D/$!#Cz$H9QH:QH;QH<QH=QH>QH?QH@QHAQHBQ!#@\$!#@J$HEQHFQHGQHHQHIQHJQHKQHLQHMQHNQ!#=+$!#<r$HQQHRQHSQHTQHUQHVQHWQHXQHYQHZQ!#:;$!#9vu!#u%PH^Q>q!#u%^H!,2k$!#u%9Ep+06_!#9i~!#9i~!#9i~!#9i~!#9i]JQH`!x?,!#u%~!#u%~!#u%~!#u%G5QFg!:&x'!%xL&op!$l^9!#t|'6!#t|%N!0VJ$H!%pW&!$l^R!$l8$SHb!#?,$!s9$!#t|4V!#T\/!#Gi&c!#t|BEO2SHd!#o}+Dg!#X>'F!#s+2He!#t|8]O!#XX-Hf!#p-3Hg!#p-5HfO2SHh!#3o/ASHi!#t|/!%k$$Hj!#t|2]!#[1,!#sy/!tv$k!#t|5_!#qn5Hl!#t|;_!tG%m!tm3n!#t|P!&Xr'H!,f4'!s>'!#q\-@U!u93p!#tm/!%jb$Hq!#tm2f!u}/z!sj3r!#tm5h!u}7s!#tm;h!tG%t!u}3uQ9R!$j{'H!''{&B[!#tm-G!zL4w!#tm+!&XM'H!{,'!s>+!v7%=h!sb1yQ9Z!#sk'Hz!#tV,g!#Re+BhO2QE3!#R]-{Q9`!#sn'H|Q9bQ=l!sC'}Q9f!#sV'H!,%[0E!%G/%E!%G/1I0Q9l!#sX'I1!#t3/!#s#%!#RM-I2Q9p!#s@'I!+G<9!#ZA'I!'%z%I5QI!+G?+I6!#kt%!sE+7eSI8QI7!#t0+!#[['I9!#t02!t+$!#Yv&BwO2QED!vC-I:!#sy+!tW,!#]i0B!#d7%Bz!#Yg0I!+Fg,!#[x'I!#]i0EJ!vi&J!vi2>!#Yg'!#s5+I?!#sv5!#\J&!vw0@!#ss+!#\j'IA!$k=5!#\3'IB!s8,!sn,!+FX/!sS-DeSIEQI!+FX+!#s0+I!&hw34!w%/C8O2QES!w%/!+F:+!#s:+I!'&[0C;O2SIIQ20QC!+Jm1I!+F'+!#s=+I!'&L0E!7Qk%EY!w+2L!#ao+!#\`'IM!#sy57!w+7N!#a~+!#]-'IO!#sv5!%Mp&SIP!s8,!sn,!+Et/!sS-ReSISQI!+Et%!#s0&I!+Et/6;!#iQ+CHO2QEb!vz/!+Ej%!#s5&I!+Ej0CK!zx%CK!#iG0IW!#iG%!#s5%IX!#iG0!+cH%CO!vm2Y!#iG%!#s5%IZ!#sl2!#rw$!vc0[!#iQ%!#s:%I!+F+,;Fp+06?!sR,]!#si+!,FI%I^eSI_QI^Q:_Q;J!#sN8!#^M'I`O2SIaQ20QI`!y]&SIb!#sQ8!%f{&SI!+,r%Ic!sY+d!#sQ;!,Dp&!#4:%!+F4%Ie!#a|%SIf!#sN4!#rk%12;SIg!#sN2G!#sN9HO1O2SI!#>d'SIi!#sNg!#rk%!t[$j!#sN2S!#sN9T!t[%k!t[,l!#sN4!#rb%!t$$m!#sN+Gy!#sN:!&0|/SInO2SIo!t1,p!#sN~!#r`%Iq!|{0f!|{-lO2QF!#<?-Ir!|{&!#re%Is!|{1!$pl%Co!|{2t!|{&!#re%Iu!|{1r!|{&r!|{2v!|{&!#rr%Iw!|G,H7!|q0x!|q&!#rp%Iy!sP-8p+06!&#Q+Iz!}`&!#s1%I{Q!#sD'!'1]%I|Q!#sD-!#rG'I}!#8G2!%%0/C|O2QF@!vN/~!#8G+!#rQ'J0!$eS0!'%s%D0!#8D0J1!#8D+!#=t'J2!#o30!$mP%D!$mP1J3!#8D+!#=j'J!,jF,HC!v]/J5!#85+!#=]'J!,j7,H!0NJ%7!%$@-J7!#93'!#ru+J8!#8e-!#ru+J9Q!#s5-!#<V'J:!#s52!$1A/D=O2QF!#o9-J;!#r~+!#=$'J!,is0D!#w$%D!#w$1J=!#r~+!#<v'J>!vq1C!vq&C!vq2!+_l+!#rO+J!+_l,HO!vq0!+_]+!#rH+J!$mw,H!0>X%7!$0f-JC!#r~+!#<^'J!'%y%!s>&!#<''J!'%~&!#r>&JF!#r~,P!#G?+DQO2QFZ!vc/GQ9`!#rA'JH!$i+0!%xS%D!%xS&!s['IQ9f!#rA'JJ!#rv0!#?f%D!#?f1JKQ9l!#rN'JL!#G#+H[!vN0MQ9p!#rN'JN!sN-]QH\!sN,OQ5bQ!#rS&JPQ!#rv1!#:q'JQ!sI&RQ!#rv~!#rvS6OO2O3SJS!#rv[6OO2SJT!w%'!#`3-Fp+06hO!#rv~!#rv~!#rv~!#rv~!#rvd@!xD&U!#rv~!#rv~!#rv~!#rvbHbQ!#^J=HdQHeQHgQHiQHjQHkQHlQHn!#rvGHoQHpQHqQHrQHsQHuQHvQHwQHxQHyQHzQH{QH|QH}QH~QI0QI1QI2QI3QI6Q!#To$I9QI:QI;QI<QI=QI>QI?QI@QIAQICQ!#Q8$IFQIGQIHQIJQIKQILQIMQINQIOQIQQ!#MV$ITQIUQIVQIWQIXQIYQIZQI[QI\QI]Q!#J^1!#J-$!#IY$!#H|,!#Hh$!#H3>!#rvD!#Gw$!#GB,!#G-$!#FHzIqQIrQIsQItQIuQIvQIwQIxQIyQIzQ!#Ca$!#CT$I}QI~QJ0QJ1QJ2QJ3QJ4QJ5QJ6QJ7Q!#@E$!#@3$J:QJ;QJ<QJ=QJ>QJ?QJ@QJAQJBQJCQ!#<|$!#<j$JFQJGQJHQJIQJJQJKQJLQJMQJNQJOQ!#:;$!#9vu!#rvPJS!#rvaJ!#hR$!#rv9Fp+06`!#9i~!#9i~!#9i~!#9i~!#9i]JQJU!x?,!#rv~!#rv~!#rv~!#rvG6QHa!#rv3jp!$hy8QB!&v2%67!#rv%OQB9O2SJVQ1}p!-;{$!#rvO!'Po%JW!#?,$p!-dB%!#rv1!+|j0!#Gi&X!#rvADgO2SJ!,@W,Fl!#Wf'!#qj/!st$Z!#rv8^O!#X$-J[!#n73J\!#n75J[O2SJ]!#3o/ASJ^!#rv/!%_5$J_!#rv2^!#ZY,!#qs/!tv$`!#rv5`!#ow5Ja!#rv;`!tG%b!tm3c!#rvP!&\P'Jd!#D3&!s>'!#oe$@Y!u11e!#rn/!%_5$Jf!#rn2g!uu/t!uu3g!#rn5i!uu7!%e5&:s!u[1iQ9R!$fj'J!$o#'_!%`&/!y44k!#rT+!&^,'Jl!um'j!u-,!$hC4!&@'+!sy1mQ9Z!#r3'Jn!#RR+=j!#RR+E6O2Q=k!#RR-oQ9`!#rN'Jp!$h80!%@P%E:!#RR1qQ9f!#rN'Jr!#RR/G!5v:%G=!#RR1sQ9l!#rS'Jt!#s'/!#qz&Ju!#R]/vQ9p!sB,w!#s-8!#Z:+!'br%JyQJx!sk,z!#k+%!sE+{eSJ|QJ{!#s-+!#[T+}!#s-2!t+$!#Yo&EGO2QBz!v^/~!#s-+!tW+K!#]b0E!'XI%E!'XI1K1!#Yo'!#rJ+K!#]b0@v!vl%@v!vl1K!-I&+!#rH+K!-I&5!#qs'!vw/K!-I&+!#r;+K!-I&5!#r=+K7!s8,!sn,8!#s-/!sS,9eSK:QK9!#ae+!#\H'K!%L]35!w%0VO2QC;!w%-K!%LN,!#\R'K!%LN0EYO2SK>!w+$Y!w+2?!#ah+!#\b'K@!w+0G!#ZF%G!#ZF1K!%L?,!#\h'K!-HF568!w+7!%LN,!#]6'K!-HF56!&AU'KE!s8,!sn,F!#s-/!sS,GeSKHQKG!#i1%!#rJ%KI!#i1/<!#i1+EeO2QCK!vz/J!#i1%!#rO%KKQ:MQCP!sE'L!#hq%!#r7%KM!#hq/E!$s[%E!$s[1K!-7S&!#r:%K!-7S,;E!vA0!-7I&!#r5%K!-7I,;Ip+06@!sR,R!#rd+!-9@%KSeSKTQKS!$gO0!$Wo%;!,,X$O2SKU!#s#8!#^V'KV!sY%KV!yS&SKW!#r|8!%]U&SK!'^\%K!'^\&SKY!#r|;!-7_'K!$Um$SK[!sd&!&o+&SK\!#s#4!#rD%12;SK]!#s#2!-a@96IO1O2SK^!wU,_!#s#g!#rD%!t[$`!#s#2T!#s#9!+37$K!&Yg+Kb!#s#4!#r;%!t$$c!#s#+InO!#s#9!&|X0KdO2SKe!t1,f!#s#~!#rC%Kg!|t0g!#s#,qO2QCo!|t/h!|t&!#rH%Ki!#s#0!'x6%Cr!#Eo/SKj!}4&!#rH%Kk!}40F!$0\%F!$0\1Kl!}4&!#rU%Km!|b,I{!}40n!}4&!#rS%Ko!sP-|p+06k!sR,!&Z&&!#rl%K!&Z&,!'|r%K!&Z&0!#r9'K!&Z&3!$}U/D2O2QD0!vN/!&Yd,!#rC'K!&Yd0D!$jr%D3!#8=1v!#8=+!#=m'Kw!#8=/F!,5o%F!,5o1Kx!#8=+!#=c+!&r5,J!&mt/Kz!#8-'!#rI+K!&Yo,J!/{F%7!$}1-K|!#s#+!#=P+}!#8^-!#rg+K~Q!#s#-!#<O'L0!#s#2!$0;/DBO2QD!#vr-L1!#s#+!#<y'L2!vq1!&,o%DC!vq1L3!#s#+!#<o'L!&r30F!9&$%FT!vq1L5!#s#+!#<l'L!#?P,JD!vq/L7!#s#+!#<_'L8!sU-!/YF%7!$/o-L9!#s#+!#<W'L:Q!#s#-!#;|'L;!vq&!#rG&L<!#s#,T!#s#,WO2QD!+2h-L=Q9`!#rJ'L>!#s#0Y!v\&Y!#GS0L?Q9f!#rJ'L@!#GS/F!%sW%F!%sW1LAQ9l!#rW'LB!#Fx+JP!vN0CQ9p!#rW'LD!sN-RQJQ!sN,EQ5bQ!#r\&L!%d\'!#s#&!#:t'LG!sI&HQ!$fw~!$fwT9O2O3SLI!$fw\9O2SLJ!w%'!#`<-Gp+06iO!#s#~!#s#~!#s#~!#s#~!#s#dA!xD&K!#s#~!#s#~!#s#~!#s#bJWQ!#^S=JYQJZQJ\QJ^QJ_QJ`QJaQJc!#s#GJdQJeQJfQJgQJhQJiQJjQJkQJlQJmQJnQJoQJpQJqQJrQJsQJtQJvQJwQJzQ!#Th$J}QJ~QK0QK1QK2QK3QK4QK5QK6QK8Q!#Q1$K;QK<QK=QK?QK@QKAQKBQKCQKDQKFQ!#MO$KIQKJQKKQKLQKMQKNQKOQKPQKQQKRQ!#Jy'!#J^$!#J1$!#I\$!#H|,!#Hh$!#H3>!#s#D!#Gw$!#GB,!#G-$!#FHzKgQKhQKiQKjQKkQKlQKmQKnQKoQKpQ!#Ca$!#CT$KsQKtQKuQKvQKwQKxQKyQKzQK{QK|Q!#@E$!#@3$L0QL1QL2QL3QL4QL5QL6QL7QL8QL9Q!#<|$!#<j$L<QL=QL>QL?QL@QLAQLBQLCQLDQLEQ!#:;$!#9vu!#s#PLI!%\zaLJ!%\z>Gp+06a!#9i~!#9i~!#9i~!#9i~!#9i]JQLK!%\z~!%\z~!%\z~!%\zK!#rH&JV!%\z2!#rJ'!&TW<8!#s#%PQB;O2SLL!96-$5Q!#s#Q!+Cx%LM!#?,$p!/YS%!#s#1X!#T6/!#Gi&N!#s#AFlO2SLO!#n?+Hf!#Wf'!#qs/!st$P!#s#8_O!#X$-LQ!#nH3L!'O=6LQ!t}0!sN$S!#r|/!%[Q$LT!#r|2_!#ZV,!#qy/!ts$U!#r|5a!#p,5LV!#r|;!2Yv%!tj1W!#ryP!&Q6'L!'PK'!s>'!$fq/!&Qz2LY!#s%/!%[?$LZ!#s%2h!uz-:r!sj3[!#s%5j!uz7!#w`0!-}W+!uk']Q9R!$eE'L^!sN&Bc!#s1-E6!tM3_!#s1+!'4K'L`!u}'j!u6,!#s14!&8?+!sy1aQ9Z!#rQ'Lb!#R\+E9!#R\+G9O2QE!%>B-LcQ9`!#rT'Ld!#R\/G!/4v%G=!#R\1eQ9f!#rT'Lf!#R\/I!'I-%I!'I-1LgQ9l!#rV'Lh!#s1/!#q}&Li!#Rg/jQ9p!sB,k!#s17!#pt+Ll!sO&mQLl!sk,n!#k/%!sE+oeSLpQLo!#s1+!#[^'Lq!#Yy16!'3o/GIO2QEJ!v^/r!#Yy'!tW-sQ8jQ@w!sJ't!#rq+!#[c'Lu!#Ya/IB!vT&B!vT2v!#rq+!#\/'Lw!#rq5!#\5+x!vb0y!#rt+!sI,z!#rt5!#\0+{!s8,!sn,|!#rt/!sS,}eSL~QL}!#aZ+!#\='M0!#aZ26!vl0VO2QEY!vl-M1!#aZ+!#\G'M!#]g0G!#Z1%G!#rq1M!'Pt,!#\T'M!#]g0IP!w+&P!w+1M5!#aZ+!#\Z'M6!#rq5!#\`'M!$YL/M8!#rt+!sI,9!#rt5!'4C'M:!s8,!sn,;!#rt/!sS,<eSM=QM<!#h~%!#r8%M>!#h~/=!#h~+GdO2QCO!vz/?!#h~%!#rU%M@Q:MQE!$rB&MA!#hf%!#r=%MB!#hf/;F!vX%;F!vX2C!#hf%!#rJ%MD!$fd2!#r4%M!#s%/MF!#hs%!sD'!'PS,;Mp+06A!sR,H!#s%+!/+W%MIeSMJQMI!&RC5!/+F%M!$iD%M!$iD&SML!#s68!#^e'M!#si%M!%LZ&SMN!#s68!%[%'M!'Pu%MO!sY+P!#s6;!/&v'M!#`A%M!,sm%MR!#6^%SMS!#s64!#rS%12;SMT!#s62I!#s69!/TP/SMU!#s3gK!&QA+MV!#s32U!#s39V!tX1W!#s04!#rD%!s}$X!#s0+KdO!#s09!'p:/!t'/Y!#s&~!#rF%MZ!}&0h!}&,F9O2QCr!}&/[!}&&!#rK%M\!%[I0!$0Y%F!/fK0SM]!}B&!#rK%M^!}B0H!/g@%H8!}B2_!}B&!#rX%M`!|c,K!&Q{/Ma!}5&!#rV%Mb!sP-rp+06!#<-+Mc!~#&!#ro%M!/0R%p+06!+p2%M!/0M'!|_$!#r<'Mf!#8N2!$|O/FFO2QD!$jS-Mg!#8N+!#rF'Mh!#8N/F!/cL%FG!#8N1i!#8N+!#=f'Mj!#8N/H!&hi%H!&hi1Mk!#8N'!#rS+Ml!#7e+K}!v]0m!#s&+!#=g'Mn!sU-!1,J%7!$|--Mo!#s&+!#=a'Mp!#8l-!#rj+MqQ!#s&-!#<]'Mr!#s&2!$07/FSO2QDC!vq/s!#s&+!#=/+t!vq1T!vq&T!vq2u!#s&+!#<}+v!vq1!#<A%H!#<A2w!#s&+!#<}+x!vB,L:!vq0!#@5+!#rL+M!#@5,L!$Db%7!$/k-M{!#s&+!#<e+|Q!#s&-!#<2+}!vq&!#rJ&M~!#s&,X!#GL+F`O2QD!#?~-N0Q9`!#rM'N1!%Z{0!%pl%Fb!#GL0N2Q9f!#rM'N3!#GL/H!3G^%H]!vU1N4Q9l!#rZ'N!&tE,L!%bU/N6Q9p!#rZ'N7!sN-HQLG!sN,8Q5bQ!#r_&N!/1@27!#:h'N!$=e$SN;Q!#s&~!#s&T;O2O3SN<!#s&\;O2SN=!w%'!#`?-Hp+06jO!#s&~!#s&~!#s&~!#s&~!#s&dB!xD&>!#s&~!#s&~!#s&~!#s&bLMQ!#^V=LOQLPQLRQLSQLTQLUQLVQLW!#s&GLXQLYQLZQL[QL\QL]QL^QL_QL`QLaQLbQLcQLdQLeQLfQLgQLhQLjQLkQLnQ!#Ta$LqQLrQLsQLtQLuQLvQLwQLyQLzQL|Q!#Q?$M0QM1QM2QM3QM4QM5QM6QM8QM9QM;Q!#M]$M>QM?QM@QMAQMBQMCQMDQMFQMGQMHQ!#Jz'!#JR$!#I}$!#IP$!#Hp,!#H\$!#H&>!#s&D!#Gn$!#G<,!#G$$!#FHzMZQM[QM\QM]QM^QM_QM`QMaQMbQMcQ!#Ca$!#CT$MfQMgQMhQMiQMjQMkQMlQMmQMnQMoQ!#@E$!#@3$MrQMsQMtQMuQMvQMwQMxQMyQMzQM{Q!#<|$!#<j$M~QN0QN1QN2QN3QN4QN5QN6QN7QN8Q!#:;$!#9vu!#s&PN<!#s&aN=!#s&>Hp+06b!#9i~!#9i~!#9i~!#9i~!#9i]JQN>!&P~~!&P~~!&P~~!&P~Q8QLL!#s&2!#rM'!#s&3!0QC4!46k%1g02RHSN?!#t%%!#_'%!-s7%Q1[f0!<NY&!s]$!152$7!}]$<p!1m_$1!sv&p+01mO6Q!ss+!$Bx%!/},%Q1[!sR,!s{0!17D$7!0Fz5!47G%1!sz,!$ia&R!to5!sX$T!to3H!'Kj%S!/,;$2!to/!1?l%!ud,!sR,!s{0!ul&g02SKp!%IM'o!tV+!&+N$!4rT%!,[+$!#tM'N@O2O2SNA!ui0TO1QN@O3SNB!so4!sl+O2f1QN@!#waM!,:O%NC!#Cd$!s9$!#wa4[!#Xm/!#LH&D!#waALQO2SNE!#rw,!#w6&`!ug1F!#\V9!&RB$!sN,G!tR5H!#x?8b!s_1I!#s^3NJ!#vZ5NIO2SNK!#9+/ASNL!#xB/a!sy%M!#xB2b!#_e8!$jH$!u,3N!#xQ5d!#uU5NO!#xQ;!&TX$NP!t|3Q!#xTP!$i`'NR!#IW&!s>'!&VE7!$i`9NS!#xc/!/v,$NT!#xc2kO!#d\75l!vC7U!#xr5m!vC7!#{n7!sU'O2SNW!vC3XQ9R!#vs'NY!s`&E9!#y+-J!&X52NZ!#y++!%GN'N[!vU'j!uW,8pQEA!sb1\Q9Z!#v{'N!-Y_,Jx!#XG+LiO2QJ!&<3-N^Q9`!#w$'N_!#XG/L!&FT%Lm!#XG1`Q9f!#vm'Na!,8];!#^z'N!-YI%Nc!#Xd$Nc!#Xd1dQ9lQ!sL+e!#y2/!su+!#_;'N!-YF$!#X~/gQ9pQ!s?&SNh!#yA8!#_e'N!//T$QN!&@Y+Nj!#qQ%!sB&SNkeSNlQNk!#`5'!tP-m!#y>2!%H:/LxO2QK!'2Z-Nn!#y>+!tT,o!#`5/L!/gm%L{!#`50Np!#yV+!#a_'Nq!#`5/!#ny'!#a:'N!%Oq%N!%Oq1Ns!#yh+!sS,t!#yh5!#aI&!w-0u!#ye+!#ai'Nv!#ye5!%^C+!s5'!sk,w!#yb/!#au'NxeSNyQNx!#h:+!#ab'Nz!#h:29!w8/M7O2QK!&RR-N{!#h:+!#ar'N!0<60M!#kg%M!'6l1N}!#h:+!#b>'N~!w84!sG$!++c'O!&D`%O0!w81O1!#yt+!sS,2!#yt5<!w86O3!#yq+!+,#'O!$rS,C!2cJ%6=!w%-O5!#y_/!++s'O6eSO7QO6!#o[%!#w}%O!,Sd0@!#o[+MEO2Q;!'6f-O!,SP&!#x&%O:Q:MQKU!sE';!#oC%!#wr%O<!#oC/M!&V3%M!&V31O=!#oC%!#x-%O>!#y$,T!v/0?!#oC%!/}?%O!,SH,;Up+06D!sR,A!#yR+!,|~%OBeSOCQOB!#yR5!'OL$SOD!y,%O!sY%O2SOE!#yR/;!/&p%;W!yN&SOF!#y@8!#xb'O!#o=%O!#o=&SOH!#y@;!/?k'O!+48$SO!$yD%OJ!#71%SOK!+J+@L!#;9'12;SOL!#yO2L!#;q86MO1O2SOM!w_,N!+J%sX!tj1O!#ya2X!#@z86!+h>$O!-%6+OQ!+J%C!'i{0OR!tG/S!#z'+OR!#DS96!&s&0OTO2SO!%y]'SOV!#z1~!#x7%OW!}T0!,jZ,KqO2QI|!}T/X!}T&!#xI%OY!#z1/K!$n5%K!$n51OZ!}l&!#xT%O[!}l1!9N<%Me!}l2\!}l&!#xx%O]!$+M2!,j+4O^!}v&!,j+%O_!sZ,!}=%!,j+'6!,j++O`!sw&!,j%%Oa!sV+7!,iq%O!,Sk'op!#x7-Oc!#911!'I-0K}O2QJ9!vb/d!#91'!#xN+Oe!#91/K~!vg&~!#910Of!#91'!#xT+Og!#91/Mq!vl&q!vl2h!#zE+!#>c'Oi!#8w4!#x~'!vv0j!#zT+!#>e'Ok!$3j4!#xv'!s5,!sk,!&Yp+!#yE+Om!se0!#>6'OnQ!#zc-!#=^'Oo!#zc28!w7/L:O2QJ!#=B-Op!#zc+!#>0'Oq!#AT0!,ek%L!%wy1O!+fd+!#xr+O!+fd0M!/H:%M!/H:1Ot!#zc+!#=~'Ou!#AB4!+C`'!w70v!#zr+!#=n+w!#AB4!+CO'!s5,!sk,x!t3,!#=u+y!se0!#=T+z!w7&!#y7&O{!#I`,Q!#I`,FO2QJR!w%/|Q9`!#yG'O}!#I`0!0%U$QLH!#I`0O~Q9f!#yT'P0!#I`/N!&pi%N!&pi1P1Q9lQ!#yf&P2!#IC77!0;C'P3!#IC3P4Q9pQ!s?&SP5!#IC77!%&='P6!sh%P6!sh,7Q5bQ!s?&SP8!sb3!#=,'P!#Nc%P!/k?~!/k?2!#ht?!+3P+=O3SP;Q!-D:/P<Q<MO7SP=!#ij'!-\SY<Hg02TfSP>Q!#|~-!#;1+P?O3SP@!tH+A!syAP@!-]N/!,<HRyQ<Qf!tE$B!zV,5_f!t`0CO2SPDQ20QPC!-M78!-ig'1p+07L!-`m%SPE!s8,p+02DO!,<D%!s+$!#kg~!#kg~!#kg~!#kg~!#kgM!xx,!x/%!,{N1P!#`j%PF!sE,O!,L/~!,L/~!,L/~!,L/>O2!-K^INCQ!#el=NEQNHQNJQNLQNMQNNQNOQ!#afINRQNSQNTQNUQNVQNXQNYQNZQN[QN\QN]QN^QN_QN`QNaQNdQNeQNgQNhQNjQ!#ZB$NmQNnQNoQNpQNqQNsQNtQNuQNvQNwQ!#VT$NzQN{QN|QN}QN~QO1QO2QO3QO4QO5Q!#Ru$O8QO9QO:QO;QO<QO=QO>QO?QO@QOAQ!#PG'!#Ow$!#O\$!#O/$!#NO,!#N+$!#MO`!#M+$!#LO,!#Kt$!#K6zOWQOXQOYQOZQO[QO\QO]QO^QO_QO`Q!#H;$!#H-$OcQOdQOeQOfQOgQOhQOiQOjQOkQOlQ!#DY$!#DG$OoQOpQOqQOrQOsQOtQOuQOvQOwQOxQ!#@r$!#@`$O{QO|QO}QO~QP0QP1QP2QP4QP5QP7Q!#=U$!#=8B!s%%Q11!s%4VQ8Tg02UISPGg02V5SPH!s?$ZO2SPIg02V^SPJg02WJSPK!t;$IQ!sJ&^O2SPLO3g02X3SPMO2O2!#>H&O3SPN!#>M'!-m+-!s+5!-dd$6O2SPOf6!-^f,PP!s5/!s20!-me0!sz5!sD&f6Q?0O4SPQf3!sp0!sL3!s63!tb%5O2SPRO4O4SPSO4O4!+ME_!-tm%!-nI'NO1SPT!/%-+PU!#@G+!$>MC!#B5m!#B#$!-gY'SPV!-b0:8O6SPW!0-a-!tTm!/?o%!v<%9O2SP!-ab'PY!t_;9O6SPZO7SP[!tbw<G!tb,3:!wp-\!t_;:O6SP]O7SP^!t_C!yBMB!tH-!$1GI!,|%1!-lN'!#FQ$?9Q!#FA$`O3O3SPa!$1c'!s$,!#ExD!-lM&!s+$Ci3G4__x5!s4$Gi3H4__x6!s4$H!#FN$i3I4__p!-tI$Ii3J4__p3!s4$J!#4T>20Q1zf3O2SPbQ>{!#A0%<P!s9%cf8O!1_W&2Bf8O2SPdf:O2SPe!#A[&|!s=%ff<O2SPg!sx&7O2SPhQ1Rf6Q1Jf6!#~['f7!$Xr0!#Gr,!s+A!-t^7!s+$G!s+$H!#HV$!s2$I!s+$J!0OA,7L!02W%SPiQ!/-c&!#Hw$2O2SPjQPE!s;-!sZ,!#Ri$JO1p+07K!#IW,!#W;$!s?%!8=,$Cp!8'J%!2@S$Sp+06mO?!xI$!$6Q~!$6Q~!$6Q~!$6Q~!$6QVop!&LJ&J!s3/!zw$PFO2SPkO2SPl!$IS~!$IS~!$IS~!$ISb!#IZ~!#IZ~!#IZ~!#IZ~!#IZ~!#IZ~!#IZ~!#IZ8!#;r&!#_l1!/#N,!$I4EPaQ8`O3SPmQ<HQ?;!#>R%!#>FF!tN'!,iW$!/2B'QPCO2O2SPn!#fa$?A!#sg%!#;l%!/'-&!#:J0O!$IW~!$IW~!$IW~!$IW~!$IW^Pl!#l+%!#:,4!#\d/SPo!#:1~!#:1~!#:1~!#:1~!#:1~!#:1~!#:1~!#:1~!#:1~!#:1~!#:1x!#\e?!#\n/QPGQPK!$QV$X_SPp!s1%Y!#\S$L!#iF'q!#\f&tO2SPrO3!s\+YiSPs!s1%ZR!sI$lO2SPtQPLO3SPu!sO%Q!t$$Q!sn,[O2SPvO3QPIO3SPwO3O3!t[+!sK'uO2SPx!s:1aO2SPy!s4'\O2SPz!sc%J!sO1YQ!;AK$SP{Q!#^|+!s/%y!t^4`O2SP|!>4q&Q!#_7$!#_9-!#_6O7O2SP}f9!#^5,!s2:SP~f2!#^|79!sx08O2SQ0!s`0Q!sq%!sL%?!sB22O4!#`+A9QPRO4f3!tE@9O2SQ3!t%14!t%$9!s^:!t,-OO4SQ5O4!#`KF!s=9g02[;SQ6!#ZbU`g02[_SQ7Q8!$d='6SQ8!#ZaKQ7!#Bz%!/Oz2!-#7$eO1SQ!/Jy$3!s@&Q!vL$:!$[P$!$eU$!#\uA!#bT}!#b#<;O6SQ;!#b#D!v?A!/R~'AQ!2:Z%2!vQ$!/L''!u,Z!#bM;<O6SQ<!t#]!#am;=O6SQ=!v-bQ:Q!z%/SQ>!xjD!#b+I!%#E$!#a]7!#acX!#a[$!#aS$i3K4__x7!s4$Ki3L4__x8!s4$Li3M4__x9!s4$M!#a}$!#au$!#amD!s%+9yg02\FSQ!>KL&Q@!$/Z$f!$68+!#3l$Af4!$26,QB!#a_%5O2SQC!s3&2O2SQD!#bc+4O2f<O2!sx&;f!6N~%!#bl$;O2SQE!>CV$!#bi&!s:$F!>%z$!sZ$!%1D$SQG!t0&:O2SQH!#}t%1Jf9!#bw+:!#bwY!#c1Y3K!s+$L!s+$M!#cC7PiQPjQPEfD!$hB-7!$G&$!#c3?fC!#c5;fI!#c743g!#c</5@!#cA$!#Mq$!%,W~!%,W~!%,W~!%,W~!%,WX!#bu~!#bu~!#bu~!#bu?O:!-E2'6;QNA!,<F'\cSQ!9&'&NB!$rb4MQ1CQ8eQ1Cg02]gSQJ!$s8%U!-EL$QO2g02^DSQKp!-G&&PO2QQKg02_aSQL!sd+a0SQMQ!sg/Q1z!se$aNSQNQQJ!%h?%!s@'O1!sD%lSQO!sl%!sJ2!#4p&g02cHSQP!s?&g02d`SQQ!s5&n010!s#$2000!$[=$!s@$!s>1!uC&!u6&!sZ3C!-Mt-6<!ve$p+06:p+069p+068p+067p+063p!-Aj%61p!-D=&op!-Fa&mp!-M5/jp+05ip!-Nq&Y!-Mt%!-Jj+VO!sv$=!-Mt,6@p+06?p!-KN'f!wQ$!-KK,!-Mb6\!-Mb469O!-Mb,!u9-6p+065p+06!7bC+5UO2SQRp!-N-'!s@,RO2SQ!4>}+!vf'!-NK$p!-Q#4[p!-M^&!v6K!-R%2OOp!%Y8$hp!&M6$j!vC%!-Mh,i3N1dpB013Ng02f8!x&&!w}<!uj$!w}Z!tm$!3+v%!-Oi,!2yv$6!3+v-!w}$6>p!-PM'!{?,!{}%V!|f%R!|R$p!xE'Q!s5$Q!|\'Q!|W/V!|=&Q!|R/V!|R-Q!|M5!+0_/Q!|H%VO1Q!|C%V!|C<V!|C5R!s@%Q!|C3p!-Rq0!zQ,p!|P45!3/<56!3/</!zU4p!|w&5bp!z$?\p!-T`/!z$Vp!{V'T!#5O1p+05P!#4<,!$|p$U!#?d&!$~N$!+TA$!$}Z,U!6qa,!#4s0O3!-W-,6p!2e_%52f3p+!4o\$5Ef4p+05Df7!$}uM!/8h%Q!21+%!s9$!$}u4\!$\Y/!#F6&U!$}uANFO2SQV!$x1+N!29U+!$|3/!st$W!$}?8c!u|/SQX!$x'3QY!$x'5QX!$Jy1ASQZ!$}</!-Hc$Q[!$}<2!-Hc-!$|&/!ts$\!$},5!-HT6Q]!$},;!5;D%!tj1^!#dC/!#dg:!$}&'!%sY'Q!1-`%!s>,!$}&7!%sY9Q`!$}&/!7dx$Qa!$}&2l!v1/W!sj3b!$|s5n!v17c!sO&=m!ur1dQ9R!%sq'Q!/jJ%QG<!$|Y-L!+Zn2Qf!$|Y+!&Q$'Qg!v+'j!u-,8pQGD!sb1hQ9Z!${y'Qi!$Yw+Ll!$Yw+5b!${g&O2QLm!#No-jQ9`!$|+'Qk!$Z#/N!'Od%N!0VX1QlQ9f!${g'Qm!$|a2!${?&Qn!$Z2$Qn!$Z20QoQ9l!sL,p!$Z2/!${S&!$Yx,QqQ9p!${P'Qr!sV,@yQ@!&jF+Qs!$sm%!/NY&Qt!${t+!$cI'Qu!${t2!&Q//!$yg'!$c<&O2QL{!vQ/v!$|'+!$c`'Qw!$aU/N!$iO%Nr!zj0SQx!$|'+!$cW'Qy!$|'8!$c`'Q!+S`%Q!+S`1Q{!$|'+!sS,|!$|'5!'Zb6Q}!$|'+!$d['Q~!$|'5!&g@+!s5'!sk+R0!$|'/!$d]'R!%e8,!$d6'R2!${|2:!w@3!s<,!w@%M!%~=-R3!$|3+!$dO'R4!w@0O!'ML%O!'ML1R5!$|3+!$dM'R6!$|38!$d%'R!69e%R7!w@1R8!$|3+!sS,9!$|35=!w@6R:!$|3+!$d|'R;!sd,E!40%%6>!w1/!-HP0!,F+'R!-HI&!${H%R!%ve0AQ!$qV'!$nq$!${P$O2Q;!'MU-R!%vo&!${o%R@Q:MQML!sE'!%vo&!${W%R!%vo1!22n%;R!vF2!%vo&!${d%R!%vo3D!$qH3RE!$qH%!${i%RF!sZ,ODp+06E!sR,G!$|@+!${u%RHf4Q:]O1SRI!y,,!$r%$!+S=$SR!$z^%R!0t<&SRKf;Q:bO1SRLQ;[fB!s3&!-?I/!{J&!1xq'R!26R%RN!z%&SROfIQ:kO1SRP!s`1!$|:&!1wk'R!$ir%R!$x9%R!%vT'R!%vT5!${H%12;SRTfQ!tl&U!#:y-6!1<l96!/x1/SRV!#ww';0fW!sp&WQ9;!%U^,f\!s>&X!%Ue-:|fa!s>&YQ9A!$|D4!${R%!tt$Zff!sR&!%8B&!uw%YO!$|<8Z!tt1\!$|94!${-%!t+$]fk!t+&!&43&OT!s}3!${y&!'z#/!t2/_!#y|,fp!sv&`!#z'0fu!s>&a!#z20f{!s>&b!#z90!0{d%!sA$c!#zC0!/[X%!sA$d!$|D+!${`%Re!}l0l!}l,MdO2QK!%wO-Rf!}b&!${e%Rg!$|D/M!'eP%Me!#Fi/SR!/gW%!${e&R!/gW5!${M&R!/gW%R!/gW1R!/gW%!sN+!/gW,Oa!}}0!-Fq&!${i%R!-Fq,Obp+070!sR,o!~l%!$|&&R!%sn%p+07!0jS%R!%si'op!${O-Rr!$|=22!#9J-MpO2QK!1#E-Rs!$|=+!${Y'R!%si0M!,TA%M!-_j1Ru!$|=+!#?6'Rv!#9;7!${<+Rw!vj&w!vj2!&kr+!sS-!&kr,Om!vo0!&kr,!#>z'R!&kr,O!5qX%!+P$/R!&kr,!#>b'R!&kr0!#><'R~Q!$|1-!#=d'S!&kr3!%:M0|O2QL!'%#-S!&kr,!#>='S!&510M!2OK%M!2OK1S!&kr,!#=|'S4!#AZ7!${0+S!&<w%S!&<w1S6!$|C+!sS,!-_#,Oy!w'/S8!$|4+!#=o'S!#=o,O!#H`%7!%:>-S:!${}+!#=g'S;Q!${}-!#=F'S<!w'&!${E&S=!#I+,G!#I++N9O2QLH!vu/>Q9`!${H'S?!#H|0!%#y%N;!#H|0S@Q9f!${H'SA!#H|2!$zx&S!&='%S!&='1SCQ9l!sL,!&kg,P!&sR/SEQ9p!${+'SF!sN-:QP!,m&+SGQ5bQ!${1&SHQ!${T1!#<N'S!%8}%SJ!2&P%kO1SSKQ!2&>$bO1SSLQ!2%}$!s3$MQ!2%d$]O1SSN!%eW[!#z$:<!$[EF!-0`-18!#h&&aO7O7SS!0H[+!$ajW?!$|k0SP!t_D8_!t_0!7WC$O!${Y1cf0f2Q8gQ8hO4SS!#qt$!%g]9<R!z-'!#<?$f1O2SSRQ20f!:z?&!xT%pB!%gk$!#tY%M!$X^$EO!$E?~!$E?~!$E?~!$E?~!$E?W!s+$!#sv~!#sv~!#sv~!#sv5f6fKp+03I!#c/GQTQ!#bI=QVQQWQQYQQZQQ[QQ\QQ]QQ^!%zKGQ_QQ`QQaQQbQQcQQdQQeQQfQQgQQhQQiQQjQQkQQlQQmQQoQQpQQqQQrQ!#Y'$QtQQuQQvQQwQQxQQyQQ{QQ|QQ}QQ~Q!#U<$R1QR2QR3QR4QR5QR6QR8QR9QR:QR;Q!#QU$R=QR>QR?QR@QRAQRBQRCQRDQREQRFQ!#Nm$RHQRIQRKQRLQ;[QRMQROQRPQ!#Lg,RTQRUQ!#Kr,:|QRW!%zK1!#Kd0;0QRY!%zK-RZQR[Q!#Jh,R]QR^Q!#Im/Q!#If2Q!#I_2Q!#IX2Q!#IN2Q!#ID$ReQRfQRgQRhQRiQRkQRlQRmQRnQRoQ!#FP$!#FC$RrQRsQRtQRuQRvQRxQRyQRzQR{QR|Q!#Bz$!#Bh$S0QS1QS2QS3QS4QS6QS7QS8QS9QS:Q!#?G$!#?5$S=QS>QS?QS@QSAQSCQSDQSEQSFQSGQ!#<S$SJ!s+$KQ<<QSLQ<>QSMQ<@Q!#;r+!$Wv?!$5vV!0VL$!#9z/BO1O3SS!'u=&SST!$5gH!sq&!%{'0!#:L<p!$Xt1?!9c%$SSU!s4$D!%{73p!$Xn0MO!#Jn&K!#:Z$OO!%6c~!%6c~!%6c~!%6c~!%6cW!s+$!$X>~!$X>~!$X>~!$X>6!#Hm$!$,|/!6{z&!#|+,lO3f2!#of'000!s^3p+05QO3SSVQ1<Q8MQ8eQ8fQ8e!$+z/>p+06=p!$,+9!#{30!$$,P!7&@%!/Pp,!7&@$6!7&@-6Bp+06!%wH$p+05Z!#~h$f1!$#d%Yp!+XQ$SSW!$#g;YO!$#g5!s;'O1SSXO2SSY!$#m5!/F/0SZ!$#p%Y!$#p'Y!$#p;Y!$#T5!s@%T!$#p6!/Sr,!$/C6!7+O56!7+O/!$+a8!$-q+WO2SS!v`$ef!3dN+!vX%!7;`+5SO2SS!#y|$p!$$K9!$$F'!$,^Z!7+_$6!8&|'!=X%7!?Eo-e!/Mt%S^!/O3&!s$+2SS_p!$0$$j!yQ%!40w-B012:g02gJSS`!{9,!{4<!vX$!{4Z!u[$ZQ1Vg02h!2/V$!tm$ag02hoSSb!#:s&Jp+05V!um0PT!/Q\'ScO2!sJ6A!sJ0d!3nS$cQSaO1SS!3k^$6!9H@-!|@$6@p!$,4'!|=&!y}$S!zF%!/Zx,!z1'SSfOF!vD~!vD'!~W%!$7w+W!u8'!tN%!{\'!9If56!9If/!$5:7!61a+5VO2SS!z3$df0QS]QQSp!$0b>!/a`'!{=Wp+05!9IY$6=Q!zU%!9IY%6!9IY,g02i!sJ$!$;''!#6aA!$:T7p!$<va!u$-!v7$p!$3pCdp!/dxR!/aW+Cp!3s0-!/bh-Ofg02jdSSh!#9e~!#9e%1VQSaQ!}@2WQ!}%-WQ!|j&!|b'!#:%@S!um$!#7a5f0OGg02kkSSip!xUD!xF_\!uL9X!uL/X!uL/SS!<1[%!u--YO3SSkp!%vs$!uf,Cp!uk&!xf&!#3J%!xi$UO2SS!tU$!xs-!#3M+mQSmf1f0!$h:$m?SS!;s0%!sU-ZO3SSo!/m:$yQ8C!#]:&!ub$Y!#]<$!#]9$!$v2&!#<~$!&7v,!46+&2!$IO$!sl/j!sl8j!sl27!slB!v^$Z!'H{$Sp!sr/!s?%!#7H-!/bJ,Sq!su@!s\+3B!sW'rO2SSs!t/A14!=lF$St!t7,uO2SSv!t:>?c!1[f%!s}<!0xt,Sw!u-+8!u9'2!s}6[!yu$f2!s}%2!s<,d!sf0f0!xE3[O1f!'^>$f3!xE,[!xE2]!xEB\O1f4!sl%4!xE,\!xE2!43i%SSx!v=<]!xH&y!su/!s?%SqO2SSz!sa>!wz%{!sa6!w[$|!sa>?cO2SS}!sa6wO2SS~!wJBj!vC&f!-SS$f5!u{,]!u{2_!{BB^!ux%T0!sr/!s?%!{'@^!uu%T1!s^6uO2ST!sa?!zR$!s^5!z;5!sd6_!z9%6!sd%6!s<,!z9>j!v$&f!/:|$f7!vN,_!vN2!'8D%ST3!u6<a!vQ&4!2r;,!s?&!yK$T5!sa>!vT%6!sa6!vT$7!sa>!yK$T8!sa6wO2ST9!vZEb!u0$f9!sg%9!s<+!xX@b!u&&:!s^6!u&$;!sa>!xX$!s^5!xX3!sb6c!xV%!&53$f:!s<,!xV>!sI$d!we&<f!#vX$f;!s?+!we%=!t~<e!ua&>!$hv$0f<!s?,!ua$?!sa>!we%@!sa6!we$A!ugCf!tK&Bf!':0$f=!s?,!tK$C!tK<f!tK&D!sa6!tK$E!tK-!sf6g!w2%>!sc%>!s<,!w2Ch!u&&Ff?!sb%?!s?,!u&$G!u&<i!u&&H!2{C,!s?&!u&%I!u&/8R!sf3j!u&%A!sc%A!s<,!u&/!$PUL!0n9%!t-$z!s6$!$PR362!$0g/!s+%!$POA!$4='6O!$4=/!&OW4!$Bk$!sH-!$5+$!3=6%!t>,!$Kq-;!3aw3!$Nr/!3=#+!$Ko$!$PL-!0ml$!$PI169!$7M,!25N%!tH9!sU%;!$M;4!tO0=r!tO2!&N5N!$@y'!ss&!s;+!$M$$Ia!tk1!$Ol+6A!uQ2!s;$BO!$;n8!0oc+!u`:!sL$D!u`<C!2[E/Q9RQ!,j1%!tL&Go!/sy1K!,Xn0!tA'!,t{&B!ul2j!u3,!'GO3!3<l+TJ!sv29Z!t7'!$,|+M!&&{,5bQ!'7H%O2QM!&'',Q9`!s@'!/K;:!$AB+TK!$'r$TL!vz%TL!uR0Q9fQ!sI&!&Mv;!3;C'T!-R4$ST!3yK%TN!$-O/Q9lQ!sI&!$PG/!&?D%!$-Q,Q9p!s<+!sP+RRQR!'s\'!$Gx%!$Bk&TOeQTO!$PB+!3<`'!$P?1JO!$P?6!3e<+!w^,!s:,!vu/!sB1!$5l/!s`+!3=,'TP!vq&P!sp&!vq,!sP1!$5x/;!2'J%;g!v[4!s\%!3<~&!$P<5!2XH&!vi2!sC2!s^+;!70b%6N!$5i+!$O|/!3<M'TQeQTQ!1pYA!$LS-T!s`+ReQT!,+<&!'XQ$!$Af/WQ!$LT1!+LP&QA;!wB0!sB,!$Aj/A!#;9$QA>!#8%/!$Ag%!'YD$!$Ad5!&aH%T!-t+%TS!w33!sK,!$A4+AD!vw1p!0u+'!sJ-Ep+06[!vm1p!0uB+TTeQTT!&Ik5!3\k%T!+qb%T!-9F&!&Ih/A!$cC%A!&I5&!&Ie8!0t;'T!+8j%T!+8j&!&Ib/>_!sD%>!+Iz$O2!&IB@!&`r+12;!&I?2!0+v96!0+v/!&I9so!ta0!&I61oO!$Kx770!ta0!&I0A!$EA$!#mW'TW!t>/!&I,&TW!t73!sd'3O!$L27!&H|}7A!|s47B!|s27!/vo&!$Hy%!s5'!|}1!s=&!/kv47!$Uk%T!+?,%TX!}26!sK&!}257!$Uu%T!+F7%TY!}26!sK&!$Vs17!$V%$!}<4!s>'!&I707!$V4$!s0$!sV+!sn%!@3T&!sP'!@/|&!$Ko,G!#994!s>$HO!$^857H!#990!s:0STZ!#9<1!sE0!#9<3!sD$!&T&'T!+BL%T[!#9<4!sP0!$L;8!$W^'T!1<r%T\!#9N4!sP0!&I^5K!#9N9!sC1!&IX4!3PI'T]!s8,!wQ-!sM2!sb0!#:j+!$LG,!#:/+^!$LG2OO!#=q57O!w^1!s:0ST!2Bf-T`!$Lh+!sH,a!#=z77!2M0'TbO2STc!wg$b!wg0STd!$L}+!sV,e!$L}8!2M0'Tf!wm&f!$IC0Tg!$L}+!sS,h!&JB5!1SD'T!'c+/Tj!$M7+!sI,k!&JE5!2M0'Tl!s8,!sn,m!t9,!sP,n!sh0!#><+o!x,'!$JC&!1R9&!#FW1!sF+!2K6'Tp!#Fi/T!-3\&Q2A!s3,!|d/!s;&!/k-;!1S#'T!/'6$ST!$lZ%Tr!#Fq4q!#Fq?7Z!sr+s!sr&!06m%Tt!#Fq4s!#Fq4!so+!14Z'Tu!#G'6!s<'!&K@7!14/'T!3UC$QTv!|j/!s<'!s\2!#>Z+w!sF+!%jI[!$9Q9!%Oh9!$MSV!'H61SrO2!'5L$!1q,J9Q8_!sl4uO2!$Mf-6!$:h'!u0~c!u0hd!u02!%JnH!x8'!#Yt%f0!vg$!#mk-f0!v4%2O2Q!%Is&!sV,1!#mD3f1!#ZF'!sV+!s++!$=+,p!;g%%7bp+01jO!$<z-!$;&$!$;Z$!$<2$!$<b$!$<z%i3O3H4!$7S$Oi3P3H4!sd$3!$<d$!$=<4!$=0-!$=H-!$=<4!$=0-!$=H-!$=<4!$=0-!$=H-!$=<3!$=0~!$=0~!$=00!$;J$!$;z$!$<L%w!#`F16\!x{%s!x{%s!s<,!#`F'!u#%!$@E,!$=o~!$=o3!$=i9!$=c~!$=c_9tO4i3Q3_H!&7U$Q!s+$5!85f$n2011!$8x$12!s/&!~8$qi3R3_H1!sS$R!sS'1!sS<S3_H!s3$3S!t$ET2_H!sR$T!sR=QSn!$$H8Z!$$H-Z!$$H-f1O2ei3U2Hx!t+$Ui3V1!s1%Vg02nDSTxQSjQSkO2!?94$!$$Y+Dp!$$^%5]p+05\!$$Y%[p!$2C%Typ!$-S0!$'P,1f0i3W1X!t8$W!s=%OL!s-$5i3X3ms'!sA$XO6!$>r+W!$AV$SO2STzg02oHST{Q2?Q8eQTzQ8f!8?M+!$=V$!sV%TO3ST!3jV%!sF0!sv+3!sk&!t8+!s`+2ST}!t#$!se%g02oc!t\4f1O4O6i3Y3a0!u,%Yi3Z2E!uF$3ZQ8CQSVO1ST~Q1dQ!448'!%B$/3SU0O1!#BZ&!%B,-3O2!@~#%8MQ8eg030CSU1!$DB2!$4i@!$4Z^]QSop!%%5$!xk>!$D1&Ty!$Cz;[!uG%2SU!$C}0!s>'O1SU3!%Di7!&wS/!$Cw%[!$Cw'[!$Cw7SU4!sC$!$C^4!8H#$5V!$Cz6!zm6!$;D-`!$;D5=O!$;D&SU5p!$9$:!$;G+YO2SU6f1f2QSgQ!%LL$!%C~1!$8E+!$8@'!$9Q[!$;D$@!$C`3!@m00!$CN&SU7O!$CQ-U8p!$CI$j!xq%!$;z'SU9O!$CT%!{<6!$I@%3!{92!s='!|~&U1!y60ZO!$J25!s;'!t\%:O3f2!t;3Z!t;,!$MH$!|+&!t2,f0!sz0\!sz-!u;+8d!~a$MQU1QU!6oA$U2Q!#3g'U2QU1O3!tJ3\!tJ+!#3g%!sF2[!v#0!#3j-!tS'SU;!t$$!#3h&30cSU<!|A2f0!#3i$[2HNpB013[f!#352!u|'!3OX%1zQ11!w-0U;!u{%f!|-'=O1SU>!uy+<QU2Q8e!vY5U!vE$f0!vA,8f!s;%2!vT1!s9$n0112:!|b+B212:!tV1!xO+!%<3$SU!6Ds$3e!~L,f0O6!u^,n20!}_+1100!#;A$!s{,SYO3Q8J!xi-!#5o,!$HD'!#5t7!$CP^!:^|%!#3:,[O3SU!t:$!:_#-6Ep!#60%!$CB%!#5x-f1!#5F5\!#5F5\!#5F'\!$R?;\!$Q{5!$Jw%!s,%!$DV,!#556!:`156!:`1+SUAp!$D8:!#55+ZO2SUBf2f3QS[QS!%R:;bp!$FT-!$Ge[!#55$AQ!#4W$!:_|%6B!$Q&4Q!$P}-!#;t~!#Ba7YQSr!#Ba'Y!#O@$!$FQ+!#<I@!yD$p!x+'!#:\+p!#:N8SUC!$P?'!#>T~!#>T&!t=$U9g031!u1+!$Hf+!$Mj~!$Mj@f!v?$!#<H;`!%cH$!13^^Fp!10B0p!$Mi/!11I$OhQ!$M_'!#49~!z42SsQSv!yx-!#4>Ep!uu'!#39Cf0OGQ!$M\$!xVA!xG__!|W9[!|W/[!|W/SU!6OH%!u%-\O3SU!ue$C!uw/Fp!u|&!xm&!uw,!sf$Y!up%!u~&!y%-!|q,FQUF!$Mc%Q!$M^'!sP,]O3SUG!$M^9\!$M^7!$GQ,!zW$!8;9-!$7S1j!sl4!$Gv7Sy!sG-!$G\6S{!sG-!$GB6S}!sG-!$G$AT1!#\|+!$E@'!$K88^!$K87^!uw2!,IA$UH!uz>_!$K;-!$DM=`!$?f$UI!$IT2`!$BF@`!#_|$!s[5u!s[@?c!s[8!$O/Dj!un&!$Jc5!5R,+!$G;$b!y5<T4!se,!$Fv7T6!sG-!$F\6T8!sG-!$FB?T:!$Il+!$EK'!$Ib8b!$Ib7b!uM2d!uM=<!$H4+!$D^=d!wy%!$H_1d!wyAd!$A/$UJ!s^6wO2SUK!u{?!sQ%e!$I?7e!yw;T>!sQ,!$FB7T@!sG-!$F$=TB!$H_+!$Ef'!$DI8g!{m&L!$HU2g!tt<F!$Gb+!$Dg=h!{Y%!$H51h!$JsGi!ww%!$GL1i!ww;TH!sQ,!$Ef0!t%5j!t%%!$Gj1j!t%/!vG9k!s_%!$Gg1k!y[Al!y[&M!$Gd2l!y[&N!t|/!$Gd4m!tC%!$Gd1m!t|1f1Q9t!1MU%!#buIp!#bnGp!#bgGp!#baTS{QS|!#bM-!sj$U!s+$VQTxQUDQUE!#b=4G!#=?&!#JC%!#=:+^p!#K,$p!#=A+!#<m,!#bD0p!#b?5p!#b8&U:!#Pv$2125!$z9/p!$d|%UO!#UW,OQU1O3SUPQ!#V~4p+05V!#U\<!sy+3O1SUQ!#Ua2!sg+2!#U`,Q!#U['!t_,f3!#U]$\3s1!#bH$\!s+$Y!s+$[i3]3LNE!s3$]QT~QU0!#Uy/!-:%-3!#Xz0!#S7,!$j7~!$iHF!#Ru&Sl!#b$/U:!#S/5Z!uH-2SUR!#S2%Z!#S2'Z!#S2;Z!#S24!#Mj%U!#aO6!$jq5!#S@&!${{9!AB{&2g!#_8,!#_K%SO2SU!?_?56!5}[/!#M98!#Sq+XO2SU!;]m+!s9$!,:;$2Q!s>,!v=,VQS!w&$!1W#8QR!sE%!$tn[!#T9$?!#bH?A!s;33:!v<3!s$-2SUWp!$wR$j!yO%!#U,4!#^,48fQQMQU=QSX!#]s,!sN&!v+%!sS4?Q!#^H-SUX!#]p,?!#]F&!sb'!#aq&2!zD&X!#]G$!#mS+f1O6!t-0!#mp-!#cj4X!s{/!#]`&!%1m4!#lQ~!#lQF!#]L0!#j}Ep+!#jo?QUTQ!#jP>U6!{A0Y!{A&SUYQU6QUV!#jZ>!#jy'!#jVc!z@%!#ix7Z!zC3!ys7Jf0!}:/[!zO,!yw%!yn-!$\X,!#jN'!ya1SZ!y6>!#V]~!#c\L!#7K&f1!#c?M!#c+K!yJ$!#be=U!:&$&SpO2SU\QUBQUV!#be>!#c+'!#bad!y@$!#ba=g032XSU]Q1Hg033\SU^p!wy+!{tFUY!{=ep!|X$!#N'$Z!&8Q'ZO!&8Q&XO!,n'&X!+9t1!&fK$U_!+8@/!s;&!%zN$OQ!#4X~!#4XSQO!#xy,!z$'!#4LFUZg035!#ep$p!wgR!#4E~!x-UU_QU`f!#c-+;p!6&D&7f=!&=#M!52c%UaQ1R!&=#%_!$kS-:!&7#2Ub!$kLI!/c/$!#5P+SUc!$kO4!-me$!$kO3!$TI05!;3W2!t`2dQ!&=a7h!#Dq0e!&8q3UfQ!&;|4Ue!t/0!sN$g!&=a/!,2?$Uh!&=a2!,2?-!&<p-!8<#%!u&1i!$lP4!,2N7UjQ!&=p:j!s~2!sU$k!+;tP!+ph'U!,~V'!s>'!&=p7!+on&!uE3m!$m&/0!v@%n!$m,21O!$\h82!v@7o!$m053!v@7!2|t6!sU+!v@5qQ9R!&:w'U!4>v&NfO!$mP0!&:>%!td3s!$mS+1!vZ+!+b%'j!u\,!+z'+7!sj3uQ9Z!&;F'Uv!$Mq4!&9n+Uw!$Mq/Uw!$Mq,!s3+!#Pg&SUxQ9`!s>'SU!4yG<!%zD'U!4xv%U!+8X%U{!ul0SU|Q9fQ!sL+}!$mp;!%z~'U!2y[%V!+4J%V!#>J$!sx+V1Q9lQ!sL+!$N'8!&:C+V!'rK4V4Q9pQ!s?&SV!'rK8!&:p+V!'rK%V!'rK+V!5I>&!sB&SV8eSV9QV8!$nV+!tP,!-]|2!+8V0!$l@'!t?'O!$nY,!tS,!%}P-V<!$n_+!sH,=!$nb8!%}5'V>O2SV?Q20QV>!};0SV@!$nh+!sV,A!&@A8!%}8'V!$|q%V!%z'1VC!$o$+!sS,D!$o'5!+946VE!$o-+!%}t'VF!&@A5!&<e+!s5'!sk,G!$oC/!%~-'VHeSVIQVH!&@H+!%~2'VJ!&@H2?O!$a65!/eM'O2QG!-3j-VK!&@H+!/eq'VLQ8jQIb!sJ'M!&@0+!-qm'VN!w/0KV!vu%KV!vu2O!&?v+!,~P'VP!&?v5B!vu7Q!&?v+!,2~'VR!$`X4!,2i'!s5,!sk,S!$rX/!+wQ'VTeSVUQVT!$r[%!&==%VV!$r^/FQ!$r^1!/iX&QR!,?g-VW!$ra%!&=`%VX!$he46!$fD$SV!,<%%VY!$he/SV!+2{&!sN'[!$rw5!5&9$SV!$d\%V!2zP1V]!$rz%!sN'^!&@f2I!$hq2SV_!$s2%!45A%V!,-o,=~p+06J!sR,a!$s8+!44u%VbeSVcQVbQ:_Q>3!,8+8!$yk'V!,3U%Vd!zN&SVe!$s'/;!/79%;!4=u'Vf!+=X;!55X'!#5#$!sa&V!-<Y$O2SVh!$s9@R!#;r'12;SVi!$s<2R!#=R9S!#<R-SVj!$s?s^!tg1k!$sB2^!#BU86_!tg1l!+=OC!+Z;0Vm!tD/n!$sH+Vm!#E}96!+ZC/!tJ/o!$sK~!&<~%Vp!$sN/1!}c2!&=:%O2QRq!}c/q!$sG%!&=Y%Vr!$sJ5!%6I$SV!$VE$QVs!}c2!-xp%!sN+u!$sP5!/mj$SV!->g%V!->g1Vw!$sS%!sN'x!$sV24!}c5y!$sY%!sA%SVz!$s\25!s?$!s0$!s\,{!sw&!sC%SV|!sV,6!s9&!,1N&!}g$!&=%+V!1u&2!&=+$!$sh37!#9X+R!&@e-W!$sY,!#Af'W!1ts8!&=o+W!#M,%W!1ts1W!,J}+!sS-!1ts8!&=w+W!&<r%W!&<r1W!1ts+!sS-!1ts5!&>-'!wQ/W!,K4+!&>N+W!,K45!+:u,!s5'!sk,:!t3,!#?^'W;!se0!#?8'W!&=8&1jp!&=h-W=!$st2>O!$st6>!wj,S<!wj/>!$sb+!#?A'W?!$sb8!#>e'W!-zS%W!-zS1WA!$s_+!sS,B!$s_8!#?7'W!-ze%W!-ze1WD!$s_+!sS,E!$s_5A!wj7F!$s\+!#?f'WG!$s\5!#?f+!s5'!sk,H!t3,!#?m'WI!se0!#?='WJ!wj&!&?/&WK!#LZ+SI!#LH/!&?/%O2QS!#?3-WLQ9`!sC'SWM!$s9;!$}X'WN!sR&!,Lw%WO!#L@0WPQ9fQ!sL+Q!$s?;!$}m'W!&UM$SW!%3H%W!1$N1WTQ9lQ!sL+U!$sE8!$}t'W!5wm%W!0f,/WXQ9pQ!sB+Y!$sN8!#>z'W!-C#%W[QW!3&_+W\Q5bQ!sB+]!se3!$}{'W!4?j%W_Q1!,%Rq!+?h`3Q1{O1!3m;1!&C[R2c!&Az/!&CXB!&C'E!3_U+SQ25O1SW`!'ys'!,'SH8QQ1yQSR!4%p$!se$!yV&p!&Be'7p!$~/$p!<V7$!si$!'7i~!'7i~!'7i~!'7i~!'7iS!#4;$!#rG%!x1$6!7A8'!s5+!x_&!'84~!'84~!'84~!'84;f<!#i=GUaQ!#ha=UcQUdQUfQUgQUhQUiQUjQ!#dSIUlQUmQUnQUoQUpQUqQUrQUsQUtQUuQUvQUxQUyQU|QU}QV1QV2QV4QV5QV7Q!#\;$V:QV<QV=QV@QVAQVCQVDQVEQVFQVGQ!#Wo$VJQVKQVLQVMQVNQVOQVPQVQQVRQVSQ!#TD$VVQVWQVXQVZQV[QV]QV^QV_QV`QVaQ!#Q$1!#PS$!#P8$!#O[,!#O8$!#N^`!#N;$!#Ma,!#M-$!#LNzVpQVqQVrQVtQVuQVwQVxQVyQVzQV{Q!#I/$!#Hz$V~QW0QW1QW3QW4QW6QW7QW8QW9QW:Q!#Dr$!#D`$W=QW>QW?QWAQWBQWDQWEQWFQWGQWHQ!#@X$!#@F$WKQWLQWMQWPQWQQWTQWUQWXQWYQW\Q!#<K$!#<-u!&W$D!#:NH!2ih,!#:>F!&V4$!#:>&!2h7$!#:>21!#:>,J!#:>~!#:>~!#:>~!#:>~!#:>h1!#:>0!s5'!x_&!#:>~!#:>~!#:>~!#:><;f:fPp+03N!#:GM!#:;-!#:S-!#:G~!#:G~!#:G~!#:G~A4Q;@Q?h!#:G';?QA5Q8{!#:G~!#:G~!#:Gb!%D'V!&Un,ST!%@,HSWa!t=&!&U<'!6Z]+!%?6-SWb!#9j-!#[F%P!#9t$TO!+d|~!+d|~!+d|~!+d|~!+d|YRQ!$fD&6!7nm+!#9|,!6n0%!#9o~!#9o~!#9o~!#9o<Op+03R!#9k~!#9k~!#9k~!#9k~!#9k~!#9k~!#9k~!#9k^WaQ!#81$!#^5&!#ge%!#81%N!#81~!#81~!#81~!#81~!#81`j!#8117!#81~!#81~!#81~!#81LNfMfDf7p+05Hf^f6p+05GfXfE!$VO%U!1W<$!#m7%f0!#rL-!$VB&1!$\?%1KQ1;QUTO2g036OSWcQUS!#7~-f1!3ts$WdQ9;!#D53!+2U%!#D:+!,++Z!#ja%USO2SWe!&sb&Wf!saAWeQ8_!&sZ,!3EG=!#rv&!t0%gQ20QUSQ2HO2!3EZ+i3^6!5|w$!w0$^i3_!s6%!yh%!}d%^SWhO2O6OtQShQ!$T:$!$OV$!$VdEU\!$V7dp+05Z!&Qg+!&R_+!#B&$!%Fm$j!s0'!$T:-!2-N%!$T7,!s8$p+06Bf0ORQ8E!%O[&!s/e!$ku$yQ2?QShf:!$Z#+!$i54!7N^/!$qy+!$[r+6!7N^+5dO2SW!<d@&T<O2!COo-f2!&iJ-aO2SW!;/G+5`O2SWkp!%8c]!$ZS$Kg037ZSWlQUTO1SWmp!$7M$jf!8;7/Q1yg038_SW!%Xp4!wp$!3u#&!s3,!%-G,!9yP&4!sb4j!sb/j!sb27!sb@UJQUK!$vU%O!>bY$6Lf0!tz'9bSWo!'|'%!s='Q1GQ1Hf0O2SWpQ1y!,lN$f0!u,/!,n<,eO1Q11g03:eSWq!t^&f!zG2fO1f0O3O!4%h$0O7!s~0j!s~27!s~,Q!sy7n!sy:U!sv%UJ!,r$+UVO!'~5,SWr!7t?+!#c[$0121O2i3`3a7!$v&$`O2i3a3a6!s5%aO2i3b3a5!s5%bO2i3c3a4!s5%cO2i3d3a3!s5%dO2i3e3a2!s5%eO2i3f3a!$w+%f!t?%3Y!$ef/!%@W@!%@H^`QU!|j$D!${wD!$^D+^O!$^D+!$|+COFf!%Nr$!#3Iv<!#3I>!?l]/6Ip+06H!uU06!9'R+5fO2SWs!$m=/f!$m=%!#3S<cO2SWt!s6,!<pb$!%E?[!#3P$MQ!#3C$L!#3C6Q!#3>:e!#3>-e!#3>1g!#3>@e!#3>-e!#3>1!sb<TDQTE!#3>1N!#3#&!#39'!s8,!#3/5e!#3/1g!~/2h!#3&1h!#3&De!#3&1!sy>n!sy:!#3&%TDQ!~j;!~c'!~\'!~U'!~N'!~G'!~@'!~9'!{gu=!{g?!<j>/6Jp!{l6!zz,gO2SW!BI_%QULO2f9!{]2WiQWtp!%Md]!{F%N!{F&M!{FPf!{F/f!{F2h!{FAf!{F/f!{F2!sb=!~c$g!%6J$Wv!s6+Sw!%I_'!{]'O!{]4O!{]?f!{]2h!zb2i!{]2i!{]Ef!{]2!sy>n!sy:!{]&Wv!{]r!#:h/!#CO7p!#:|&!%TF]5!7tx%!&z=,aO3SWwp+06!7t{-6Kp!{s&!$pb%!#:|2bO!#:|+^!#:u%!s,%!&{E,!#:|,6!#:|d!~21?!~2?!BTl/6L!uG0!~<&!~2,iO2SWx!#:s/i!#:s&;!~<3s!s^,e!t+%!%Y6Z!~F%P!~F&O!~FPh!~F/h!~F2j!~FAh!~F/h!~F2!sb<THQTI!~/2Q!~/4Q!~/?h!~/2j!}42k!~/2k!~/Eh!~/2!sy>n!sy:!#:f&H!~/l!{Il@!{I?!?q+/6Mp!{N6!zi,jO2SWy!{I0j!{I'<f8!{I1uQWsp!#3}4!{DL!{?%Q!{?&P!{?Pi!{?/!7p^15k!{?Ai!{?/i!{?2k!#:_@j!#:_%z!%K;+!#:_4R!{V4R!{V?i!{V2k!z[2l!{V2l!{VEi!{V2!sy>n!sy:!#:_&z!{Vj!#:W/!#6c2p!#:k/!%h3]5!8%A%!%'h,!%dX%!8%A-6!#Aq$!sV$p+05g!#:T2fO!#:T+!#KM$5a!s,%!%+m,!#:T,:!#:T[!~$1B!~$?!:2Y/!u9,!~2/!~$,lO2SW{!~$0l!~$'>f:!~$1x!s^,h!t+%!#?;;!w]B!~2%S!~2&R!~2Pk!~2/k!~22m!~2Ak!~2/k!~22!sb<UMQUN!}s2T!}s4T!}s?k!}s2m!|x2n!}s2n!}sEk!}s2!sy>n!sy:!#Z7&M!}sd!{8cC!{8?!BhQ/6Pp!{=6!zX,mO2SW|!{80m!{8'?f;f7!{8/yQWxp!#GHC!{3=!{-%T!{-&S!{-Pl!{-/l!{-2n!{-Al!{-/l!{-2n!#::@m!#::%}!%\Q+!#::4U!{E4U!{E?l!{E2n!zJ2o!{E2o!{EEl!{E2!sy>n!sy:!#::&}!{Eb!#:2/!#6O7p!#:F&!#5gZ!uh$!#:2%!'IE+!:D-$6!:YD-6Sp+06Rp!#nN'!#:22jO!#:2+f!#:'%!s,%!%TZ-!#:2+>!#:2R!}o1E!}o?!<x\/!u'$6Qp!}y1!}o,oO2SW~!}o0o!}o'Af=f9!}o/{!s^,k!t+%!#bI7p!wOE!}y%V!}y&U!}yPn!}y/n!}y160!}yAn!}y/n!}y1!sb>!v6&!}y$X!4&k&o!}y7W!}y4W!}y?n!}y1!/DE$!|~,61!}y161!}yEn!}y1!sy?n!sy:!}y&X0!}y\!{>ZF!{>?!::Q/!}H,!{C/!z^+60O2SX1!{>/60!{>'B!#BC%!{>+|QW{p!#Fs>!{9B!{4%W!{4&V!{4Po!{4/o!{421!{4Ao!{4/o!{42!sb<Ay!v/+!{#6X!{#4X!{#?o!{#21!z+22!{#22!{#Eo!{#2!sy>n!sy:!{#&Ay!{#Z!#9r/!z$8p!#:-&!yJ[p!wG$!#9r$!$$r+!:CW$6!:WW-6Wp+06Vp!#t{'!#9r2!~O$!#9r%j!#9k%!s,%!$%w,!#9r,B!#9rI!}Q1H!}Q?!?tW/6U!u9$p!vY1!}Q,2O2SX2!}Q02!}Q'Df@f<f8!}Q,~!#9i+nO2SX!#P=$p!#Q]C!wD8!}^%Y!}^&X!}^O!zD%J!s3/!}^-3!}^@!sb+j!sb27!sbA!v9&!#9l$4!s6+!}k6Z!}k4Z!}k>!%M5%!}k,3!|p24!}k24!}kD!sy/7!syBn!sy:!#9l&4!}kT!{0QI!{0?!='L+SX5p!}/'!{83!{3,3O2SX!%jR/63!%jR&X7fE!#A{'!{6%X1QW~p!#`z:p!{-E!{%%Z!{%&Y!{%P2!{%/2!{%24!{%A2!{%/2!{%24!{%A3!{%&8!s6+!{%6[!{%4[!{%?2!{%24!z-25!{%25!{%E2!{%2!sy>n!sy:!{%'8!{%R!#9f/!#8>+!#6G6!#Ls;!yTF!:Vt%!$/;+61!#>3%!#9f-[p+06Zp!#sy'!#9f1!vF%!#9f%n!#9_%!#8G$1!t',!#9f,F!#9f@!}S1K!}S?!C1</6Xp!vK6!}P,5O2SX9!}P05!#9]&GfC!#W=%!}M&!4TU+61O2SX:p!#Q'C!w6=!}Z%\!}Z&[!}ZP4!}Z/4!}Z26!}ZA4!}Z/4!}Z26!}ZA5!}Z&!vI,!}Z6]!}Z4]!}Z?4!}Z26!|_27!}Z27!}ZE4!}Z2!sy>n!sy:!}Z';!}ZL!zwHL!zw?!?yc+SX<p+06Yp!{#6!zB,6O2SX=!zz06!#9L'>fH!#A^,!z}$6QX!#`4<p!zuE!zp%]!zp&\!zpP5!zp/5!zp27!zpA5!zp/5!zp27!zpA6!zp&?!s6+!zp6^!zp4^!zp?5!zp27!yu28!zp28!zpE5!zp2!sy>n!sy:!zp'?!zpJ!#9D/!#7t+!z27!#LE;!yQF!:Vi%!$Am,!:DU$6!:Vi-6_p+06^p!#rf'!#9D2!}x$!#9D$6!#8#%!$Mk%!$JW-!#9D+J!#9D7!}B1N!}B?!:Eh/!v=9!}?,8O2SX@!}?08!#9;&JfF!#VI'!}<$!&e#+64O2SXAp!w$^!}I%_!}I&^!}IP7!}I/7!}I29!}IA7!}I/7!}I29!}IA8!}I&B!s6+!}I6`!}I4`!}I?7!}I29!|N2:!}I2:!}IE7!}I2!sy>n!sy:!}I'B!}ID!zf?O!zf?!CCg+SXCp+06!~,8!z1,9O2SXD!zi09!#9&'EfK!#A'/1QX=QX9p!#X,C!zd=!z_%`!z_&_!z_P8!z_/8!z_2:!z_A8!z_/8!z_2:!z_A9!z_&F!s6+!z_6a!z_4a!z_?8!z_2:!yd2;!z_2;!z_E8!z_2!sy>n!sy:!z_'F!z_B!#8z/!#7R+]p!z/5!#KY;!yNF!:W-%!$@#,!:Er$6!:W--6cp+06bp!#qV'!#8z2!u~$!#8z%6!#8s%!s,%!$,?,!#8z,N!#8z-!}11Q!}1?!=<t/!v/9!}-,;O2SXG!}-0;!#8q&MfI!#UY,1QX!=ZG+67O2SX!yu$!vrZ!=<o$6b!}8&a!}8P:!}8/:!}82<!}8A:!}8/:!}82<!}8A;!}8&I!s6+!}86c!}84c!}8?:!}82<!|=2=!}82=!}8E:!}82!sy>n!sy:!}8'I!}8<!zU6R!zU?!:NS+SX!v[$!}f8!yx,<O2SXK!zX0<!#8`'LfN!#@P0QXDQX@p!~G^!zN%c!zN&b!zNP;!zN/!67u16=!zNA;!zN/;!zN2=!zNA<!zN&M!s6+!zN6d!zN4d!zN?;!zN2=!yS2>!zN2>!zNE;!zN2!sy>n!sy:!zN'!$3=:!#8X/!#70+ap+06`p!z+0!#Jm;!yKF!:X%%!$>$,!:H'$6!:X%-6gp+06fp!&CN+!#8X1>O!#8X+:!#8Q%!s,%!$:N-!#8X+R!#8X$!|x-T!|x?!?~g/!uy8!9mx+6>O2SXN!|u0>!#8O&PfL!#T\-QX!;]p+6:O2SX!v2$!vdU!}1%!}#%e!}#&d!}#P=!}#/=!}#2?!}#A=!}#/=!}#2?!}#A>!}#&P!s6+!}#6f!}#4f!}#?=!}#2?!|+2@!}#2@!}#E=!}#2!sy>n!sy:!}#'P!}#4!zD,U!zD?c!#8>,!xn$!}G8!yg,?O2SXR!zG0?!#8>'SfQ!#?u0QXKQXGp!~$]!=HO$6f!z=&eQ2jf1!z=K>!z=/>!z=2@!z=A>!z=/>!z=2@!z=A!5FA$SXT!s6+!z=6gf1!z=2!s8+!$wu$1O2SXU!yL,!uL0!zG-@!yL2A!zG2A!zG=!uc0!zG-!sy>n!sy:!zG$1QXT!zG2!#8@/!#6p+ep+06dp!#8T/!#J3;!yRF!'1X%!$%-,!:J_$6!:Yz-6kp+06!uh$!%$A%!#8@1BO!#8@+!<UN$6!5AG$!$0W/!#8@+VO3f0!|t&W!|t?!5C-/!un3!|{%!|q,AO2SX!=%H&LKO2fSfO!#Sb-QX!$;c+6=O2SX!v6$!vOP!|{-!|q%h!|q&gQ2jf3!|qKA!|q/A!|q2C!|qAA!|q/A!|q2C!|qAB!|q&X!s6+!|q6jf4!|q2!s8+!|q%4O2SXY!{v,4!u?/!|q-C!{v2D!|q2D!|q=4!uV/!|q-!sy>n!sy:!|q$4QXX!|q3!wf>B!wf/B!wf2D!wfAB!wf/B!wf2D!wfA!5Hz$SXZ!s6+!wf6k!-7}&!wf+!s8+!wf%5O2SX[!vk,5!u?/!wf-D!vk2E!wf2E!wf=5!uV/!wf-!sy>n!sy:!wf$5QXZ!wf0!#5W/!#4/+ip+06hp!#5k/!#G2;!#5kE!:Ym%!#|w,!:K\$6!:Ym-6!v\$!u6$!#g#$!#5W2FO!#5W+!/R0%!5PD$!#}|-!#5W,ZO3f0!z;<DO1QPo!yu;D!yu/D!yu2F!yuAE!yu$!s3+!yr6mf7!yr2nf8!yr/8O2SX\!xw,!;m7%!1L3%!yr,G!xw2H!yr2H!yr=!;n[%!sy/7!syBn!sy:U!sv&!ug$F!ut%!y|0!u`/of9!u`/9O2SX]!te,!0#<%!/`y%!u`,H!te2I!u`2I!u`=!:AH%!sy/7!syBn!sy:U!sv&!u`$G!u`3!|\0!{4,mp+06lp!|p0!#?N;!|pF!:Uo%!#t7,!:IN$7!:Uo-7!s8$!|+$!$dk%!|\2J!|\-!5RP$6!5S]$!#q:/!|\,^!|\%!x5&71f;!x5/<O2SX^!w:,<!x5&I!x52K!w:2L!x52L!x5=!;vx%!sy/7!syBn!sy:U!sv&!x5$J!x54!uL+=O2SX_!tQ,=!uL&J!uL2L!tQ2M!uL2M!uL==!uL&J!uL2!sy>n!sy:U!sv&!uL$K!uL1!zY/!y1,71!yM$p!zm0!#8P;!zmF!:Q^%!#ez,!:F=$7!:Q^-77p+076p!$Q'+!zY2N!zY-J!zR&!s,%!#_R-!zY,b!#X&$!wy$?O2SX`!v~,!;pw%!+PE%!wy,O!v~2P!wy2P!wy=!4}V%!sy/7!syBn!sy:U!sv&!wy$N!wy2!t?+!&YT&N!u:2P!t?2Q!u:2Q!u:=!&c-&N!u:2!sy>n!sy:U!sv&!u:$O!u:/!z30!xc+75!y#$!#4R0!#6#;!zGF!:N#%!#TG,!:C$$7!:N#-7;p+07:p!#K-'!z33R!z3-!C\f$6!Cqy$!#UL-!z3-f!z3$!vl%!:3\%6!0:i1!sz%!vl-S!wg2S!wg=!;sW%6!09s1!5<;$!sy-T!wg2T!wg:D!wg&R!wg0!t=+!1U&%6R!t=2T!t=2U!t=2U!t=:E!t=&S!t=,!x|0!wT+79!wp$!y81!#4J;!y8F!-Cc%!#P\,!-Cc$7!-Cc-7?p+07>p!$-o+!x|2V!x|-!-An$6!-GR$!#Qa-!x|-j!x|-!;vH%!+\'%!vj,V!vj2W!vj2W!vj:H!vj&V!vj-8MQSh!#U'=7!,B2+SXa!w3<!#TX+WO2SXb!#^y/W!#^y'cfifefaf]fYfUfQf!;0f+6TO2SX!=H7+6SO2SXe!x-^!,B3$7>!#UH$7=Q2jf!DvO,!um$!y_-!x7+7=!xS$p!ys0!#3v:!tkG!:Eq%!#L5,!:;d$7@!y_/Cp+07Bp!#t'+!y_2Z!y_-!'15$6!,Gd$!#M:-!y_,SXff0O3i3g3ms!+5k$gQ8MQ1<QUTQ1<!ur&Xf!xj?!'Gu&SXgO2SXhp!}#;!w},XO2SXi!xm0!'G{&SXjfjfffbf!E67$Rf!#[#,UO2SXkQXdp!}m^!x`%?!vo%>Q2jf!?B=/!v:$:g03<5!xc&!x^<!uR$!x^Z!td$!,O1%!#]1,XO3SXl!to$!xf/Bp+07Ap!$%E+!xf2Y!xf-!x_&T!s,%!#^9,!#3G,I!uN,QUTQ!}j?XbQ!}H6XdQ!}-ag03=!tT$?!t[%Ap+07@p!#`ECDfAf=p!$G0'f!'Z9$BQ1F!sn9!v?&!+8|$!ss/O9g03>\SXmQ1H!#Tc8!7yT&!s3,!#[x,!?e{&Xn!#U+:!se'j!se27!se0o!#U/:X!#[~%p!s6+SwO2SXq!#U5,SXr!uf$fJQX!30-'XQ1ap!#5s$!s9'bp!+e,&!s6-4!s625!s626!s62=O!-a;-!s$+SXsp+06NfBf>Q8!7@h+QXgg03?lSXtQ1vO1SXuO2SXv!vn,O2Q1RQXnQ!#3@$!uT$xQ1!:l`&Xv!vZ,!sQ&o!sQ&yO2SXz!sQ0Xp!sJ&q!sJ&{O2SX|Q8qO2SX}O2SX~!&'I/!%rB%1!s%-!/+\$!/&B'z!s/'v!/'H$Y0!/%l%SY1!/a~,Y2!&87+!7ONvQ!7F$$?6!&`SM!/^k+Y3O7SY4!-xG_!-~b%6!&`I&TO2SY5!7PO2Y!+Uh+!7Ih\!+Ti11QO2SY7O3SY8QY5O3SY9!uV2:!v[GY8!sV+;!-yV$!-yHRSY<!yC1dQ?EQ1R!6o3$SY=O2SY>!{a%f4!vB$!s?%?!68o/!#;r%Y@!vd&Af3O2SYBQ1RQ?GQY@O2O!&=Z+!&=`1p!-vI,SYC!#cO$`!#4?%]O!#4f&[O1!#=5+@O2SYDp!Bo4%6S!'ec%@i3h!%x=$!%~s$h!%x=$!s2%Q8RQXzQX}!|?6Y<Q!tH-7!tH+j!tH'!t;%[!t;0!t1:|Q8q!}J?!|h/!7Pt}?9Q?K!+\U%!7WY&QY3!/%da!t&&4Q!|84!|5`!{f&!u/'Av!&kf'!uaJ!+^R%wO2SYE!th%!|++!|%SSYF!{x1SQY!A:i'f3!{l+!{i&YA!s=%?cO2SYG!sO-!t]%H!{fHSYI!z>&p+06\!z/%!#S>$S!7X^&!z/69t!/6d%1yQXxQX~O2SYJeQYJe!#9?+1JQXgQXtg03@LSYKQXsO1O1SYLO2SYM!#:Z/Xw!#`L%!uR%M!#:L/Xy!sC2XpO2QX{O2!'{#'eg03ATSYNQXrQXgQYLO3e!-w8&!#=h$XsO4g03B_SYO!#@5;X!#@5-X!#@51!-JH%SYP!#@5:X!#@5-X!#@51!se+Q!#@5:Y!x<&R!s6+!x:%S!#@5-YTp+07AfKp+06]!#J]/!+NY&SYU!x5$fCf?!#?,-!sX%5_Q!sF%]O2SYVO2SYW!uh,!y_%YP!sG&O2SYX!wC-W!uS,!sP&Q!sP-Y!sP0Y!-TJ%YS!sI-Z!#?+$Y[O2SY\Q!#8U/!&OQ2!#>@Z!7eUC9!#4N/SY]O7SY^!#<ae<J!/q+&!#3%&Y7O3Q<J!x%%_!tF2`!7e}G!#</6a!vX1dQ??Q1Rf!7b/$YbO2SYc!xf+f1!xc$@f!z?&d!#;o$eQ!7doDSYff!&RO%6!&2H'!#M:$!z4'>O2SYgp!#oZ%1_!7dv'8RQYYQY[QYaQ!sm%7!sm+j!sm'!s`-Y!s`0ZQ8q!y2>!#:b~4!#:b'!#Bp,hQY]!#9fb_!#9f,4QAvO3SYi!#9iN4QYEO3SYj!tk0!yYQSYk!yP0!y9%2!7dj$0O2SYlQYb!#9_+dQ!#9U&YH!yX%!#9D<m!#9D$Z!xE-6O!6Lb'!#9,-YXQY\O2eQYNQYT!#4H$YV!#7\%IQ1H!#57&YUO4g03D3SYn!#7^;Y!#7^-!,ey16!,e3%SY!#~s;Y!#7^-!,er1!se,p!#7^:!,ci$SYq!s6+!#7^$r!#7^/sp+07BfLQ1sQ1xp+06LfD!#OL/1sQXtQ1wO1O2SYt!uE,!wE&o!7b?$YuO2SYv!#6j,t!u1,!sQ&p!sQ&!tV$x!sQ0Y!0S=%Yr!sJ&yO2SYz!#7>%{O2SY|Q!}+:!&_cC?\!|0C?[Q?Y!zpKSY}!zg0?A!7b?,!zk%~O2SZ0Q1dQ?_Q?^!z\7SZ1!#4s'\!#4s'!+-E$1!-6]'Q8RQYxQY{QY}Q!sX%7!sX+j!sX-N!sX0z!#4V&!&vSS!#4PW!6a/$!0/U&Q?[!7k=bZQ!6`X-!#;'IYEO3SZ2!tZ0!xBESZ3!x9-Q!x9%Y~!#3q'8IQA|!#FH'!#H#%Z4!sN$!xF1SZ5!#3p$[p!C<i$!#3h6vQY|O2SZ6eQZ6!#Eo0!|x%YKQ1xO1O1SZ7O2SZ8!}$0Yu!#EM-Z8!|r0Yw!sC2!|d$Yy!#Ej-QYNQYsQ1sQZ7O3eO9!1}a$!~`'O4!+ZB-!#bv+7@p!#j=4!#p{6!#d]J!+Pi86[QB9O2SZ!$/<&[!+AL$!#5:9!+Q?-6!+Q?/O3f!E^3-7Fp!3pk'p+06^!#e72]O!#e7+!&=h$6!'|>$!$9B-!#e7&SZ:!+Z|&!v@~_!#gc%!$:f+\O3SZ;p+07CQ!tQ%!#k|<?O!#qh'Z<p!#i\:!#kA+[O2SZ!%-a&Z!wJ$>fm!#g>0QXiQXbp!#j3]!#kb$!?&H'!+7T0!+o]1Z!vj$AQ2jf!Ea+,g03ECSZ!w3$Ep+07DfMp!wND!#lG6!w]Z!uI3!vC4UTp!$]11!yy%\!#hq$!$KA<f3f=f!sJ$Rf!z9$P!#3U$LOg!+]V'!#s$+!uc8!uT_`!|r9\!}H$!s3+!}E?\!}E/\!}E2!C4Y-7Gp!3/:'p!{Q$!}E2!&H6,6Z!}L0!$9t,!}E'!-,+$3FWSZ!v2$Dp!vF?!xt_a!}I&!tS,^O3SZB!#D-8\!#D--!+\I16!;1_,!#D'6\!#D'-!,}X1!sb>!#ST%!$Cx,]!$Cx2SZC!s];!#6y$D!s`,!xZ>]!xZ/]!xZ1SZ!}P$Ef!@/5-7Hp!2@u'p!z,$!xb2_!xb-[!xi0!$?],!xb+1f0fGfCQ!+a2,!sN-_O3f0O2SZFg03GkSZGQ1R!,o$%\O2SZH!7;{%\!9FL$ZIQ!+P[/!wy$^!+aZ66!+^a16!=zo&ZJ!wZ$!+QL1j!so8j!so27!so0K!so7!w-$_!#IJ$ZL!su/!s?%!#?}$!/qh$!+Xr,!u_+]!u_&NQ!v&'!+:~$6!/@}$ZO!s;$!s8'!'Qr$ZP!v46`!+ao66`!v42!+^Y<!us%!sl4j!sl27!slB!um$!,~;$!so/!s<%!{Y$!v$3!uX-!3,1'ZQ!v,&!Djl&!,_A$SZR!s;$!s8'!sS&S!v,6b!+a`2!s<'!v,0d!v,Bb!+bN66!+`#1!sl?!uo$c!v,%!-+p06c!v,9!uX-!4nf'ZT!y4,30p+06!3/l$ZUQ1R!s8,!ya&V!v,6d!+b@2!s<'!v,0f!v,Bd!+c-6!sl/7!slB!uo$!-#b$!so/!s<%!v,8!uX-g!uX+W!v,-!u/$!3}B$ZX!sS$!s8'!0LL$ZY!v,6fO1!+bl-!s<,!v,0h!v,B!sl4j!sl27!slB!uo$!&O6$!+dK16g!v,9!uX-i!uX+Z!v,-3p+06!1H:$Z[Q!Cy^&6j!0qL&Z\!v,6hO1!+c}-!s<,!v,0j!v,B!sl4j!sl27!slB!uo$!-&G$!+e\16i!v,9!uX-k!uX+]!v,-9p+06l!v,%^Q!Bsp&6lO!-xW$SZ_!v,6jO1!+eJ-!s<,!v,0l!v,B!sl4j!sl27!slB!uo$k!v,%!+g%06k!v,9!uX-m!uX+`!v,$y!v0'Mp+!5Sn$2Q!@P\&6nO!>~^%6!9:>&Za!sY-N!sY1!s5'!@P_$!sY,b!vi6lO1!+gQ-!s<,!vi0n!viB!sl4j!sl27!slB!vS$!&2:$!+i016m!vi9!uv4o!uv1o!uv+!=D5&Zc!z6'!9it%!,q2$SZdQ!0Z#'0!0Z#&Ze!vK6nO1!+iY-!s<,!vK/!,r0&!vK<!sl4j!sl27!slB!v5$!&&d$!+k816o!vK9!uX-1!uX+f!#=Y&!8i>%7!,?N$ZgQ!0\q'2!#4q'h!v,570O1f!2{0$fC!v,+!18q$!v,-2!v,A!sl5j!sl27!slBJ!uM$!v,%!so-!s<%!v,8!uX-3!uX+i!#Cg,!#Uc&WO2SZjO2SZkQ20QZj!68W$Zl!v+62O1!Fuc$0fE!v+,2!v+2!=2-&Zm!v/<!so4j!so27!so-!v/<!$#3$!so/!s<%!v/8!uT$!ul+XO!6;7%Zn!v2&!9k2&76!y9%oQ!'ga&76O!9k5$SZp!v364O1f!,~d$fG!v3,!%fN176!y9B!sl4j!sl27!slB!ur$!%fY$!so/!s<%!v08!uX-7!uX+q!v,&!8ip&7!9me$ZrQ!10+'8!#;+'s!v,66O1!Fr%$0fI!v,,6!v,28!v,B!sl4j!sl27!slB!uo$7!v,%!so-!s<%!v,8!uX-9!uX+tQZG!uX38O1f!2I|$fK!uX,!%R917!<mf-1SZu!u[6!so4j!so27!so6v!u^6!%US$!sr/!s<%!+~t+SZw!s^8Sr!s^8!+zq'SZx!s^8!#Pz$y!sa6wO2SZz!v|-SZ{!st%SZ|Q1yQ!v%%ZvQ!s>%Q!v989O1f!-;#$fL!v9,9!v92;!xnB:!v6%!so-!s<%!,2s>7:!v3%!s[5u!s[@!z$$!s[5!z$5O2SZ}!#DM,Mp!1Ca%2SZ~Q!#AF&7<!#AF&!sB&[0Q!|{5:O1!FrU$0fM!zI,!%OJ17<!|{B!sl4j!sl27!slB!uc$!%OU%[!sr0!s?%!|~8!ub-=!ub+=!ub%2!v>-Np!+1{$O2S[3Q!#A3&7>!#A3&!sB'4!v>6<O1f!+,X$fO!v>,<!v>2!8Zi%S[5!vA<!so4j!so27!so-!vA<=!vA&6!sr/!s?%!|F$[7!vD3!uh/?!uh+!?cT$[8!#4K0j!tQ&!FoT$0fQ!tw,!%<$17@!#3Z/[9!tz6!%?5$!sr/!s<%!#3Z,[:!s^8!|M$!s^5!#3Z+[;!s^8!|P$!s^5!yR1S[<O!wr$=!x]6!us4o!us21!us4Q1yQ[9Q!s|%Q!v$8@!v$%!/au$f!s<,!#3L?@!u}%!s[5!#3L>!7Z,$S[>!s^6!y6$?!v$-!u}%@!xr1!sT$!34X$f!5@M$fS!s<+!x%/A!tM6A!u&%!s^5!x%-B!s^8!u,%C!sa6!u,$D!u,-S[EO2S[F!x,6@O1!sh/!s<,!x,0!<d|%S[!,:N7j!so8j!so27!so-!sl&[EO!xp$!v77B!v7%!/d#$fT!s<,!x;?!%;b%[H!s^6!v4$!,:|-O2S[J!x96C!tH%!-E:$fU!s<,!wY-K!tK6!%8G%[L!sa6!tK$!#g4-S[N!wT6BO1!sc/!s<,!wT0!72\&[O!wT<!so4j!so27!so-!wT'N!wT%!uR7D!uR&Pf!-GS$fV!s?+!uR%Q!uR0R!vu6!%4g$f!-D4$fW!s<+!#3s+S[SQ8q!v56DO1!s^/!s<,!v50F!#<aA!sl4j!sl27!sl8!tc$!s7%!s2%!tf,FO1fYO2S[TQ20fZ!ti,G!ti2!;<k%S[UO2S[V!$GX%!sm'HO1f!-@O$f[!sj,H!sj2!2g,%S[WO2f1f0O4O!:Z_$!:8W$SS[XQ[TQ[V!--%1S[Y!uz,GO1fZO2S[Z!t<,j!t<27!t<-O2S[[f:!t}'j!uC&f!:7J$f\!sg,I!sg2!<\4'!tz6]S[\Q[ZQ[[!tz4]!yG,I!#6Q$[O2S[^!t<'!tj$!-iX$[_O2S[`f9!tl'!sC$K!#v5$[a!Fk1$0f]!s?+!s\%b!ta8{S[cQ[^Q[`!ta4d!t',J!~y$S[ef\O2S[f!t-2uO2S[gO2S[hf8!td0L!s_&if^O2S[jQ20f^!sB,!s_$kO2S[l!tj6\S[mQ[fQ[h!tj4n!uo/!}Y%of]O2S[p!t12!}\$!uw$rf7!tj0M!s_&sf!vo$tQ20f_!sB+!s_%!to$v!tj6WS[wQ[pQ[r!tj4x!,H_0o!y+&f!7<x$!tj$!s<,!{Q0!<Ue%S[y!s,%zO1S[{!~16!su4j!su27!su0|!s,%}O1S[~!#5<5L!v$%\0!s{$[rO2S\1O1S\!$6o$S\3O2Q[z!#GO&!u2$LO1!vV$\4!vV'!s?,!uK0!/zH%S\5O2QQ?Q!sW%`!sW,M!sW2!<Yk&\6O2f7f1O1Q20!G|P%o!sx&!sW0!<WJ+!wQ'f0!s]$Q?g03HHQQ?f0O2S\7pB!-7t-012!;]O$Rf0O5!s0$VQ[{eQ8RQ[~Q\3Q[!#MS'j!uj08!uj,j!uj27!uj-!ug&8!ug,j!ug27!ug09O2f6!ug1j!ug27!ugBQ!u[&]S\:!u^A~!u^$!xQ$Q\1QZGQ[tQ[vQQ?Q!{r%`!y4&N!{r%\;O2f3!tl/!u2$!sC&<!t[?W!tX@\2e!$?B'!sU-!'j}$!'g;$]!x#'012F!s]%!sg+!s<%W!sw,!s+$\!s6+!,Np${f4!s6&X!s+$|f>!s6&E!s+$Yf=!s6&\!s+$]fJ!s6&^!s+$Dp+02!sy'_!s+$u!9HN$!s9%v!s+$wp+02;!s9&x!s+$tp+045!s9&y!s+$zp+047!s9&{!t]%p+049!s9&}!s+$sp+04l!s9&~pB01!,C}$:!s9%3!%%>$2p+05<!s9&!$~S$rp+05!uT&3!,U5$5p+05@!s9&!,{T$7p+06Q!s9&8!s_$qp+06PO5!-7c6op!$+Y%ZJ!$2J:!sD$K!sD5ZLQZM!$1p,!,Th7ZCQZBO2e!sW$FQZGQZHQ!$/52Jp+06_!#;/$\=!$,S5qO2S\>O2!#GM86_!#:+$\?!sa6uO2S\@O!#CT+!$-4$!$-#$ZOQ!$,[2!s^$!/+Z$!$+#5!#Nm=6!/+T$!s[6!,\90!$+Z$!$+H$ZRQ!$'|2!s[$c!tN%!$&H4!tN?c!tN%!s[5!tN5RQ!$&i$ZUQ!$&E2!s[$!,c/%!$$i4!tN?!/&e$!s[6!tN5UQ!$%2$ZXQ!$$f2!s[$!,bd$!$#25!tN?g!tN%!s[5!tN5XQ!$#S$Z[Q!$#/2!s[$!'HZ$!#}S5!tN?!,c+%!s[5!tN5[Q!#}t$Z^Q!#}P2!s[$k!tN%!#{t4!tN?!,bp%!s[5!tN5^Q!#|=$ZaQ!#{52!s[$!'/s$!#yY5!tN?!,b{%!s[5!tN5aQ!#y\$ZdQ!#y82!s[$!&~R$!#w\5!tN?o!tN%!s[5!tN5dQ!#w}$ZgQ!#wY2Jp+07!3kD$!#u}5!tN>7!-WO$!s[6!tN5gQ!#vF$ZkQ!#u{2!s[$!&fR$S\A!#tG5!tQ?3!tQ%!s[5!tQ5kQ!#te$ZoQ!#tA2!s[$!&]S$!#re5!tN?5!tN%!s[5!tN5oQ!#s-$ZrQ!#rb2!s[$7!tN%!#q-4!tN?7!tN%!s[5!tN5rQ!#qO$ZuQ!#mj%w!s+$x!sH+uQ!#k&$Z~Q!#jW2!s}$!&<e$!#hx5!tp?;!tp%!s[5!tp5~Q!#i:$[3Q!#hg2!s[$=!tN%!#g,4!tN?=!tN%!s[5!tN4[3Q!#gD$[9Q!#dX$!#f&$[;!sH+9Q!#ar$[AQ!#_s$!#^8$[B!sH+AQ!#]%$[KQ!#[g2!tG$C!u:%!#\O4!u:0[K!sw+KQ!#Z'$!#YQ5!sa$E!|H&B!#Z75qO2S\!/<=;7E!#?+%D!sa6uO2S\E!v?2!tQ$[XQ[YQ[\Q[]Q[cQ[dQ[mQ[nQ[wQ!#P@2!ss$L!to&F!#OO-!s?%!to%GO2O2S\HO1S\!#A^,[jQ[lO2S\JO1S\!v/%Q\HQ!#L6%!si$M!vl%_O2S\LQ!#RU0!u&%Q?Q!s@%!#I{,!tD$MO2f5!#I{5!sC$N!#I{>{S\O!#I~@I!#KX$KQ8qQ\J!u$2!zM$!u$$P!u$2u!u$+P!u$2!wT$QO2f4!u$6!sC$R!u$?\S\!#P:@\K!#L$&!#K~~!#K~~!#K~~!#K~~!#K~J\=Q\>!#KY4\?Q\@!$Zr+!#KW7E!#KW$OO!t2$!t>%XO6i3i3CT!+2j$ii3j3S!s3&ji3k3FR!s3%ki3l4SA!+3:%lOTQWmg03HgS\TQUSQWhQ8vQU!61d$QWg!,RW/!s=&S\UO2S\V!#\L-Q9Z!sE,W!,-7+U!#n:$kQ!,-0$!sI+XO2Q\!41a-\YQ9`!sF,!3aj$yQ\VQ20Q\U!s=$O2S\!;Rs&\\Q9f!sV,!;Rl0\!5qU%\!5qU1\^Q9l!s[,!8yl,\XQ!,$Q,\`Q9p!sN,a!sN-UQUS!sN,b!,Dt%!sQ+ceQ\cf4!+9|$\dQ\[Q\WQ\YQ\ZQ\\Q\]Q\^Q\_Q\`Q\aQ\b!tG$!s}$!0Dc$!s]$!$nu$!;H5%!s~%fO2S\g!1:f,!1M/'w!1KX3]O2S\hQPz!1K7/{QPI!1JS7S\i!$x:M!+;z9!9a=B!0Ce$8`!$s='S\j!%=tB!-wN:!1GEIWe!1GE,:Q<JO3S\k!tO'8!tLZWf!%?{_!+>}%`!%?p2!s[F!%,m+\lO8S\mO!1JFO!1C}+\n!1BrP!2DW+1!9cS$!zL%oQ!1A]&!~D&?=f!}Y$p!|-'!#3F-f!<1P+\q!sE&!sc$f3!}0$S\r!#3V-!s++!%,D/!;3^'!1BD$\s!'#v$f8f@O6S\!+HI$!+K=$!+IQ$!+LE,!+H1@2q!~?,1zO3e!sA$!+HFF_O3O6fmfEO6i3m3SL!#9>$mi3n3PC!s3%n!-2l'!,ry$10!-3:05i3o3H!sS&o!-3A1!sS6p3MI!sS%p!sSEq3WM!sS%q!sSEr3MU!sS%r!-5d1!sS6s2E!sR%s!sREt2m!sR%t!tS713V!sR-u2b!1Ic$u!sREv2b!#<n$v!sREw2b!#;u$w!sREx2b!#>%$x!sREy2b3!sR$y!sREz2b2!sR$z!sRE{2b!vR%{!sRE|2b!s2$3|!sRC!sL$gO6QUR!-8%,SY!s3-T}!-7z+T}!-fS$UQ!}l&8CQT|O1QU!4\c%!-7'+!-rq+f2!-7'$}2!z9&}i3~2L!tp%!#BZ$!-6{;lO3Q1@QWp!&736!#py%5!%GN+!11+'ZO!,Q&1!sT7!sQ+!sI$!#BG$p+06Af1O3!&3}+Bf2O3!%J#%!-N=,Z!tD5\!tD5VQ1WQ!1B\'1zO2S\uO!+CP-\vO4!-9R;!'L2@;p+!+B6[!$v]%!+AB,^!ut%E!&<G-!&3/'!-5K&!09p0_!v#%!1:V<!$sn&!-1u/!s;'O1!-tk7!4&d0\w!$ta$!s=$!-&5$_!-&5;_!-0l4!$u4$5Z!-:B6^!uw,!%kV+!%'o%!%%l2!Ho81AQ2f!-7#4S\xO2S\y!%+R46!Gv9/!'dF8!%+O'5]O2S\z!sl&SyO!'Np'!z8$!6bY$\!+;L&!zC2^!zC3p+!0/\9QUBQU!yA$!yKK!tM$np!'R='!&My$D!vK=!-:c1!s2%P!vW5!s$+2S\{p+06CQ2jf5!%rj4!-:]>!yz/!%$c&O1S\|!-:t4lQ!-:P8l!zW+O!-3Z&!/zB$!-:K&]O1f6!-:K:]!{T7]!{T-!-4;=!'WY@!+9_S!x$,5!BFc%!{T-!B<j$6!BFc-!&=Q+!-'@&!~1-!-q&7!3=3/!}Z&`!}Z+`!}Z<`!}>5\!s@%!}a&!-h0,!}L4!|i8B!|i0!'ie2p+06!>v4+5^O2S\!GWh%QT0!|i2]!|i@!#4H1~!|l'jp!|q6!tA,[O2S]0QU!xB$!#7KO!|~-!|y%EQ!|,%DQ2jf6!|,=l!|,,U1Q!-<37l!#3+-!|D,!{D-U1!|^2!sV+!-y4<!'_e@!+,~D!v4<5c!{,&!y5,`!{,%G!{,/Jp!{2&!-:L&!%-w'!-<S0a!zh+a!zh<!+B-%!z\&!+C8+^!zUIC!zU0!'qA7!y:,_O!'_|/5!$##$!z\2!4>F$]1!z_<!3GW0]2O2S]3O2S]4p+!-KK9!tQ,\O2S]5Q]!vf$!#?7T!zj%!ze%F!ze&EQ2jf7!ze611!#W}-]2O2O2g03J1S]6!#Cn;_!#BP4!,n[0]7O2S]8O2S]9!s]7!sZ+O!v8$:!#Cz%S]!wv$!&Q?$!s[-?@O2S]<Q1[!&<i-!4Az&f>f1!-8`M!4t$%]=!#Qj$!s9$O!1Na3h!,mZ/!#S&%]>!-8jJl!v,1?O2S]@!-8m5m!sN1!#y\$Q!,qq3!'iU$!sN,!u7$C!tl3!8t^9o!sb1!8t^4]!8t^6]E!uu0!sN$G!-8v/n!sv%H!-8v2!/ic9!-64%]I!u,3!8t^561!-5_5]!8t^;!'rE&!t|1L!/~`P!1/e']!4LE%!s>,!-5E$K>!u-1N!-8b/!<u#$]O!-8b28!v+5!s>$9!sV%!1Rq2]!8tG56:!v+7!8tG;!'>>&!v+1SQ9R!-2n']!<aL&V6O!:1;8!-0$+]!8tf%]V!ty3!8tG+!-3T+]!8tG/!0+G&pQV!$F50]YQ9ZQ!t%+!8t05!-0k+]!8t00]!5'r&Q2A!s3'S]\!#i+,]]Q9`!sA,!8t0;!-1-+]!5>y%]!7`r%]!8t01]aQ9fQ!sL+!8t0;!-1d+]!4Kh%]!8t0%]!8t01]eQ9lQ!sL+!8t08!-1^+]!-%^$!#j,-]hQ9pQ!s?&S]i!-8u8!,q>']!;%@%]!5st+]!8tG&!sB&S]leS]mQ]!8tG+!tP-!8tG2!t%%!-8u3!t?'O2QG!1U<-]!8t8+!tc-pQ8jQId!sJ'q!-86+!,ra']r!-4,0!Fbi%KX!vo2!3ND,!,rX']!3ND6!-3G+!vk-!3ND,!,r~']!3ND,T!$GD%6D!,st,]!3N50!0/g']xeS]yQ]!3N5,!30j']!3N53F!vf3!s<,!vf%;!5p,-]!3ND,!31'']!3ND0;!8e]%;^!si&!sb'!3ND,!00E']!3ND9!,t`'^!-@x%^!-@x1^!3ND,!sS,!0'[-!6z+/^!3N5,!,tj'^!3N5,;!>iN%6J!w%-^!3N50!,tT'^6eS^7Q^!3N5&!;@l%^!3N50!$rS$kQ2BQ>9O!8fX&!;@a%^9!vu-^:!-7|%!sC';!-,?/>!-xp$Q><!-,20^!9z_&!;@|%^!9z_0>!D3R%>?!vY2>!-7b%!;AH%^?!-7b2P!-+}3^@!-7b%!sA%S^A!3Cl2!96B%^Bp!&Y6%!s_&C!-7o+!sI'DeS^EQ^D!0++5!86D%^!3+w%^!6}~'^G!-8?/>!0+/%>!3N>'^H!0+28!/qR'^!8[U%^!:;y&S^JQ:mQ;|!-7b@!3Km$^!1iZ$12;S^!3N<3Y!#<U9!1O:0^M!-7es!6F@$^N!tj,!3N<3e!#AG9f!tj1P!-7hC!-UH0^QO2S^R!tG,!3N<,^Q!#Dx9!7oW$!#]+/!tM&T!-7k~!8}%%^U!-7k/!8}%27!8}%0!s5&S^V!}_/!-B]%!sC+!-B]57!71R%^YO2S^Z!z1$!-B`1^[!-7{%!sQ'\!-7{5!6=I%^!4>y%^!4>y1^^!-7{%!sN'_!-7{2!5J&%^!6s,/^!4J&%!sD+b!-7~2!4Vk%^c!s3$!s_,d!s}&!sF'e!sY,!4Vb%^fQ!-8%-!#@o'^g!-8%2>!#9l6!-3=-!-4B'!#@b'^h!wN/i!-8;+!sH,j!-8;8!#?+'^!72%%^k!#:80^l!-8;+!sS,m!-8;8!#>}'^!1lK%^!1lK1^o!-8;+!sS,p!-8;5!#?L'^!4Nm/^r!-8>+!sI,s!-8>5!#?Q'^t!s8,!sn,u!t9,!sP,v!sh0!#?U'^wQ!-8A-!#?4'^x!-8A2!<]c3!s<,!x&,!s:0S^!3nc-^z!-8S+!sH,{!-8S8!#?K'^!<$?%^|!x&2}!-8S+!sS,~!-8S8!#?]'_!#?<%_!#?<1_1!-8S+!sS,!0DQ5!-5i+_3!x&/_4!-8V+!sI,5!-8V5!#?l'_6!s8,!sn,7!t9,!sP,8!sh0!#?u'_!68Q'!-4:&!;wa'_!1RT%_;!0,:5!02d'_<!#LS/_!1wf%_=!x<%!s6+>!x5-_?Q9`!sA,@!-93;!02c'_A!sR&B!x9%_B!#LV0_CQ9fQ!sL+D!-93;!02d'_!7yT%_!4c5%_!4c51_GQ9lQ!sL+H!-938!02e'_!-;P%_J!xA0KQ9pQ!sB+L!-938!02i'_!0N{%_NQ_M!sk,O!vw$!sB'!66\3!#@4'_!0NH%_!5{dC!&/}V!$6i9\l!$6iFP!$6i+!,|tB!swI!&UH'!&1=J!un'!#aj+!2rL$!z7+f1O2S_SQ20!&?i$!xx'!$2T-!&19&7!/8/$!|Z$1iO!,YG~!,YG~!,YG~!,YG~!,YGY!xW'cO2Q20fc!x:%!-Xw&!,Y>~!,Y>~!,Y>~!,Y>;O2f6!#i1G]=Q!#hK=]@Q]DQ]FQ]GQ]HQ]JQ]KQ!#d-I]MQ]NQ]OQ]QQ]RQ]SQ]TQ]WQ]XQ]YQ]ZQ]]Q]^Q]aQ]bQ]eQ]fQ]hQ]iQ]kQ!#[r$]nQ]oQ]pQ]qQ]rQ]sQ]tQ]uQ]vQ]wQ!#XV$]zQ]{Q]|Q]}Q]~Q^1Q^2Q^3Q^4Q^5Q!#Tw$^8Q^:Q^;Q^<Q^=Q^>Q^?Q^@Q^AQ^CQ!#Qe'!#Q=$!#Pz$!#PM3!#P#$!#OM`!#O#$!#NM,!#Mo$!#M7z^UQ^WQ^XQ^[Q^\Q^^Q^_Q^aQ^bQ^dQ!#IZ$!#IM$^gQ^iQ^jQ^lQ^mQ^oQ^pQ^rQ^sQ^uQ!#E,$!#Ds$^xQ^zQ^{Q^}Q^~Q_1Q_2Q_4Q_5Q_7Q!#@S$!#@A$_;Q_?Q_@Q_CQ_DQ_GQ_HQ_KQ_LQ_OQ!#;l$!#;O?!2_rE!2rM/!2of,yO3QPw!2q4/r!$Lc0_O2S_TQ!2pv3!2pf-rO!2pE8S_U!2pHIPOf8!2p2,!s2;2!2m~18!2og+!s1'Q0!sX/!s$%f!tG>}!t;2!2o~%!tN8S_VO!2o3YQ!2n;fgO2O3Q!2m{/S_W!$N/C!,ed[!&nK+_XQP]!&g^D!3Rg~!3Rg>!3Q9-B4O2!u,+YQ!2oSF!tAW!3Pp$!3RI+_ZQ!2n_F!2m1r!38<'!2m,0S_[!2m2`!s+$K!s+$!/W`$!2llQ!2lX68O2S_\!2lX-Q1yQ\s!$}0%Q1zf6O2S_]QP!#M\&2Bf:!$zY%!#A'%|!s7$?O!2l2&!7ZE$!se&9!#Lp$!2l+$8QQA!#F{/!s+M!&_d7!s+$!2kj9!2kd0S_^f!3P+,Y!%rQ&__Q!%o_'Y!%o_&_`Q!E^^$j!$'Q'!0V\$!#bD'_aO2fD!s^-!s},!#Rb$W!2lB&X!sn%!#W|$W!2l=%1ip!D3g&Pp!>Jp&`p!1G_%7:OC!y,$!,|4~!,|4~!,|4~!,|4~!,|4VzQ!$0c&!'Eh$!|e$!-|k$_b!3==~!3==~!3==~!3==b!#IkY!1wPE!#Ik~!#Ik~!#IkZ!4ruD!#Ik~!#Ik~!#Ik~!#Ik_!#In4rQ!'7Q$!#I<'s!s+$t!$o%%!#J;1x!s:,!sN+!3=T'Q\h!sQ-zO!';='Q!3sV3_c!#I|7!3:[,!38V2?0f9QQ!#I4>Q!39z,!#Hz+!sf'Q5!39l-O4S_d!#I/D!#Gp[Q;!&f#A9Q8_!&z%%!3nQ%@O2S_eQP?!-sK7!#H'~!#H'7_YQ!35t]_ZQ!35Yc!&iC'!#Lb'_eO!9Dv%!1~d'!#H'~!#H'0!#N>%;!3YO$_fQ!2#[0!#H;2g!#H;p!36/[QBQ1yf:Q20f2Q5_f6!#Dt-!A-~$!#H+'QE!JRm$yQQF!JPw'!3p['f!?wO$3DO2QQGQ!35+%J!35+,!JSB&lO!4~51!#H;~!35#;S_if0Q__Q_!5aI%!0m7$2S_j!#Ga9!#H8,!#Gk^2[!#Gp,!#EN$!-D~~!-D~~!-D~~!-D~~!-D~X_!1&@$S_k!5$s~!5$s~!5$s~!5$s@!'%_/]<QXtQ1[O1S_lO2Q]!#T4%]:Q]!&$H$!1S?I!#k$~!#k$~!#k$~!#k$~!#k$~!#k$~!#k$~!#k$A!#<n<!#H8'I!#H,,IQP|!#G85!#j3L7!#F[,!s2;!3[H87!#GD$4!#G,-!#i~@!t:G!#H;,!#j$E!#D]8PZ!#GUL?4!44^$_m!#GMK!#dcB!46\'StO2S_n!#f?'o!#H,~!#j\F!#H,=;!unn1M!#j?'!sz+!'3sV!#G<$!#I/5mO3S_pO3S_q!t6'Q<O!49Z_!#GT8!#GH0i404__p4pB0140!}iFyf7Q20f1Q5_f2!#GP-r!}e$QCQ!3V,'2Bf!%f6&!#hV'!%dw+!=e/&!'4@+!#Gn+7!#GL+!49a08!$I:0!JrL$!#GYt!#GM0pB1140f!<9//7!'l017!'kI&_s!sJ6!#G~%!#Jj$_Q_`Q_j!#hi@p+07X!$341!s|,!#H&>7:OA!y-$!#Gx~!#Gx~!#Gx~!#Gx~!#GxS!{_$_k!#hm5!#o;'!:Do0O2S_t!|%%R!s\7!$4?/Q_bO!;&`~!;&`~!;&`~!;&`?9tO4QYNQ];Q]<Q_lO3eO;i412HipB014!&3c$!+/T&!ABH%!;qW%Q1[Q\~!$wP/!/hz$7S_ueQ_u!%%R&!sZ$^O!#6N$!+J_$f0!%<X%1Xg03KCS_v!$}^$!$|U%]8O2S_wO2O1g03KcS_x!$xa2O2Q_vQ]!$qF$_yO!:}K,!>sS&!tO&]3!tH-!t]&_O!'wE'XQ_vf0O1Q!sk9g03M4f7!u=-!tW/!0fB$_zQ]2f0!$z<M!7c?%_{!#W/'5e!$z<$=c!#7n-S_|!$z&Jk!|I3}!$tR+]?!$[n1]!#{<3S_~!$tA/]!<-I4`0!$t:/!$z8/!sF$1!$y//!5C'$`!1x?25!=0&5]!$yG'!tc2`3!$y+50!$u~5`!>ag0!$yu/!sF$5!$xuP!3&R'`!>sw$z!s>,!$u@$II!tw17!$xu/!&jb$`8Q8jQ@!>#z&`9!$xC59!uC7:!uC1!5J'2`;Q9R!0+i'`<!sN&V3!$x4:!/iC'`!6>p0!tg'>!$x1+!/l@'`!;5R&!s>+O!$dJ,V;!sj3@Q9ZQ!t-&S`A!$Rd+]!&Lc$kQ5cQ]V!$RG$!$xa%!$RD,`BQ9`!$xy'`C!$RD/]!=W,%]\!$R#0`DQ9f!$xQ'`E!$R#/]!Gz<%]`!$Qb0`FQ9l!$x4'`G!$Qb/!$wQ%!$QM-`HQ9p!$wj'`I!$QM/!$wX&]!:Rg+`J!$vn&!$w[%`KeS`LQ`K!$vn+!$_1'`M!$vn2!0'u3!s<,!$[<$E!6{4-`N!$vn+!$_8'`OQ8jQG!>p@&`P!$vn+!$^f'`Q!$ZX/I!uk$RQI!5J@1`R!$vn+!$^a'`S!$vn5!0'u6`T!$vn+!$^W'`!8rL,MO!sD&!0'f-`V!$vn/!$^x'`WeS`XQ`W!=m=A!$sP-!$Zq'`YeS`ZQ`Y!$sP%!=6&%`[!$sP/!8\A&!0+K'L!$hy&>6!w</\!$sM%!$t>%`]!$hl/^!$3s%^9!$h\0`^!$sM%!$t+%`_!$sM0!<1/%>!<1/1``!$sM%!$t+%`a!$sM2!JbW,!sZ'b!$sM%!$t%%`c!$sM2!$sf$!s0$!s\,d!$sJ+!$t-%`eeS`fQ`e!$sJ/^!$\H%^!1q?&S`gQ:dQ>D!$rz8!$ZS'`!;cq%`h!{5&S`!=C20;w!sG%;!0=m&S`j!$s=@!5@d0`k!$s:2!5@d-^!3^?'S`l!$s'sd!tX1m!$s$2!:$5-!$sQ%!tX$n!$rqC!0Iq/S`o!t5/p!$rn+`o!t-,R!t-,q!$rR~!0#T%`r!$rR/7!|W2!$ry%O!$rR&!$s0%`s!|d/t!$rR%!sC'u!|d1VO2S`v!z5$!8Ct0S`w!$rE%!$s4%`x!|g0^!1w_%^!7>p1`y!$r8%!$r|%`z!$r82:!|g5{!$r5%!$rl%`|!$r52;!|g'7;!s\,}Q^`Q11Q^cQ!$qp-!%4l'`!0&s3=O!$qp6=!#8V+!$mq'!s:,!t>+a!0'&,!$r|'a!0'&0^!}A&^!}A'!sb'2!$q[+!#:F'a3!#8}/^!7?3%^!7?31a4!$qI+!#:,'a5!$qI5@!#8}5a6!$qF+!#:G'a7!$qF5!/~X+!s5'!sk,8Q^q!w1$!>E]'jp!$q7-a!8>]27DO!$pw6D!w11!s:2!t>,!8>{+!$r'+a!8>{0^!8/d%^!9l@1a!8>{+!$qX+a!8>{0^!'j?%^|!w12!8>{+!$qF+a!8>{5!1~W+!w1/!8>{+!$q6+a!8>{5!1~4+!s5+!sk,BQ_3Q11Q_6!w1&!/}$&aC!#D-+_:Q!$oZ/!$p7%aD!vw%!s6+!5Eo-aFQ9`!sA,!:b&0_!25X%_>!#D<0aHQ9f!$p7'aI!#D</_!0I]%_!0I]1aJQ9l!$or'aK!#D</!$o7&aL!vZ0MQ9p!sB,N!#D?/!$n}&aOQ_I!sY,PQ_J!v'$NQ1!5@~t!5?|,PA!#dhF2CSaQ!t=&PBQP!?'5-B!#aI$SaRf!5=i,X!'21&aS!s8,p+02PO!/F`~!/F`~!/F`~!/F`~!/F`\!5=f,RO!#?8-aT!$IP~!$IP~!$IP~!$IPb_{Q!#Z^=_}Q_~Q`0Q`1Q`2Q`3Q`4Q!#WNI`6Q`7Q`8Q`9Q`:Q`;Q`<Q`>Q`?Q`@Q`AQ`BQ`CQ`DQ`EQ`FQ`GQ`HQ`IQ`JQ!#QA$`MQ`NQ`OQ`PQ`QQ`RQ`SQ`TQ`UQ`VQ!#M}F!#Md$`[Q`\Q`]Q`^Q`_Q``Q`aQ`bQ`cQ`dQ!#JX'!#J=-!#Ih$!#IM,!#I&$!#H_`!#H<$!#Gq,!#G>$!#Fzz`rQ`tQ`uQ`wQ`xQ`yQ`zQ`{Q`|Q!#Cr1`~Qa0Qa1Qa2Qa3Qa4Qa5Qa6Qa7Q!#@91a9Qa:Qa;Qa<Qa=Qa>Qa?Qa@QaAQ!#<X1aCQaFQaGQaHQaIQaJQaKQaMQaNQ!#9`H!#9]X!#z{,\l!/|}F>yQ_S!#9Q-!,Q=&7!45i$2OO!/|n~!/|n~!/|n~!/|n~!/|nYRQ!#d1'P!#9$$U!#8~~!#8~~!#8~~!#8~~!#8~;!$[PE!#8~~!#8~~!#8~Z!$[PD!#8~~!#8~~!#8~~!#8~A!/|Ja!$2G?PaQ!6O?NpB!%9\,!/|q$!=7~+Q!$0k$SaV!3SABXO1!#:-0ZO!/}$~!/}$~!/}$~!/}$~!/}$dPO!xf'aTO2SaWO2SaX!$N/~!$N/~!$N/~!$N/A?a!$$v/UH!s3-]3g03NE!&AY%G!sO2fdf4O7!#M&~!#M&~!#M&~!#M&~!#M&~!#M&~!#M&~!#M&|!%5hB!0`90!#M0B1Rf0f0!#q{%!#M,/!<Be~!<Be~!<Be~!<Be~!<Be]!#9u+!#M/+!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+~!#_+{!#M+?!#LbE!5RjYPn!5RP<!#LE/!#_H~!#_H~!#_H~!#_H~!#_H\aX!#LC6!#qe'O2O2!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9V~!#9Vx!$h'>!6/#EPPf6Q?1!6-O1!6,e&PQ!6-r-!$qo,!$r<&6Q!6,m$SaY!#`tB!$m-LO!%XG+aZ!$n,B!$p=D!$r]:<Q!6+xF!6'^D!6&Gg!,Oc'Sa[!#d<H!%Y-%!6&6'@O3Sa\!sl+]!$oMn!%7iLQD!$DJ$f4O2Sa^!$6O%<Pf2O2Sa_f8O2QPeQPgQ_]!#s8&!#ef$hO2Sa`O2Sa!3Qx/!s+>!$n<G!6${<X!%Wu&abQ!%Wu'X!%Wu&acQaS!s;-!sZ,!#Al'!$:L%!#g=$7W!$4a0N!$mb0[p!@sl%79!6${~!6${~!6${~!6${~!6${]zQ!#gP$d!#B0~!#B0~!#B0~!#B0;O9O9!$k1%]!~e$eQWcQ]3!#z~~!#z~~!#z~~!#z~~!#z~~!#z~~!#z~~!#z~]!%'J<!%629_T!%62,!,hI1!%W/&\hO3Saf!'Gb+!%6\+!%6^,!#B<D!#A_f!15f-!#B%PYQ!6G{]P\QPZ!sdE!#AN,!so:a]!#Ah@a\!0^^1!#AYvSag!#AS>!#AI$a_Q1Rf2!IkX,Pd!%rS$yQPff;!%R>$1yQaaQ20Qa`!0`%%!#AOvSahf0QabQac!#@}x!vg%!#@}~!#@}~!#@}~!#@}~!#@}SyQad!z'$W!z'&!#A&~!#A&~!#A&~!#A&<2O6!#A&&1O2SaiQWc!$%6,!#A1~!#A1~!#A1~!#A1~!#A1~!#A1~!#A1~!#A1b!#A4?!#@h'uQ!-%}'!%P85!#@Xf!6a{~!%M^'!#[c~!#[cL!%K\5n!%meS!#ApD!&TPH!#Ap9!#\MrSaj!#\PA!6_%-5!2so%!#\C$!$C&$5Q_\!%lc&P!$~i+!+68+!#B+O!#\[[Sak!#B8'!#\:9!#w2,!#B;0!$D`/!#B;:2Z!#B@$!#?R$!#B@~!#B@~!#B@~!#B@~!#B@VUQ20!#wd,!#BG~!#BG~!#BG~!#BGGUQ1Hf7Qai!%GH-QaeO1Q_xQ_zQ_vQ]!'Sz'!5z7,!2[?&ORSal!'H28!AYN+Samp!'K7'QW!ARk&UIO2SanQ\zQ]5p!'K:M!/ex$!'HM/!:FB$aoQ\uQ_wf8!3>4'!0%1@!0ShI!0gU9!0gAPQp!0gAT!'L2+!va/p!'Ku0QWkQanQ!us'p+!2Ye9!w/U!'Je2!'J`$G!'J`%FQ2jf8!,b1/Pb!tz~!tzQp!xk+f8Q_yf0f7OUQShQ!zn;!LP'/!/0|&!11_&QT4O2Q\}Q\zp!y?N!-{9%!zh/!<:]$!'P4:!2<?3f9f0OG!0'PB!s/~!s/'!0eU8!vh8U!vh0!-_<$f>f=f<QX:!'SQ-61!'SQ5!'J4%apf;f:f9!1%r&QX3QW|p!/ybI!05@&!zp%XQWlQ\yO1Saqp+06W!/DAJKQ1;QapO2SarQ1JQar!%Wb/!%]h12!x'3O2Sas!'n~'fIf!/CE-!s5-p!#70%0!t/$!#70-sO1Satg03R2SauQ1!'W=$=Q2A!tW&\uO2SavQ1SQ24O1SawO2SaxO2SayQatO3!#7_0!tf'!#3g%2i422t6pB0142O2i432t5!s4$3O2i442t!%j]$4O2i452t3!s4$5O2i462a7!s4$6O2i472a!sl%7O2i482a!sl%8O2i492a!sl%9O2i4:2a!sl%:!tT%!1$l-i4;2t!s4$4;O2i4<2t1!s4$<O2i4=2t0!s4$=!']m/!xxA!'Zu2p!#8?L5g!']m%!2ik+!Fm@$6K!#8A-!/UE'!'b;&!#8A1e!#8A,!0e#%`!s,%!2jp,!-[z,!14Zn!~IgB!~I,!07a-!~/'6QX7!}u0!,JU$az!}u3!07IN!}u1ZQ!}m%Y!}mQzO2Sa{!}m${!}m?4!}m7|!}m,K!}m1K!}m7{!}m1|O1Sa}Q!}h%ayQa}!}?C!}9'!}3'!},'!}#'!|y'!|s'!|m'!|g'!|a;!|['!|U'!yl~!ylPC!#97>!CRK/!,w|&?!z-%A!#97/4!#976!FG2$a~!z@3:QX!x_$!/qxAp+06G!z@1[!z@&Z!z@Q~O2Sb0Q1JQb0!z@?5!z@6b1!z@,L!z@1L!z@6b0!z@0b1O1Sb2!z@,b2!z@~!z@N!#7a/!wOA!0^/Fp!#7u85!F~X%!'|A,!Fki$6!,vI-!/Jp+!#EV%!#7a2i!#7a,!0bV%!Aw/%!'sS,!#7a,6!#7a~!#7a>!0cM8\yQ!05m-fA!|P%=QX>!|>0!%>V$b3!|>3!05UN!|>1]!|>&\!|>Pb3O2Sb4!|>$4!|>?7!|>75!|>,!1D30fN!|>74!|>15O1Sb6!|>-6!|>~!|>H!y[~!y[G!'v>?!FDU/!-0T%fBf>f<QXH!#7G/7!#7G6!%pA$b7!z/3AQX6p+!/x4H!z/1^!z/&]!z/Q7O2Sb8!z/$8!z/?8!z/79!z/,!1B]0fO!z/78!z/19O1Sb:!z/-:!z/~!z/F!#7?/!/u,@!#N5<p!#7SB5!F|_%!#UG,!Fj~$6!F|_-!-y~+!'zY%!#7?2m!#7?,!0_{%!1'K$!#VL-!#7?,:!#7?~!#7?5!0`r8\yQ!03y-!/of$QXDQXE!|,0!,a}$b;!|,3!03aN!|,1`!|,&_!|,Q;O2Sb<!|,$<!|,?:!|,7=!|,,!1@[0fQ!|,7<!|,1=O1Sb>!|,->!|,~!|,@!yJ~!yJ>I!#6}>!I2g/!-78%!/o$$QXO!#6}/:!#6}6!'y_$b?!yv3HQX=p!/vbI!yv1a!yv&`!yvQ?O2Sb@!yv$@!yv?;!yv7A!yv,!1>{0fR!yv7@!yv1AO1SbB!yv-B!yv~!yv>!#6u/!/il@!#S?Fp!#719!F{R%!+9l+6!Fjp$6!F{R-!-G5,!#e%$!#6u1!0h\$!#6u%!0]2$5l!zB%!+3,-!#6u+>!#6u~!#6u+!0^%8\yQ!02,-!/nJ$QXKQXL!{t0!@:j$bC!{t3!01mN!{t1c!{t&b!{tQCO2SbD!{t$D!{t?=!{t7E!{t,!1<|0fT!{t7D!{t1EO1SbF!{t-F!{t~!{t8!y9~!y95L!#6[>!L_j/!-M-%!0-'$QXW!#6[/=!#6[6!,n@$bGf<!ye1OQX!}J$!/u5F!ye1d!ye&c!yeQGO2SbH!ye$H!ye?>!ye7I!ye,!1;D0fU!ye7H!ye1IO1SbJ!ye-J!ye~!ye6!#6S/!/@6@!#K1Fp!#6g9!Fzz%!#t-,!Fk?$6!Fzz-!-L|,!#h$$!#6S25!#6S+!0ZA&0!s,%!#u3,!#6S,B!#6S~1!0[88\yQ!009-!0@p$QXRQXS!{c0!,se$bKf>!{c1!0/yN!{c1f!{c&e!{cQKO2SbL!{c$L!{c?@!{c7M!{c,!19-0fW!{c7L!{c1MO1SbN!{c-N!{c~!{c0!y$~!y$+O!#69>!C_|/!/g6%!0+4$!sS%!w8%2Sb!#E{0@!#6F6!,w^$bPf?f;!ya/WQX!}L$!0+dF!ya1g!ya&f!yaQPO2SbQ!ya$Q!ya?A!ya7R!ya,!17h0fX!ya7Q!ya1RO1SbS!ya-S!ya~!ya-!#6>/!/}e@!0B3Kp!#6R4!F{4%!$%p,!FlP$6!F{4-!/mh,!#f]$!#6>29!#6>,!0W]%4!s,%!#wu,!#6>,F!#6>v!0XT8!|38f!|30!/i+$!0?%$!|3,BO2SbT!|30B!|37A!|3%U!0?c%!|3+RQX!w<$!wx7!|=3!|31i!|3&h!|3QUO2SbV!|3$V!|3?C!|37W!|3,!1600fZ!|37V!|31WO1SbX!|3-X!|3~!|3$!yP~R!yP?!F[k/!/o[%!0Vm$!yP,CO2SbY!yP0C!yP7B!yP%Z!0WO%!yP'bOQX!-c-$p!yUE!yP1j!yP&i!yPQZO2Sb[!yP$[!yP?D!yP7\!yP,!14W0f[!yP7[!yP1\O1Sb]!yP-]!yP~149!#6U/!#5,+!0'^6!0JZZp+06!F|\%!$-[,!Fnw$6!F|\-!/v2,!+c6%!#6U1=!#6U,!0UZ%8!s,%!#vi,!#6U,J!#6Um!{z1T!{z?!Lx3/!/c?%!0Uu$!{z,EO2Sb^!{z0E!{z7D!{z%_!0VW'!{z&TQX!wG$!0:<F!{z1l!{z&k!{zQ_O2Sb`!{z$`!{z0Pk!{^%a!{^,!12[0f]!{^7`!{^1aO1Sbb!{^-b!{^{!x{uU!x{?!I7;/!/iA%!0TN$!x{,FO2Sbc!x{0F!x{7!>;v$bd!0U0'!x{&YQb!}:$!0@>F!x{1m!x{&l!x{QdO2Sbe!x{$e!#5w>G!#5w6f!y?,!11&0f^!y?7e!y?1fO1Sbg!y?-g!y?y!#5o/!02t@!#:6Fp!#6'9!F~E%!$+i,!Fqg$6!F~E-!/om,!$Q#%!#5o1A!#5o,!0S1%<!s,%!#uA,!#5o,N!#5od!{i1W!{i?l!{i0!//A%SfOf!1{-+6HO2Sbh!{i0H!{i7!<Ph$bi!1$q,!{i$!0^Z,D!t6%!#:k@!#uE%!{s0o!{s&n!{sQiO2Sbj!{s$j!{s?I!{s7k!{s,!1/T0f`!{s7j!{s1kO1Sbl!{s-l!{ss!y8lX!y8?!M,z/!/5X%fTfPf!1y-+6IO2Sbm!y80I!y87H!y8%n!0kS,!y8$cQb!xm$!0EXF!y-070!y-&o!y-QnO2Sbo!y-$o!y-?J!y-7p!y-,!1,{0fa!y-7o!y-1pO1Sbq!y--q!y-q!#5s/!#4K+!0:\6!0SOYVp!$Vd$!sQ$!#s:+!Fuj$6!G%9-!/<%,!$_'%!#5s1E!#5s,!0SM%!?%`$!1X{/!#5s+R!#5s[!{X1Z!{X?!FmF/!u9&!0-12KO2Sbr!{X0K!{X7!Fs[$bs!0}{/5Qb!M7>+6G!t6%!0NFF!{b12!{b%71!{bQsO2Sbt!{b$t!{b?L!{b7u!{b,!1+M0fc!{b7t!{b1uO1Sbv!{b-v!{bk!y#c[!y#>70!y#0!xF$nfWfSf!1tX,LO2Sbw!y#0L!y#7!Fw@$bx!1=`/5QbmQb!}Y$!0LSF!xu13!xu&2!xuQxO2Sby!xu$y!xu?M!xu7z!xu,!1&t0fd!xu7y!xu1zO1Sb{!xu-{!xui!#5Q/!03y@!0XDY!&}v&!s=$!#r8+!Fz:$6!G+r-!/Dr+!#cH%!#5Q2I!#5Q,!0XB%!#AT%!#s=,!#5Q,V!#5QR!{G1]!{G?2!{G/!/Fw%!/LE%!{G+NO2Sb!28&/6N!{G7!9>l$b}!0{,1!#6'&!v&$!u^%!0U0F!{Q15!{Q&4!{QQ}O2Sb~!{Q$~!{Q?O!{Q6c0!{Q,!1%F0ff!{Q7~!{Q0c0O1Sc1!{Q,c1!{Qc!xnZ^!xn?3!xn0!xs%!0BE$!w{,OO2Sc2!xn0O!xn7!F~9$c3!1:70QbwQbrp+!0ZsH!xd16!xd&5!xdPc3O2Sc4Q1JQc!$OD?P!xd7!$OD,g!xd1g!xd6c!$OD0c5O1Sc!$OD,c!$ODa!0K3/!}Z-p!/WI4!v}Gp!#5C9!G0x%!#q%,!G#B$7!G0x-!/S7+!#az%!#5/2M!#5/,!0^p%H!s,%!1Fs-!#5/+Z!#5/I!{61`!{6?5!{60!/U-$f\fXf!1mo,QO2Sc7!{60Q!{67!&]&$c8!18S0Q!#5a&!uh%!uU$!0FT<p!#qp+!{@08!{@&7!{@Q8O2Sc9!{@$9!{@0aW!z|%:!z|,i!z|1i!z|79!z|1:O1Sc;!z|-;!z|[!xAQa!xA?!I@e/!/ZN%!/_b$!wN,RO2Sc<!xA0R!xA7!>sF$c=!16J0Qc2Qb|p+!0a4H!1~J&!x7%9!x7&8!x7Q=O2Sc>!x7$>!x70!'V[$Sc?!x7,j!x71j!x77>!x71?O1Sc@!x7-@!x7Y!#4,/!~]+!/^n6!0dlZbp+06!G4~%!#nY,!G+J$7!G4~-!/`R+!#`8%!#4,2Q!#4,,!}O&L!s,%!#o^,!#4,,^!#4,@!za1c!za?!7yy/!/b;%f_f[fWQ!0]3&!zT&T!zT7!=/2$cA!14:0Qc!0Xo,P!u?%!0STF!1{[&!z^%;!z^&:!z^QAO2ScB!z^$B!#<1>U!#<16C!zz,l!zz1l!zz7B!zz1CO1ScD!zz-D!zzS!x?Hd!x??9!x?08!xD$f`f\fXQXk!x?0U!x?7!<?{$cE!#^l$!#92&Qc<Qc7p+!0XhH!1xk&!x5%<!x5&;!x5QEO2ScF!x5$F!x5?V!x57G!x5,m!x51m!x57F!x51GO1ScH!x5-H!x5Q!#4%/!/l,@!#AI;!#4=E!G:&%!#lk,!G2H$7!G:&-!/s_+!#^F%!#4%2U!#4%,!0ko%!}h&!#mp,!#4%,b!#4%7!z_1f!$AI,!0_u,!0d7$!0_l$!z30!G7^$cI!#]G$!#HQ&!0`#P!1ub&!z3%>!z3&=!z3QIO2ScJ!z3$J!z3?X!z37K!z3,o!z31o!z37J!z31KO1ScL!z3-L!z3K!wP?g!wP-hp!/sY'fcf_f[QXiQXj!wP0W!wP%M!#[p$!#7x&Q!0hwO!1rF&!wP%?!wP&>!wPQMO2ScN!wP$N!wP?Y!wP7O!wP,p!wP1p!wP7N!wP1OO1ScP!wP-P!wPI!~U0!0k/~!0jsPQ!vE+!~D&!0jsFf!~D/!yi1i!#9t5Yg!#9j,!ul%!0#N$!#>E+ZO2ScQ!#9w/Z!#9w6!,K<$cR!0ke&!#Fj$QX!8B&+!0rl%!v^H!1oe&!zJ%A!zJ&@!zJQRO2ScS!zJ$S!zJ?[!zJ7T!zJ,r!zJ1r!zJ7S!zJ1TO1ScU!zJ-U!zJC!wx6j!wx,!00--!0tH$QZ=QZ!%$z0!5''$cV!0tc&!$R%&!0/xN!1lI&!w?%B!w?&A!w?QVO2ScW!w?$W!w??\!w?7X!w?,s!w?1s!w?7W!w?1XO1ScY!w?-Y!w?A!~[0!0-r;!06#e!05k&!~[-!08?=!~[$!08?O!1&q'!yX/l!#EH>!-1Q/!uh&fhfdf!1Wc,]O2Sc!GR-&ZD!~R2!<w=$c[!#X=$!#EO&Qc!#fH,Y!#Kg-!vPA!1ih&!z9%D!z9&C!z9Q[O2Sc\!z9$\!z9?^!z97]!z9,u!z91u!z97\!z91]O1Sc^!z9-^!z9;!wg,m!wg?!-+O/!zV&!07o$!v~,^O!#dU0^!#7B6!<05$c_!0|'+fIfEQZ=QcQp!{;J!#j{&!wd%E!wd&DQ!1f@I!wd%_O2Sc`!wd$`!wd?_!wd7!$>W,v!1eD/!s5,XU!wd&1!t/$!wd/aO1Sc!$>W,c!$>W9!~o0!}X+!07W7!0=M]6!-+E%!#d?,!-+E$7!-+E-7Jp+07Ip!#W`'!#3$2a!#3$,!%^j$6!-'}$!#eD-!#3$,nO3f!1ch&o!z9?!D=O/!un&fkfgf!E0;+6`!z92`!z97_O1O2!#W?$!#Ep&Qc!2/1,!t}%!vZH!#z`&!z@%G!z@&FQ!1cgI!z+/!ti$!04{&cc!zO$c!zO?b!zO7!6@n,y!1bz/!s5,XY!zO&4!t/$!zO/dO1Sce!zO-e!zO:!uEJ!-+N&cf!uE$f!uE?c!uE7g!uE,z!1`Y/!s5,X[!uE&5!t/$!uE/gO1Sch!uE-h!uE7!|l0!{D+!0<f+!}$-!#<v;!}$E6!%WD%!#`~,!%WD$7!%WD-7Np+07Mp!#TK'!|l3!%WD,6!%WD$6!%WD$!#b'-!|l-r!|l$!wrG!G&E&ci!wr$i!wr?e!wr5!wo,|!1^V/f}!1^S&X\!wo&8!tL6!'wF%!x-0!tO>f!tO61Scj!xZ-j!xZ8!te+~!1]X&X]!te&9!te6e!teQg!te9k!te-k!te5!z?0!xo+7L!y3$p!zS0!#8F;!zSE6!%Mz%!#[<,!%Mz$7!0EE/Rp+07!z%$!#P5$!z?3!%Mz,6!3UL%!%Mz$!1D+/!z?,v!z?%o!':=$1A!1\`&X^!w=&<!w=6h!w=Qj!w=9!$Dk,c!$Dk5!tT$_!tT&=!tT6i!tTQk!tT9m!tT-m!tT3!xi0!wA+7P!w]$p!x}0!#4C;!x}E6!%CL%!#UP,!%CL$7!%CL-7Vp+07Up!#JC'!xi3!%CL,6!%CL$6!3Gq%!#VU,!xi-z!xi$X`!w%&@!w%6l!w%Qn!w%9n!w%-n!w%4!1M|-!#??7!L1>/!wG&fyfu!O<-&!tH%!#??0n!#??6!+AM$co!0X&0!sk,k!sV'!vH%!t=$!x@G!#GD&!#?L$U!#?L%TQ2jf!5`c,!1Mk2!x=+7Tp+07Sp!yy0!#3i;!t_F!%:<%!#PZ+7!%:<$7!%:<-7Zp+07Yp!#E9'!ye27!%:<,6!2pH%!%:<$!#Q_-!ye-0O3i4>3ms!%nN$>!:mb&!yE$coO2Q11!#;04f!@l-%!yl=!03s$!#?`2!$Kk+p+01HfBO!-Nv%!1oC'mO1!&F''!s3$8vQavQawO2Sc!+Cg&a!52m%1z!s?$!s1'xO2Sc!-ph/Scs!+K'L!529%!st%p!$'w%!-F>'`!=JT1!+K,I7!%C=1!-F'4!+/:$!sH'Sc!BOa:7!%;9/Scu!|j$!t`/!-E}67!%50/Scv!7@q9!tb%!t@%cvO2Scw!t+-!7E/1!/|d$!+Kn1!/zk$Q!+Kn3!/ys$!ty?!sL$@!7E>A!sx/@!uB%x!tp2!&KDF!+Kw&!+/E'!&rW&!s;'O!5Wf5!,y:,!u<1!+L0+!/kA$!-E|17!=:E97H!v1C!sL$I!v1I!sR'O2Scy!v13R!5-r&!sZ&WN!+Lb-W!5`51!+LE'!+/j,!v=%j!uE,!v=+_6!sd29Z!5-I&!+/4+W!/mp$kQ5cQW]O2QW[!,Pz,9`!5-6&!+-p/W!79n%W_!+-p/Q9f!+0@&!+-j/a!@'i%a!@'i0Q9l!+/y&!+-1+_!?m{-Q9p!+/f&!sH-BQ_!;ZT'!+GC%!+/V&czeQczQT^QT`QTaQTdQTeQTgQThQTjQTkQTm!+H[-!,v=+c{eQc{!+:h+T!w#'!+:e1UO!+:e6!Bn>+!zS,!s:,!vm/!sB1!-,N8!AU5'c!-$J%c!-$J0!+:n+!sP'!-,H8!AW+'c!:Qn%c}!wG4!sP1!+:w5X!sk+~!w`2!sF1!+:t5Y!sa'd0!s8,!x$2!sP31eQd1!+Bi%!7BP$!+Bf/!/rs$!+Bf,\!+Bf0!s5'!w9-!s=,!-615!Cwr%d!sh$0Qd!7V^0!+Bd%!sK%!-6$5!Cwa%d3!v}%d3!v}3!sK,!+Bh2!5kh%d4!vs1!sA,!+Be2!CwJ%d5!s3$!vd1!sF/6eQd6Q9Z!#=,'d7Q!64M'a!@>H$Sd8O!4Kn&a!C]6&awQ5b!s\,9O2Qax!+:b,d:Q9`!sF,;!#66%!s4%<Q1yQcrQ20Qax!s:$O2Sd=!sa'>Q9f!sa,?!sM$!8_z$!vq&aw!t;$Q1RQax!vd0Sd@Q9l!sc,AQd8!u1&d!>8~/dBQ9p!sN,C!sN,axQa!70h'SdD!z9&!sQ+EeSdFQdEf4!Cww/!u<%Qd<eSdGO1SdHQd=f;!CZs$d!8oI27!;_b%d!8oI%d!Bd_'!+PP2!{X$!9&['d!;gg%dK!~B&fI!/<%$dLQ!+Q/37!?1/'d!;gk%d!;gk&fP!C]o$dN!s]1!-+W&!9$n&!#6#$d!5A~%d!5A~&f5Q8qQ8pfW!AG8/dP!+Q[77!7I-/fX!u$&QQ!#<L-o!#<L88!&;B$d!+O7'f8!tI&]!tI1SQ:|f^!t%&TQ9Af;!sO&b!sO1UQ:yfc!sO&VQ9Gf>!sO&g!sO1WQ;0fh!sO&XQ9;fA!sO&l!sO1Y!+Ro78;!ul0m!so&Z!ul'!sJ,Q!#BE38!%Sz$d!?xm'fD!tI&q!tI1\!+S;:8!#DY0d]!tY-r!tY&!8qJ&d]!#E|98?!sk1_O2Sd`!tb+G!tb&v!tb1aQ;?fw!t2&bQ8{fJ!sO&{!sO1cQA4f|!sO&dQ?hfM!sO%p+01B!sR1eQ=!OFj$!sU&fQ<ZfP!sU,G!sU1g!8rB%H!sU&hQ<TfS!sU,L!sU1i!8rV%M!sU&jQ8nQd7Qd:Qd;Qd>Qd?Qd@QdAQdBQdCQdDQd9!#33%1!#9w%8T!#9w38U!#9w18U!#9w/!s5+!#9w0!s=&!#9w48!<2s%d!-DP%dk!#9w5!sK&!#9w48!AOg%d!#D8%dl!#9w5!sK&!#9w18!AO^%dm!#9w3!sA&!#9w18!7Yh%dn!s3$!sY+!st%!sC'o!sV,!9=k%dpQ!+Ux,8ZO!#B678[O!#B658!7B<&!#B6,!s:-!#B63!sB+!#B678!7BN'd!8sl%d!8sl0!#B6'!sP+!#B678!7B`'d!;/B%dr!#B68!sP+!#B648^!sk+s!#B66!sF+!#B648!@aW'dt!s8,!wW-!sM4u!se0!?bS'dvQ!+VP,8a!wa5!s>$bO!+VM58b!wa1!s:2!wa0!sB0!-H=78!0|T'd!+d^%dw!wa5!sP0!-H778!0|o'd!#?4%dx!wa5!sP0!+V_48!0{&'dy!wa3!sF0!+V\48!=u^'dz!s8,!wa0!sM2{!se0!;@5'd!=]F'!#=V%8!9At&!#N~1!sF+!;=A'd}!#O8+5bQd}!#=x%Q2A!s3,!wf/!s;&!-Gn:8!9@h'd!5}u%e!97P%e0!#Oe3!sI&!-Gh:8!6,p'e!C>U%e2!wn%e2!wn4!sI&!-Gb78n!so+!+y,%e!#Gp1Q!s?&!-G\78!;w`'e5!se&6Qe5!wo/!s?+7!sb29!:~O'e!AzB$Se!C^r$!&uf8fUQdGO1Se:!v|+f!7mn$fP!#GO&e;QajQakf!'JQ+97!'JQ%Q!'JN&!s8$3!vM&21!s8+4!9hJ&!sY%!sc+!sI,!yr$9!DqO$9!,-t%!s5&!G?Q$np!G+y%!%HY$>p+!F`?$8X!&mF/!&kr$!&lJ$Li4?3H45pB214?i4@3H50!s3$@i4A2r3!s2$Ai4B2q!s2%Bi4C3H5!s3%Ci4D3H52!s3$Di4E3H51!s3$E!sk'F3H49!s3$!&m^$!&nT%i4G3H48!s?$Gi4H3H47!s3$Hi4I3H46!s3$I!tf%pB213!&n]$!&ni,!7KF;!&oA$!&ni-!&oM$!&oA:!&ni-!/i<'!&oA6!&ni~!&ni~!&niD!s+$D!#3?+!ys$7!>-G+!s5'!&n~/!&rG$!&r;?!&oJ~!&oJ~!&oJ~!&oJ6i4J!AVr%!{y%JO2O6!$%26o!#kx&1J!s3/!#s~<!//g/!s$+!#m5+GfA!/<7$!$&87!E-k&1!,9a&Cf0!#uHI!#p3$!tH,Se!0`q$e=O1Se!&6-,e!&6-3!#nl%1!tS,!#nl+nO1QcqQ!#n1O!+x[$!{A%p!$mg%8xQ`v!#8v$!#8|%!#n%@ct!#hG-cu!#NX'!#l1/0!#m7:!#No0e?!#hAEe?O2Se!,M1-!#m72!819%!#m70!Drt-!#l'/0!#m$7A!#m$M!%g&$eA!ta2!#m$O!+t;&!#3o/!Dnf9!+sH'!u<3!#m$,GO!#m$5H!uz/y!uz?!sU$J!#lqM!%=+$eB!uz3R!5sk&!sZ&WRO!#lq-!<Z[1!#lq+H!v-2j!u6,!#lq+9!sd29Z!#l?+!#lq'!C4`0!+uJ&eCO2QW_!#l|1^!#DZ4a!?:P%aE!#D=3!#lM'!+th-!Az0%_>!#Cx3!#lZ35b!#lI&!#Cc1!s<'!#m++FQ_!9Pl'!#m+&!+u%%eDeQe!B;X+!-g?'!+{~2PO!+{~6!-fs&O2QTb!#LH5!sG+!#LH/T!<_f%Tf!zF0!+{f+!-f{&!-mG8!,3#'e!#pJ%eE!#L68!sP+!#KS+Tn!#K|6!#oQ'!sO-!F_p%7T!#k]4!s>'!tT&FeQeF!#p++U!v`5!s>$VO!#p+6V!v`,c|!#ou6V!v`7c!9E<%c}!v`5!s\$W!v`;!sD$!#nv'e!1wc%eG!#TS8!#o$5!u0+!#nV&!#TP6!sC,!#o`4!#X4&SeH!s8,!w%3!sP2IeQeI!#o`%\!#\g37!Dh>27!Dh>'d!#oV4]!#\]4d3!#S_%3!#\P5!#nc'!#oI3!#nf%e!>C9%eJ!#\P5!#np3!to%!DgW3!#oF%`!#\M67!C\u%eK!s3$!vJ1!sF/LeQeL!#`XBFQdEQdHQd=Q!#ko4!<Kt%e!#j`%e!=H8&!#ko8!#k8'e!9[{%e!9[{'eOQ!#kk7!?#B'e!8>?%e!8>?&Q!#kd:!#Rv&!#4_%!/-F%e!8Ce&!#kd$!#kS-d!//$'Q!#k=0!#j}$Q!#k=41!#9v$!#k=1dSQ:|Q!#j},dUQ:yQ!#je,dWQ;0Q!#jM,!#j<-!#iF%!tU$!#i~0<O!#i~8!1'X$e!@?<'!#i~$!#im-!#h^%!sz$!#iG'_!ss3!#iG&!&54/SeTO2Se!;Xf'!#iG$daQ;?Q!#i/,dcQA4Q!#ho,deQ=wQ!#hQ,dgQ=yQ!#h3,diQ;BQ!#gmXU!~+48!B8F28!B8F'dk!#gc3V!~+6l!~+&l!~+6!#fp'!#gV3!#fs%e!6QC%eV!#gV6!#f}2do!#gI4!8AP2d!s<$!63z'!uK&!#g%%eW!~E+8!8A<%eXQ!#g<-[!#9F88\!#9F6!#et'O2Qdq!#g,6\!#9F6d!8+\%dr!#9F8!#f'+!#fs7!#f-'e!,At%eY!#fs9!#f84du!#fa7_!sO5!#Fk%8`!#fO6!#f7'eZ!#9d-!#f7'Se[Q!#fO-b!vt5!s>$cO!#fO6!?RX+Qdw!#f@6c!vt8x!vt&x!vt5!s\$d!vt;!sD$!#eA'e!#^%%e\!#f-9!#eK4d{!#et7f!sO5!FaZ%8g!#eb6!#eJ'e!6;`'!s>$!#}8'e^!vt&!#dW'!#G`&d~!#eA0!B__&Qe0!#e91~!#G]4e2!#83%2!#G]3!#d$'!#dt0!#cq'_!vJ&_!#db4!#c{2e7!#dE25!sH39Qe8!v5/!#c]'!?~4291!v1+!<V+%ebQ!+Jm=e:Q!#c`68!#c`38!#c`38!#c`08!#c`'8!#c`'8O!#c`&!ESc$9!+fB%!s5&!#c[+40p!&+;&?p!G4N%8Y!#c`<p!#aq'4!sD$4A!s+$B!s+$C!s+$Dp!#c1,p!#c&3!s8$G!s+$!s8$!#bm~!#bm~!#bm~!#bm~!#bm2!=vF+!s5'!#bm~!#bm~!#bm~!#bmfp!#bb+!#a,$!<<u%!$W+$!$h6-pO1Sec!#`[,c!$W'4JQ11Qe=Q!$QZ6!x:&!=%-&!s3'f0!#c'/JfDO!$Q:&1Qe<QWcQe<!#a>S!,Yx$!yj%!s6$!#a>$^!DC?%!#6:%!#a>Au!#a>/v!#FO'e!--C1!#a>8!#Ff1d!#a>FdO2See!t+-!#a>2?!#a>6@!#I0,!#`A/0!#a>7B!#a>M!&Bp$ef!ta2!#a>O!$Nk&!~@0E!#a>9!$LV&!u<3!#a>,H!#a>6!<zN-!#`A/0!#a>7K!#a>M!%qC$eg!uz3R!$Ms'!sZ%WVO!#a>,e!/tf1!#a>+I!v-2j!u6,!v-0jp!6V%,!ss2!'ql@!#_4%!,Tx%eheQeh!#_4+!#^='!#_41QO!#_46!#^5&O2QTf!#_46!#^V'!#E<-e!#bA%eE!#E<8!#^D+!#E<-T!v4&Tl!#^z9!#^Q4!tv+!$N~'!#_16T!s^4!w#+!#^X&Sei!s8,O!#Wt/!sP4jeQej!#_C+V!vo5!s>$WO!#_C6W!vo,c}!#_C6W!vo8GO2Sek!vr$G!vr5!s_$X!vr7d!/Q7%d0!#_49Y!vr8!sA$Z!vr:!sC1!#_44!#P+&Sel!s8,!vr3!sP2meQem!#_4%]!#T-37^!#_42^!#T-'3!#_43^!#T-4e!$Ht%eJ!#T-5!#^N'!#T-,d!6k$%d5!#_#6!#^Q2!tb%!#^1$!#_#4a!sT2!#]m$!ASv%en!s3$!v=1!sF/oeQeo!#_#_!<2,%e!?fn%ep!vZ'!#_#7!#^L+!$;|%e!$;|&!#^|8!$47'e!#T_%e!#T_&!#^|;!$2'&!#4O%!6t@%es!#^|;e!#^|;1!#^|9!'T`$e!><3'!#^|g!#^D%!#^|5=!#^|9!&n;$e!<N2'!#^|4e!:;s'!#^|+e!:;i:8!&fO/SevO2Se!#z5'!#^|~!#^|L!8y&48!8y&28!8y&'dl!#^|3!8y&5e!8ul%eV!}t68!8y&5d!/da%dn!#^o6!#^K2eW!#^o4!8xu2eXp+08!8xu+!u>%!#^\&x!~5+8!8xe%eyQ!#^o-\!#8r8!#]Z$!#^o3]!#8r+dr!#^o6]!#8r7!70U%eY!#8o8!#^#+!#8o/!8d7%dt!#^]9!#^44eZ!#^]7`!sO5!Gu+%8a!#^]6!#^E+z!#95-!#^E'Se{Q!#^]-c!vb5!s>$!C0B3!s<,!vb&x!#^]6d!vb8!-6h%e\!vb5!s\$e!vb8!:UM%dz!#^K9!#]z4e]!#^K7g!sO5!IL'%8h!#^K6!#^3+!=3d/8!#ol+!7%<&!#]i'!#^K&e1!#^K/!#]Z%O2Qe!$D^1!#]t'!#^K-!#lN%e!$m$4!#]i'!#^K,e!BE_%e6!#^@4!#]v3`!#^@28!sH3bQea!v&/!#]u'~Q!#^@12!u~'!E=K%Sf1Q!#^@DgQah!#^@-9!#^@39O!D0a-!sG%!sQ+!{,$!$Bh,!DqN$9!FII%99!#^-$o!#^%&41p!&cH&@p+08Z!+LE/!#^%~!#^%~!#^%~!#^%~!#^%~!#^%0!$;K0!%7F1S!86+%Qf2!#^:~!#^:~!#^:~!#^:q!$Av:!5;x-!s3$e<!#]E/IfC!$AJ8!xJ1!'|31S!Irk$Q!$Ab'!>M_%!$A?$!#_[+f0O!&=l,!s6%!$A8;f3QWcQf3!#^jS!-9&$!zS%p!&$0%!%05'^!$:,2!#^rAv!#Z9-e!-S}+!#]l/0!#^r:!#F\0f4!#ZBEf4O!#Xk-!#^o2@!#^o6A!#[s-f!tg?!sU$C!#^oM!9Ka2!#^lS!$@W&!#3'&!s;'!#[d-TZ!u&3!#^],I!#^]6J!uh/g!uh?!sU$L!#^]ML!uh7R!$?\'!sW%WZO!#^Z,aD!tP3!#^Z&J!ut2j!u3,!#^Z4!74v&!ss2!-zh@!#^Z%!/{f%f5eQf5!#^Z+!#]c'!#^Z1RO!#E9,TiO2QeE!#^K6!#]m'!$>Y/l!wB%Tl!#E&8!#]m+!#^K/!@5g%To!#^K9!#]k4!#^K'!#]A'f6!#^N7U!sa4!vs+!%,b'f7!s8,O!#WC/!sP48eQf!F%'+!%,3,!#^N0X!vc/c~O2QeG!#^?6X!vc7d!$bb%d0!vc5!s\$Y!vc7eH!#EN%H!#^<9Z!vc8!sA$!#]2'f9!#^?7[!vc8!sA$!$n7'f:!s8,!vc3!sP2;eQf;!#^?%^!#SI37_!#SI+d4O2QeJ!#^53_!#S?4d!1b/$Qd5!#S?5!#]\'!#S?,e!<p5%eK!#^56!#]_2!#^5$!#]?%f<!#^84b!sW2!#\~$!A6L%f=!s3$!v61!sF/>eQf>!#^8_!$v\$S!1]n%Qf!E5S&!#^88!#]`'!8C$%Q!E`+'!#^88!$jG'!1]N%QfA!sV+!#^89!$hV&!#4,%B!s^&B!#^8<!@Ge'!#^822!#^89!7oU/!#^5hu!tR,!#^50!%DR98!%DR/!#^25!@HU'!#^2,v!sp3!#^2&BO!$]/1!s}&!#^+~!#^+KW!}a48X!}a-mO2QeV!#]z3X!}a6!>aw%dn!}a6!#]I'!#]z-!3hC%dp!#]z6!#]V3x!#]z4[!sJ3yp+08\!#S`,p!#]g+!2{V$!#]z$!%;L%f!@CG'op!${C/!#]z0^!#8F-dsO2QeY!#]k6^!#8F7!%MV%dt!#8F8!#]5+!#Z//!%P`%dv!#]k9!#]B5z!#]k7a!sO5!Gtk%8b!#]k6!#]S'fE!#8a-!${7+fFQ!#]k-d!vS5!s>$e!vS0yO2Qe\!#]\6e!vS8!?ks%dz!vS5!s\$f!vS8!-Sp%d|!#]\9!#]35|!#]\7h!sO5!GsM%8i!#]\6!#]D'fGQ!#]\-!#nI'fH!vS&!#\z'!#]\'3!#]\+e4O2Qe!$]X1!#\}'!#]T-!8]'$Qe6!#]T45!#]T5!/H<%e9!#]T4!#]23!%Ft2!#]2%!sH,f1Qf0!uz/!#]1'!7Y7'!#]T&!-w+'f!=&^$SfKQ!#]TT:!#]T3:!#]T0:!#]T':O!#]T&!$<\+!DK[$99!#]T%:!s5$!#]O+42p!+9f&!$Ig$!#]T~!#]T~!#]T~!#]T~!#]T~!#]TK!/&\2!2]`%QfL!$<h~!$<h~!$<h~!$<hw!?ew,!$<h/f3O1SfM!#\7+!RZ6$!%lm21<Q\yQ1!+Ec/!%hm,Xp+07Wp!%jQ/!%q=;!%jQE!'m~%!&3p,!'m~$7!'m~-7^p+07!sN$!%~b$!%j=2!'m~,71!%j6%!s,%!&1,,!%j=+!%oG5Zj!%o=,!uQ%f~fzfv!%nC'73O2S!'0e&Q\!RwE'!w5&2O1O2frfn!48I+!sa,!1<^'!#av$!t3$!v@G!&CN&!%o3$Z!v'%YQ2jf!L\n/!uN$:g03RQSfO!#cI3!$A]&1O!/>g2!9ne4SfP!sW7!sT+!sL$4SfQ!$Bu81O1QfP!#dH%SfRO3SfSp!yX&1KfEg03SZSfT!se&fQ!sP&UQ!sN/Q!3Ai$!u?;2!u?5!+WO3SfVQZm!2:n5!sh+fV!tv&O!3Bg$f!36I+!uA%2SfX!3@%$7!36l%f!24W2!su&3!t_5!+Qn3SfZ!2:9-!s`4!s]+!sS%[!s\$!1zG$Q!tV+2!tV&\!ty+!1@7$7!/=W$f!,]G$!s8'!#>s%^!u'95!u'5!+J[3Sf_!3B$47!5Yi1!tK%O2Sf`!u'0!t[-!1-p'fa!u0&!3@\&7!+6p$fbQ!3>&&!7yh+fc!u097!u059!u05d!3A'4!s`-!s]+O!%-a&!u,'!tX-!/8?'fe!w7,3!}<$!+0%$ffQ!3=&&!%rq$!wd$g!u,99!u,5!+7d3Sfh!3@'4!2t_-!s]'!u,4!tX-<!tX+!3'0,3!s`$!$kM$fjQ!3<&&!2pC$!tH$k!u,9;!u,5!+0u3Sfl!3?'47!5<C1!tK%O2Sfm!u00!t[->!t[+n!u0-3p!$Kz&SfoQ!3;,&!2o/$4O2Sfp!u09=!u05?!u05q!3>-4!s`-!s]+!sS%r!u00!t[-@!t[+s!u0-9p!%/+'ftQ!3:0&7AO!3:0%fu!u09?!u05!#o{1v!t^%w!3=44!sc-!s`+!sS%x!u30!t^-B!t^+y!u3$!#Cd&!2vU$!CAP'!s5+!2vd%!HW#&fz!sY-N!sY1!s5'!2sy%!sY+{!uo9A!uo5!'pf3Sf|!3<74!s`-!s]+!sS%}!ul0!ty4D!ty1D!ty+!2ha&f~!x?'!3:k&!'^~$g!,ko,E!,ko&g1!uN9C!uN5E!uN4g2!3;:4!s`-!s]+!sS%3!uN/!t[/F!t[+4!#6k&!39n&!'XE$g5Q!,md'G!}$'g6!u09E!u05!'_u3Sg7!3:=5E!u02!HO`&g8!u00!t[-H!t[+9!#;#,!&3B&lO2Sg:O2Sg;Q20Qg:!369$g<!u/9G!u/5!'Y13Sg=!2A`+[U!tf0!%nh$!tK'mO2Sg>!t@&?!tl&!37S'!$U3$g@Q!34y'KO!34y%gA!tm9I!tm5K!tm5B!37z5I!vv2!HD|&g!91M-Q!t[/L!t[+D!u0&!36V'!'A9$gEQ!/$q'M!#4x&gF!u09K!u05!'HG3SgG!2Ba+!2cz$!tg+!t:-N!t:+HQ!2pm0!t:&M!t:5!'A03SgI!32_+\6!t:%SgJ!u41!su'!sQ,g!2v8-SgKQ1yQgJ!ts&!sd7N!32l2!s<'!tq3!'==5!t7-L!#8o,Mp!#ye$O2SgMQ!#6b'Q!#6b'!sB&N!wQ9O!tJ5Q!v=5O!31S5O!y[2!MW:&gP!wr0!tb-R!tb+!B'_$gQ!u>-Np!:+]%2SgRQ!#6L'S!#6L'!sB&S!u>9!/cJ47S!u>5T!30S5!/cN1!t6%O2Sg!~'1!tb-T!tb+!'%k$gVQ!3<K4S!3+17S!tu5!',e3SgW!z@'XQ8!2Ev0gW!s{@!sx+!sn%Y!u80X!$&V&!s^'U!t[5W!t[5ZfSO2Sg[Q!2~x%!sc&V!tC2!MD-'Sg\!2t+,!sT&!/nu+_a!sK%]fUO2Sg^Q20fUQ_sO2Sg_!2pZ/!2@r$]Sg`Qg[Qg\!2pZ2ga!w4,VO1fTO2Sgb!sv%g]O2Sgcf4!2yJ/XO1fVO2SgdQ!2}D%!s?,!v$3Z!v$5eO2Sgf!tr6^SggQgbQgc!tr4h!2I4+g^Qg_O2SgiO1SgjQ8qQg!#H,&ge!tg%k!tg<!td+!tZ%l!2FT$!sW%!2~>,Y!sW2!45Z&gm!2Fh-!-AW+!u^%!sW-!M=L+!:'S'!2mC%|!ub$!2E`$!2Ep+|Qgj!2Fg$!sK$!#_m$]!sA$!2Ek&4!2Ek/}!2E{'Y!s+$\!2E{'!s\%^!2E{'D!s+$_p+02E!s9&u!s+$vp+02D!s9&w!s+$x!/;I$!s9%t!s+$yp+04!sr'!GiE${p+04L!u0'!t]%p+04N!s9&s!s+$~p+05A!2Dt%0!s+$1p+05O!s9&2!s+$3p+05!2EB%2r!s9$4p+05S!sL&!s+%6p+05U!s9&!20_$8p+06f!s_&q!s+$5p+06e!2E{7fZQf[!&ZL&!2Eb6fUQfSO2ep!Ged%fTQfR!#X[$1K!#sC$!#W?$fXQf!3f>573!3qp-fZ!#3:-fXQ!#V$$f]Q!#U\2!sb$5!3oI-f_!sb0]Q!#TZ$fbQ!#T62!sb$7!3l~-fd!sb0bQ!#S7$ffQ!#Rk2!sb$9!3j[-fh!sb0fQ!#Ql$fjQ!#QH2!sb$;!3h8-fl!sb0jQ!#PF$foQf!3S&6=!3em-fq!sb0oQ!#Nx$ftQ!#NT2!sb$?!3cJ-fw!sb0tQ!#MO$fzQ!#LG2!sb$A!3`C-f|!sb0zQ!#K#$g0Q!#J[2!sb$C!3]Z-g2!sb/g0Q!#IY$g5Q!#I52!sb$E!3[7-g!3C\-!sY$9!sb$;Q!#Gh2!sb$G!3Xj-g=!sb0;Q!#G%$g@Q!#F]2!sb$I!3VD-gB!sb0@Q!#E[$gEQg!3<l6K!3Sy-gG!sb0EQ!#DV$gJQgK!s%$JQ!#B,$gMQg!3946O!3Jr-gO!st0MQ!#@Q$gRQg!3v657Q!3H;-gT!sb0RQ!#>u$!#=z'!s/$!#=>'g`QgaQggQ!#98-!t#+W!3:$%gcO2SgnO1Sgo!s\$!z{$gdQgfQQ?Q!#;-$!#8l7!#;-'!'-:3Sgp!2}b-!#8y7!sd+!'&_5!2Y%<^Sgq!#9@@o!#9@~!#9@~!#9@~!#9@j!x3%3O1QfZ!#k#&gr!#9J8R!#9J$f1O6!$QL$!#j{%fEO3g03TdSgs!5E,%[!&4s$F!$Q=$:O6!&gf'7[fFO3Q!4yS$grp+01MfGQfZQ\v!sT%3f;!0J}/fZQ_lO2!ty,!#YO$fZQfZO2SgtO2SguQ8q!$PkS!/aC$!t5$z!s6$O2Sgv!$Pn,!$N=2!$Pn@f4!$LJ/!$PF&!$8p/Sg!&,%%!$9@3!#]$0SgxO2!tL2!$QL7!+Ht/Sgy!$M1EgyO2Sgz!t+-!$QO2!&WA%!$QO0!FK?97!FK?5!$Q^5F!$Q^M!BV-$g{!tp2!/~bN!%-G3!s;'O!%1O6!%-G9!$Qp-LO!$Qp5!<5B97N!v1C!sL$O!$R#M!Kk:$g|!v13R!%hu'!sZ%_!<IZ/a!Bs41!$R&+M!v=2j!uE,!$Tx+_!sd29Z!%i<&!/aw,!8dR,_JO2QaO!$590!%1`%!/a[0!%]T%_N!$593!$R[%!%kk0!4hI%_R!$593!1OO%!&0e7!%gX+g!%MB%!$5S0!s<'!&0b6!$Q\+g!$nY%g~O!$J&/Q!s?&Sh0eQh0!$TU+!&Yc5jp!&Yc2f6O2Qei!$TU6!&YE7!#FW%Qf!CLv0!$TU+!&Y3;!sD$!&Y3'h!#6<%h1!$<58!&Y39!sA$!$RY'!$Td6!&Y08!sA$!%i-+!s5'!vh2!sM1Sh2eQh2!$Ta+!&BD97!&BD/f9O2Qel!$Ta6!&A~7!9n6%Qf:!vo5!s\$!&Al?!:]N+h!&X}%h3!$CS87!&Al<7^!vo:!sC1!$Tp4!$E+'!s5+!vo3!sM0Sh4eQh4!$Tm%a!$J237b!ve&2BQf<O2Qen!$Tm3b!$J24!0Lj&f=!$J25!$S,%!%l25!AlM%h!%41%h!%417d!$Is1!$Tz$!FFt3!$Tw%e!sT2!t7%!FFn'7f!v=1!sC,Sh6eQh6!$Tt_!<?h%h!}W&h!/|:'!$Tt7!&>$'h!9wS$Qh!G6H&!$Tt8!&=q'h!0-5%h9!sV+!$Tt882!y4'!#4L$!{N&h!@Dh&!$Tt4!$TN-5!#:X'!$U'55!#;588!,J<$h!09+'!$U-<;0QdVQ9;!$U-':yQdXQ9G!$U-4!$T`-A!td1!$U=0A!#?~88!%IU$h!;9j'!$U@4!$Ty1!#B%0h=!tA/!$U_&h=!#CE98!#vw/Sh>O2Sh?!tJ+!$Ue~!$UeKZ!~Y48[!~Y,exO2QeX!$Ue3[!~Y5e!/{y%ey!~Y6!$TB%!~Y0f!?>B%fD!~L6!$T`%!&U&2^!~L98^!~L78_!~L'8_!sV+!sn%!%y'%h@!sS,!&h,%hAQ!$Uy-`!#9^8!$Sl$!#9^&ezO2Qe[!$Uy6a!#9^6e!9K<%e{!#9^8!%j6+!#9^-!T37$RQfF!#9L8!%35,!#9L2!$Tc+!$V06d!#9L;!$T[+!s5+!vg-!sJ2ShB!sb0!&Oi'h!Cbr'jp!$TC/!$V?0h!vq0|O2Qe^!$V?6h!vq8!&&j%e!&&j5!s\$i!vq8!$k4%fH!#A08!&QJ+!#A03!&QE'!#A06!sC,!#A03!&P{'!s5,!vq0!sJ0Sh!A%~/!&Pk+h!A%~&!$T}'!$V]'a!#HJ+e~O2Qe!&211!$U5'!#HJ,!#fU%Qf1!#HJ3!$UB%!#HJ/!T+y$RQf!$k:3Q!$UN%!#HJ79!2Gq'hF!#HJ6!s<'!#HJ695!sb+!<K%$QhG!vV/!s<&Sh!<I&29!9:e'h!%Uu%hJQ!$W9B!-Ac,!/8y<!4{D:V!/9;F!=At+7!2}pWd!EbE$PnQPn!#:2'!-B3,!2|k'!FWM$op+09!$;e49!$;e3!~L-9!&lW%!sO,!s<+!/_Z-!$Y#~!$Y#~!$Y#Ui4K!&KQ%!&Te$!t?$4!tK%!$Xx$!$YDF!vU%`!s8,!$YD~!$YD3np!$Ua+!$Y2Cd!yY27l!yY47!'B\3ShK!y\-7!H]E'hKQhKO!$YP~!$YP~!s+$!$YD~!$YDW!s+$Ki4L!zV%!GSJ$4L!0ff$1yQguQ8qO2!5%Q0fZ!5%Q%\vO1O1ShLO!#dx0gtO!3q&$eQYNQgrQfZQh!5GV/!#es%O4g03Umf!&>B&4O!=0#+7!;\</ShM!%7PU!2:o$!#:C$!s6$O!2_w27!;M'0!#8_%!#ej@gw!#`D-gx!#I4'!#d-/0!#e4:!#IK1N!#`>EhN!tq0!#e12!&OJ%!#e10!C;?-!#c}/0!#dz7G!#dzMGO1!t^4!#dwO!%4d2!s;'!#a`/!&O>3!#dh,MO!#dh5N!uh/|!uh?!sU$P!#dYMP!uh7R!&N9+!sW$_AO!#dV,_!;]D2!#dV'N!ut2j!u3,8pQT!0l>/Q9Z!#ct+!#dN'M!#C&+_PO2Q_N!#dN1M!#C&4_!<w4%_R!#C&3!#cw'!&0\0!#cR%Sh!AZw%hO!#C53!#cu35b!#cJ&!#dG2~!#B{<!%5p+h!@Td$Qh!0\Q'!#\l%!s?&ShQeQhQ!#dG+!&M~5jp!&M~6jp!&M~0f7!#dV6!&M~7h!ym&h!sc'!vX,!s\%!&M~;!sD$!&M~'h!#hA%hR!#dV9!&M~8!sA$!&M~:!sC1!#dV4!%nP+!s5'!vw2!sM1ShSeQhS!#dV+!&?^97!&?^77!&?^,f:!#de6!&?^7h!&N7%h3!v~5!s\$!&?^?!#c['Sh!@]<%hT!#de9^!v~8!sA$_!v~:!sC1!#de4!EOQ07`!#de9!&@#'hUeQhU!#de%b!#Y237!DD+27!DD+'f=!#do3c!#Y<4h!%:^%h!%:^7d!#Y<4!#;L$!0yU%h!&Fu%h!&Fu6!#dA3!to%f!#YI8!s>'!#do1g!#YI&7g!vG1!sC,ShWeQhW!#do_!<}/%h!;Yu%h!;Yu&!#do8!#d?+!%g7%h!%g7&!#do78!&z~'h!BIE%h!H&f&!#do;!%$g&!#4t%!;WX%h!2n2&!#do4!#d$%!#d`56O!#d`87!#:B-!#d]g!#cn%!#dN5!;so5!s>$!%O4/!#dK4!#cC%!#d+0>!sp3!#d+&!>gh/!s}-!#c~~!#c~K!'MQ48!'MQ,fCO2Qey!#c~3!'M=5f!?42%fD!}h68!'M0:!#c8%Sh!%-e%h\!#d36!#c]2h@!#d%4!&]12h!#cT$!sL+!#cw$!&]A&!#ct&!%}P&!#cq,a!#8y8!'540fEO2Qe{!#cq6!'4n7f!2gU%fF!#8j8!'4\<!sD$!'4\'h!2_R%h]!#d'9!#cK4hB!#ct7!&M}4h!6C&%!'483!s;'!#8p%!#cb,g!s;-!#c_'h!v_5!s>$i!v_0GO2Qe}!#c_6i!v_8!>~p%fH!v_5!s\$j!v_;!sD$!%IX'h!H80%h^!#cq9!#c94hD!#cb7l!sO5!6DQ%8m!#cS6m!v_2!s;$n!v_1!#bs'!#GI&f0!#GI+fIO2Qf1!vQ1!#bv'!#cM-!'P8%fK!#GI3!#bv'!#GI0!#bQ%Sh!&Q#%h!&Q#4!#bt3hH!#c>2G!sH3JQhI!v#/!#bY%Q!#by1!${?&!sC+!%;-AQQ!0ey/9>!$br%!s5,p+046O!#`,~!#`,~!#`,apB!#_z~!#_z~!#_zN!#=\$!#Y[&!'-B1!#_A~!#_A~!#_A~!#_A_!s+$LO5!1FP%!#^#-!1FP$h!3Qe%!#W,$O7Q!6@17f_Qf`!%1Y:5O1Qf_!%1Y'Sh!&=&$!420'!7_s%h!AT&'XQ!R<U$dO!%:s,Shbp+01cf3f2!$Fj/haQXtQ!RII$ShcQ!UIy$RQf`QhaO2ShdO2Sh!#aY,hc!tg,!sQ&_!sQ&fO2ShgQ8qO2Shh!#_N/!#\/-WdQ9GQ\dQ?h!/3>0!6=J:!2+9'vO3ShiQP{!2'|'Q!2'z+hj!#q>+!5x+C?O!/:7|!5}7+hk!>7':5O6Shl!1^Ma!EMI%!1~w$9Q_pO3Sh!1c=&!/:LANQ!EMW2!/8kR!#sx/1Q?RQ1yQPcf4O2Shn!1]0/!8&$%ho!EWL&!Fe%&Q5_f4!#m72!%Zg%?GQh!FNu0!#`+&!/8,3!?8}0!#;?0!'~a$!zp$<!/7Y$=p!P}e&6!6<0'4M!6<0$!'H,$M!~I$^!s+$_!s2-h!sD%Q8RQ!{N$!{IG!{F-!#x|2!zdO!y6^!;p}HhmQ!ESYT!x~'!xu1!xh$A}f2!x7%!Fkp+Q5_f3!#j=-qO2ShrO2Shs!ESY9!xU'f0!x=A!5~c&!x-H!45#$Q1yQheQhhO2ShteQht!#op0!#5q$YKQhb!#op$uO2Shv!#5y$hdO!5qw,hv!#5k/hf!#p1%!#p3%h`QhaQhu!#p3-I!s9$bO4g03W?!%K#%!%IW+!s5$[p!%K;/!+6W;!%K;E!-&g%!+Pa,!-&g$7!-&g-7!&N6$p!+CJ'!%K#2!-&g,7!-&g$7!-&g$!+K@-!,s8-p!uK+!+;N8!-a\/!ua,1Cf~fz!%JW+7O!%K+06O1O2fv!%K--!sS,4O2Qf!v#$!v;G!+gL&p!u6&1ef:p!,Y7&Q!+b#$!3t/7ZyQZz!$oy&Lf!3s;'fM!3s8/[!%Q5&DaQ!3rZ0O4Q!%Kl4flQfmO4Shw!#>M8;O1QflO4Shx!%J64p+07!7S]$!s3+Sw!&0p'Shy!#?$$zp+07dfOf4Q!%KH'!t>+hx!#?P'{Q!sQ+Q!%KP@!510+!#ER'!-Db3Sh|Q[5!#@u:<O1Qh|!sD5[6Q[7!#A4'!%Ki%h}QZGQgv!%J+%;!%Cl$h!4lf0fq!$sV,!%@>&!$pZ8!sN,!$pZ-O2!t1,<!t1%i0Q!%K71!%@c$i!>nO$!s8'!#S[$i2!t^1w!$tR,x!t^<?!$tz/w!t^1!t6/!1R`'i3Q!%Jj1C!tc%4Q!%I8'!1@='i5!tc1|!$uS,}!tc<A!$u{/|!tc2!t6-!1@A'i6Q!%JH1!%>l$i7Q!%Hn'EO!%Hn%i8!tB0g!4^x,g3!tc<C!$v|-!$sX/O2Q!t6/F!t6+!%<=,!%H7$!%>G$i:Q!%HI'!%>G'i!55m0g7!$wU+!%=P'!$tY8!sN,!5970Q!t6/!%=z'i<Q!%IY1!+:L$i=Q!%G|'I!%8n&i>!tc1=!$xV+!%=M'!$uZ8!sN+!$uZ/O2Q!t6/J!t6+?Q!%I41!%=q$i@Q!%GT'KO!%GT%i!$v:0g!<f>,gC!tc<I!$z#-!$v[/O2Q!t6/L!t6+BQ!%Hd4!JP@'!s5+!%7D%!4xi&iC!sY-N!sY1!s5'!%5_%!sY+D!uG1G!${<+!%=Z'!uG5K!${d-!$x@/O2Q!tT5N!tT1N!tT+!4yD&iEQ!%H?1!$ej$iFQ!%Fb'O!%Fb&iG!u%1I!$|[+!%>I&!u%6M!$}'/!55X0Q!t6/P!t6+!4Sm&!%Gr'!%=0$iIQ!%F='Q!{A+!%>|0gO!$}\,P!tc<O!$~+/O!tc2!t6-R!t6+KQ!%GM386O2SiLO2SiMQ20Qi!%kA$Si!$|M0gT!$~\,!|P=Q!%#+/T!tb2!t/$!tG+7O!5Ws%iOQ!%GF1!AdA$iPQ!%Ei'UO!%Ei%iQ!tf1W!%#`,Y!tf<S!%$0/W!tf2!t6-V!t6+RQ!%Fy1W!tc%SQ!#MX'W!~e+T!tc1Z!5VJ5!%<n+!su-!s$&!u%7U!%%O/Z!u%2SQaSQ!%?n-g]!%F$+_s!sT%SiU!t#6W!%FS/]!sQ'!4r357!6qG%iW!5S82!6qP%iX!te-SiYO2SiZQ1yQ!tG%iV!t~+!tW7X!%GF-ge!v$7!t;$!6Yf%i[!5Q_2!6Yo%i\!v;0Si!5o,-Mp!%;^&Si^Q!#5V'[!#5V'!sB&!4pb0gp!%+u,m!wj<Y!%,E/p!wj2!t=-\!t=+!,%;$i`Q!%G31!#\H$iaQ!#5@']!#5@'!sB&b!v:2!tS&[O!#E'3]O!#E'2ic!%G35[!zQ2!=/t%Sid!uh<[!%/K-ic!uh2!u4-^!u4+!3|~$ieQ!%G]4]!%G]7]!uG5!+}x3Sif!tJ%Sig!yI6^!5NU7!=+h3Sih!sc0if!t]@!tZ+!sk&!vA&ig!uw+!tZ7!6-a$!5M22_!tZ5iQ!5Cy4!;f5%!5Kh1!;f5-SijQ!%JV1!u1+!3~J47a!vh5k!5L,5!3~M17a!#4\A_!5L&-ikO!y-1jQ!%KS1a!tg5!+y[3fUO2SilQ!%GJ0!6,^17!6+p'Sim!%,v%!t6-c!t65!+uw3Sin!5GA5c!t62!L_o'!%J0/!%5+$XSioQilQim!%J02ip!vA,b!%KV%iq!t9%inO2Sirf6!%K|/dO1fXO2SisQ!%760d!uA5!+vi3SitO2Siu!tr6^SivQiqQi!5?L3iw!z,,d!5K$'Six!tO'!uu$!z0&Siyf5!5A2/!=,%$fYO2SizQ20fY!s?+!sY'{!t^6|Si|QixQiy!t^4}!%;J/itf!$4/$!v'9!v$+!z[&2Si~O1Sj!4v},isQiuO2Sj1O1Sj!#\`$Qi!%e}'!sz'e!w#5!+y'3Sj3!u`$j4!u`'!sc4!s`+!sX%QQ?Q!sT%!5LK,!6/U17!6-g'!4p_+!5L5,g!sT2i!t&-!vR%!%<k3!#ws$!%;_$!4mt$!4n++]Qj0eQ8RQ!v%$Qj1!v#'!u?'!uX%5!uX%j3!u:&5!u:<!vM+h!vM3!%Q<-!uG8!sa+!3ip3!%QI-!%?/%!uE<2!4q2/!#vc$^!u~'!%VZ+!sY+!%?Gm!%=r%!%?G-!%>S&!%?G,Z!s9&!%?G,T!s9&!%?G,V!s9&!%?G,X!s9&!%?G,K!%>S%!%?G,Y!s9&!%?G,[!s_&!%?G,]!sL&!s+%6p+05_!s9&!%?G+7!vB'!%?G,o!%Qa8qQ!Tp-$!#]=6=O1Qf!76u+!%?]7h{QhzO2ef9!%Q~$hyQhzfOf4Q11Q!#]Q'h!5K+6!8'%%j6!&%Y-!s?%SwO2Sj!%L&0vQ!#]#$i1Q!#\[1[>!#\3+!5c,/!sR$3!s[$4Q!#[S1[H!#['+!5^M/!sR$6!s[$7Q!#ZK1[P!#Y{+!5[1/!sR$9!s[$:Qi!5h26!7f0$Sj8!59_17F!ud&9!su0:Q!#Xy$i=Q!#XU1!s\%H!su&:!59-17H!su&!;{x-!sl$?!su$@Qi!5bD6!7`,$!58R17J!#@m2!sf$B!so$CQ!#V71\0!#V7,q!s[0CQ!#U5$iFQ!#Ti1!t6%!7Z2$!#Ts,!u31FQ!#T7$iIQ!#Sk1!se%P!v&&<!56B2P!v&&!%R#/iIQ!#SI$iMQi!5,r6!7Tk$!55c2R!v&5MQ!#RS$iPQ!#R/1!sY%T!tf&>!55/2T!tf&!zj1PQ!#Qe$iSQ!#QA1!s\%!7QP$!54S2V!tf5!#Pe&iUQiZQiY!s/$]!s8$^Qi!5>v57!6pc%j@!53g2!6pl%j!;~c-!sl$`!su$aQ!#L>3p+07\!su&B!5362\!su&!%tc/iaQ!#Jv$igQih!s%$gQ!#Gn$!#G<'!s/$!#E['ioQipQivQiwQi|Q!#?R1!t9%!6GL%XO2QiyO2SjDO1SjEQ8qQjD!t&$zQi{QQ?Q!#A#$!7zE%7!6Dg&!%SU+[!s@&!<#Z$SjF!#=J>|!#;'@E!%S4,!#;%~!#;%~!#;%~!#;%uj6Qj!#pc&SjG!#:d8y!#:d%2!%SC&!#rk&4O3Q!%S>'efPf5f9f2!%S8-ef5!%S8'jGfQf6QfqQ\vf9f4f3!%S20q!%S2$j!'4A%j7QfqO2SjHO2SjI!$&CI!$2fGhiQPI!$2X5!$&oM!$&d9YhQ?!?BI]VQhlO7SjJ!$'t_!?d:$!7'VI!7'H$!$~f,!$1vc1dQYlQ!Gp$$yQa_f4O2SjK!$&,,s!$Hb%Jf4!#5c%L!$+O'4!#3O%MQh!6vk0!$1jIF!#c8%p+07E!s:-!#C<$!FQv$!Q^I$>!7E_-!$+XGQ1yQ!zH$O2SjNeQjN!$uH1qQhL!{%'jH!$u4-jG!sD&!$+#,!{r&O4!vT$!3u%+!&:%$Q!4Wh4[CQ[D!}d+OfT!&>Z-@!4Vh&jPQ1[Q1zf;!4w\$f7!$ugS!;NR%j!$\@%!s9$!$uj4!'Ta0!#R:%jR!,7XJN!#M#0SjS!%\p5!&-Z1!$[H7!&,44!t`1T!$v_8!&+F/SjU!$rD2Sj!@x76jU!t/0!sN$W!$ve/!->r$jX!$vh2!E1L97!;OA+!u&-Y!$vz5S!2Z15jZ!$v};S!s~2!sU$[!$w$P!$q$'j\!t0&!s>+!$t5$ek!u-1]!$v~/!,tr$j^!$w%2!FO75!s>$!FO76j_!$w;5!FO76j`!$w>;\!v%7aQ9R!=26&Sj!CfD%QTuO!2]C0!=1T%!td3c!$wO+!$o|'jd!vC'!$pT'!'0-6!$oe+!sy1eQ9Z!t='Sjf!40~5!$o&'j!C_C,5bQj!;VF&Q2A!s3,!$Uq&SjhQ9`!s>'Sji!40x;!%S}'j!4SY%j!+ue%jk!u{0SjlQ9fQ!sL+m!40x;!$o8'j!DXb%j!'0M%j!D?61jpQ9lQ!sL+q!%^U8!'QQ'j!G6~%!$Xq+SjsQ9pQ!s?&Sjt!$y:8!&sN'j!=7x%ju!sh,v!$qD%!sB&SjweSjxQjw!$y@+!tP,y!$yC2!+qV77!+qV57!+qV4Sj!4:s,!tr,!4:s9!&uK'j!,9O%j!4:s1j!4:s,!sS,!4:s9!$d+'k!'hb%k0!wb1k!4:s,!sS,!$yv6!%HW+!w^,k3!$yy+!%HS'k4!$y|5!$d2+!s5'!sk,5!$z#/!%I''k6eSk7Qk6!$z&+!+3N'k8!$z,2hO!$z,6h!wh,d!BiN-k9!$z0+!'T~'k:Q8jQeO!sJ';!$yv+!&vl'k<!'5C0q!vu%e!@lM1k=!$yj+!&w8'k>!$ym5!%I;5Sk?!$yp+!$eU'k@!$ys5!%IA+!s5'!sk,A!$yv/!%IG'kBeSkCQkB!$yy%!%[p%k!I~P/7o!vk&!$y|'!CV[&Qh!%T:,SkE!$z#%!$vm%kF!,&^50!sB&!4TE%kG!#?C/SkH!$oP%!sN'I!$oS5!;^d%k!+M:%k!CiM1kK!$oV%!sN'L!%Tf2!,>t$!w+0M!$of%!;^|%kN!%Tl2!+O,$!s0$!s\,O!$zL'!sF&SkPeSkQQkP!$zO^8!4N2%k!%0s%k!4X<$O2SkS!$zR78!4i~'k!'i1%k!Akz&SkU!$zU8!2[B'k!'f\%k!Bo6'kW!$zX;!2YL&!#67$k!$|@%k!Aiy$O2SkY!%`L@B!#=9'12;SkZ!$zm2!=n29!$yA0Sk[!%`OsN!tg1\!${&2N!#C]88!G|n/Sk]!%`RC!#Ef0k!FK'-k_!${O+k!FK':8!2MQ/!tJ/`!${R~!${RL!%'>%ka!${U/h!#3K18!4zZ&!{Y&!s5'!|k,b!${l%!,C/%kc!#3U5!+VZ%k!;q{%kd!#3U1e!#3U%!sN'f!#3U5!'wE%k!=lv%k!HqB1kh!#3U%!sN'i!#3U2k!#3U4j!#3U%!'A7%kk!#3U2l!#3U'!A|A+kl!sw&!?-+%km!sV,!?,`%k!@|i'!~U$!%Yx'ko!$|V2n!#;J6!$v#'O!,7G,!s:,!tX,p!$|w+!%l~'kq!#@43!sG$!%/V'k!'yw%k!'yw&!st's!$}7+!sS,t!$}:7!,'t+ku!wV&u!wV2v!#<='!sS-w!#<=4!+Ge'!w`0x!#<='!+H,+ky!#<=4!'i1'!s5,!sk,z!t3,!sM'Sk{!se0!'3B'k!,2y'jp!%\d-k!C2]295O!#E/5!%\Y'!#E/,!s:-!tb,!C2{+!%]4+l0!#E/7!%\t+l!#5'%l1!wy1l2!#E/'!sS-3!#E/7!$yo'Sl4!wy%l4!wy1l!Br7+!sS-6!#E/498!wy6l!BrF+!sF+Sl8!#E/49!&uW&!s5,!sk,!BrU+!sM+Sl!BrU/9!&td'l!BrU&!$|J'!2o'&!#;=$l<!#Ns49!2nj'l=!#Ns/l=!#Ns,!s3+!tg,>Q9`!s>'Sl?!#Ns:9!2o6'l@!sR&!'Ld%lA!#Ns0lBQ9fQ!sL+C!#Ns:9!2oJ'lD!sR&!+oc%l!Fer1lFQ9lQ!sL+G!%d~8!$Wn'lH!#Ns3lIQ9pQ!s?&SlJ!%e+8!$WH'l!>%8%lK!sh,L!vk$!>%t%lM!sb3C!wh1!1vv?!%e+&!3MQ?1Q!4ByPQ0!4BtZ!1dt,O4f1Q!4Ay~!4AyEPO!4Ay4l!$mo+!4;}~3JQ!48f/9J!$PU&lPQ!'Au'J!$O,&lQ!48f$2:!$0N'9!/Bl1fE!s[-!sz,!~O%HO1fDp+09I!sk%!#7`$HO1fJp!RGv%!LUZ$Ap!/n,&Qp!-$>%8k!48c/!%/?~!%/?~!%/?Z!uZ%!t:%b!s2$!tL$!%$}$!%/,%!%%7$=!s8-!'BY4!%/K$a!sJ-!%&?$c!sJ-!%&]$e!s8-!%&{$g!s8-!%'A$i!s8-!%'_$k!s8-!'BY4!%/?B!#k<&8!'+w'fjO!z8$R!%/D~!%/D~B!%/>~!%/>`i4N!%g_%!,E1$N!#o7MjQQ!#nQ=jSQjTQjVQjWQjXQjYQjZQj[!'ryGj\Qj]Qj^Qj_Qj`QjaQjbQjcQjdQjeQjfQjhQjiQjlQjmQjpQjqQjsQjtQjvQ!#b3$jyQjzQj{Qj}Qj~Qk1Qk2Qk3Qk4Qk5Q!#]m$k8Qk9Qk:Qk;Qk<Qk=Qk>Qk?Qk@QkAQ!#ZB$kDQkEQkFQkHQkIQkKQkLQkMQkNQkOQ!#VtU!#VL$!#Uw$!#UJ$!#Tm,!#TJ$!#Sp>!'cID!#SM$!#Rs,!#R@$!#Q`~!#Q`HkaQkbQkcQkeQkfQkhQkiQkjQkkQklQ!#N7$!#N&$koQkpQkqQksQktQkvQkwQkxQkyQkzQ!#Ik$!#IY$k}Qk~Ql0Ql2Ql3Ql5Ql6Ql7Ql8Ql9Q!#EB$!#E0$l<Ql>Ql?QlBQlCQlFQlGQlIQlJQlLQ!#@j$!#@Pg11Q!49P9!#@S5}f9QQ3!@Ma<!4:%5!@Lu'!493F!#?&-!42l~!42l%Q_if0QlPQl!#z}+2:!#>P;!#>|,!#>Z^4L!#>_,!%Cl$!#>_~!#>_~!#>_~!#>_~!#>_~!#>_0JQl!IT8$!2`|,!#>N~!#>N~!#>N~!#>NY!s+$N!$8L/jP!$8L$[!<B;%[DQj!KL^$lSQ!%;fS!$8I3af!1WH-!1qN9!6:;$!s:%v!%DJ9lT!$8u-2!4#,Y_X!%B3A!4#,-6!4#,$lU!&71+!1X{B!$:;;!1VwI7!8RW1!3|\g!$:/O!4fZ+!8Z7W!xz1yQ!5+@%Qh!$f,$!z5'f3!8>k$!$|n%!Gkr$F!6h>$!sM-Q?!<fP$Q!$:F&jMQ?>!#Y>+!s++!1V/7!%?W'I!%?M$!3l\'7GO1f7p+02=!$:%W!|$$!$9V&O!|Q&3eO;pB!3p23!,'Z%!3MO%Q1[!$]/+!+ug/!vN$!%Pt'SlVeQlVg03XVp+07hf8p+07jp+07ip+!-ThBmf3f2g03Yif8Qfwf1O3f0f4O@Q1F!sp9!%>\%A!vH%!su-O9!%RP8!$;E/!$_X1!+$n3SlWQ[G!$Zp:@O1QlWO4QjOO3O3SlX!tk$!$<R%!%?N&!9Py&SlYQ!%S-+ap!&2U%!s9&bp!$2F&!s6-]!s62^!s62_!s62fO!8jz8lZp+077!$Gh3lYQXuO2Sl[QlW!#6E%GQlYO2Sl\O2Sl]Q!$@<'l[!ul,!#aR%W!sQ&^O2Sl_!sQ0!#7<,!sJ%`O2Sla!$A@$lbO2Slc!#7I;!#NJ-!8`Z$\dQ9Gf7!-+@$l!$I,4!#7e&Y!#7n6!$IB+!#7G6!#7Df!%Ss<6O6Sle!#7#D!8jyD!8j6a!8a#$!%TQ+!8i7&!#HLX!$I721Q!$H}'?>f4O2!8M]%R!1e?$1!6<;$!42R03!{|&f!sE$!$I@$!}F'f5!}>3g!su+!sL&f5!s?%hQlf!#6W5!#6]=!$Iy'PEp+07O!~[&LO!~6'JO1!}u,oO2Slip!RHb&P!#3-$!#Ap$@i4O!%Tk$!,tj$Oi4P!s6%4!s6$P!#7++!#780!sD%i4Q!sT%5!s6$Q!sj%Q8RQl_Qlb!|-SQl!#@c3!8s[O!zBg!8pVB!%UA$!8gP[!#=B5Y>Q!8p'$!8od$hp!8odM!%Q0$!xo9!xb%!x]&!#<[-O!xIG!x?4a!#Ej>!x?AYFQ!8hz%!%PZ$K!tj%!#;3$BO5!tj`!8JU-l]QlcO2SljeQlj!$Q`0lY!%W8%lZO1O1SlkO2Sll!#9-$l\O!%W8,ll!#8x/l^!sC2[CO2Ql`O!8JN1lXQlYQlk!$RO-9!s9$ZO4Q!8i07f|Q!VMR$!#=46AO1Qf!%O=6HQ[!;Ef-Slmp+07jf:p+07F!#=R/!0X\&Slnp+07:f5!'M#%!v5&!sX%5_Q!sF%FO2SloO2SlpQ!WAx$RQf}!s@&O2Slq!v#-!5Yf,!sP&|!sP-r!sP0[!&`^%[I!sI-s!#<<%tO2Slu!$^&T1QlT!#;Bd!%hdF!9#Z'!#;QG!8h\`!8bH1!#u%'lU!x[%v!tZ'!8hN$!#;Fj!%hE$?HQ1Rf!#J+2f2!y9$f!5P,$Q!#:j&lhf2!#4XJp!$]M3!%MF&!s5-!yf%HO1Qg>p!%\^%!@se$NO7!#3+,!~~BQ8RQlrQlt!#SJT!%h52!#9jD!x[DY`!x^Al!I\\0O7!#9FbcQ1dQYe!#9C$f!$U]2!#Nm>!wJ<N!#7K/!wEGs!#WiJYkQ!8hI%7I!tA-7>!%hd/!tAC!#8T/qQlu!#7:&m!#58$lo!8hm-!#6#%lnO4Q!8hh8!#Mz&B!#Mz4!0^h3SlwQ[O!#7l:BO1Qlw!#7l5LQ[!7@E-Slxp+07kf;!8h3'75!%8V%!}=$YtQl!-tA%[O!8f}$lyO2Sl!97g,Y!5iJ-!}Z%w!sQ&{O2Sl|!sQ0[!#U2%[M!sJ&}O2Sl~!#7<$m0O2Sm1!#7<P!%y>-!8h>N!$mKS?V!#Z?a!8dj$!$ls'!8iN%!}1M!#6?-Z0Q!$le$3O!8d=,h!8ic%?>!8d32!}A6!#5q0K!#5q0K!}M+!#YF$!S7f$C!}J0!%vuEl|Qm0!#5iN!3PqS!8mXG!#<^@!3'O$X!#5cQ!wO-dQ?_Q1RQaV!8hJ5!w7%!#5F'!vw5O3!vrR~!#5>JZ3Q!8io%7Jp+02QO2!t9N!#56/zQm1O2Sm2eQm!&gh-Z8!#3$$l!90C/!8j9&!~r&l{!sC2!~d$l}!#FL3x!8it4;!8it7kp!#]m/hp+07gp+07fp!%um/!+g@$p!%wQC!+Cf+!#7>5p+07DQB9O2Sm3!s6+SqO2O4!sT;S!8Yy'7D!72-$!%9z'!9\N/!vD$np!+A6'!%wh2!9zj,7!&Sr%!0NC$!/0D-!%wh&Sm4!8it'!v@~!%z9%!/1h+!9};$7lQ!tN%!/5]<!MW</!t],!VDA$Lp!Vmv+!t-$O!%y;&m3O!%yF0!%p?$m5p!Vgn&@f{fwfsfof!M>]+7!+F&'p+07!0Qj$!u[Hfg!/n/$!+EU$kQ!8ie$jQ2jf!M$e,Q!8i`$!x&$mf<p!w:C!u[/p!wI^!tl'Q!uu:\yp!+Gt0!y`&E!#fl$!/=a<f3f;f!sJ$;f!vJ$9!za%5!8i[-lp!u^?cp!uO]I!|Y3\BQ\C!|p5\DQ\!<'i+f!A/m-8!|a,!+Jq$!|\3G!|\-C!|c0!/:#,!|\'f0OGQ!8i-$mp!uq?dp!uq]!S%+%!tN-GO3Sm!%#{3g7Qg8!#Cv:EO1Qg7!sD5j8Qj9!#Cv-m7!#4^8!0p=$!s3+!#51>F!#51-F!#510Sm8p+07nf!?}/-81!w`+!sZ$I!w[3H!w[-D!wb0!/>a,!w[+1f0f9f8Q!8h+,!sN-H!&#X%m!8,`1!vE$G!%~y-!%v}8j!sN41J!s<,!%R\&7p!%xD&!s$&!%gT6!0kF$Sm:!%J:2H!7E1$m!%DP%Sm<!sd8SrO2Sm=!sd6uO2Sm!7aI%Sm?!sd0j!t=-!%Gg/!s$%!t82!#N8,!#K81J!#K83m@!>KH+[W!um7!sr'!sN,m@!v=<I!%@k$!sQ+!s<'!%D91O2!>LQ57I!&&S-!%zR8j!u<&!>JH-!s<,!x80L!x8<[a!se,[b!uB<K!7IA$!sQ,g!sr7o!>K{17K!uc7!wj3!u$$K!&'V-[!>PZ6\F!sG,!7M^$O1Sm!%M>0[i!sk-!%dI%Sm!83Y0\!?o},!%Lq/O!yT<L!yT5N!yT5C!>L9+\!8>#7!sr'!sN,m!xG7[s!sG,[u!to2!>M-37M!&,K-\9O!x1;!0S-$!>Kg+\N!sQ>!x\$!sQ,R!sQ>!{K$!sQ,<!vpAp+07P!tX%!%Si1P!7Un,SmD!s^8Sr!s^8!7X,'SmE!s^0j<!sT,j!&,<1!xX8P!xX5!$ot3SmF!?o%-!s`4!s]+!td&!xv9PO1!sl,mF!w#<Q!w#%!?pB07Q!#3LC!sM$!0K?$!%V|2R!w00!%UB6S!w0%!>NN07S!7\7-!s[7!tx$!s[5!tx3!sb6T!t?%!%X%1T!xI0H!xI1>!sT,!%TR0!xG8T!xG5V!xG5I!>OR-!s`4!s]+!tb&!xG9TO1!sl,mI!vM<U!vM%!>Pk07U!xGIV!vN%!7kU07V!vN0!%Y|6W!tC%!>Po07W!%WE3!s`/iW!%[;+!&#m,!sJ0ge!,4Y%fBQgl!v:<XO1!sN-!&#n6i[!sG,!&#T1!u~1j@!%\7+!%XH,!%o70c!%[g+!%|XA!sN,!%|X%Sm!8>Y0jB!sJ,!%Xi&SmL!#`e%MO2!#pxS!&Z}O!?E]m!9q;%4!$;LG?4Q8_!$;L+SmN!?GD/!t|:!%PG,!u/n!#]]%!u/+!tZ%!%P6dy!3t\$!#C/'?!ye$!%o{+jK!xr&hs!#@o+!$<f$!%vP1!#m$>!#bk0d!#bk%fL!s7-!zM%bO1fHp+02\!&Zk+R!$+@$!'M^$Ri4S!s6%!-{/$S!s+$!#}{$Si4T!sB%!-r]$T!sX%Q8RQmKQmM!&[#~!zfUY3!$EVF!$D>+MO!?Nbe!tCI!5An'!?MjL!yx%!yo0Y=Q!#LH%f0Q?!#3=$!yp-1yQYbQ!?MW+hr!sH2!yg;!#eC'dO1fL!yO/!#r?/R!y65!y+4L!$LEQ!#i6S!~`nAw!&a6M!x6%Z2!x6-Sm!$[i+mO!#i|O!~`%Ax!#Qd-f0!#<#'!xB01RQA|!#3V+Z4!xBBf0fLp+07cf8!#jI/!x,C!8</+!>fL'4!7R@&1!7YD8!>fL1!7X;9!>fL11!sL?T!srH8!sL=!%g55g=Q[U!#[R:GO1Qg=!#[R5:Qj;!&YO-!%gk6m7Qm6!89i%m!&SC+p+07EO2SmP!&Xm%E!KaO$1yQ!#Wc$m?!#F;&!sI+F!sI%Z!&Y50!&Pd$m!$aI$!s8'!%+c%!#Bm3J!#Hn$!%{_+_!#@35[e!89,17J!7}h5!t@/!,^7&!tj&!&Y<'!+g9$m!9<++!+42,yQ!#SR$m!7}v'!sN/N!sx1!&XQ'!&N~$mSQ!&WA'OO1!vY+!ud2!1'0$!#Qc,M!ud6!sQ'Sr!sQ0Q!ud2!t@-P!t@'Z!&XX0!&O,$mTQ!&WH'!&O,&!u^$D!s+$E!sx+!sN-!&NE&!sx-3p!+cq'mUQ!&V]'S!#yJ&1yQ!#M`7R!u?%!#N@4!x/5!s}-T!s}'Z!&WY0!&N+$mVQ!&VI'UO!&VI$!tI6!0lN$!#Mj5!#Oc'!u+$H!tO+!s}-V!s}'Z!&WE3WO!$%;%!s5+!&GV%!&M=%SmW!sY-N!sY1!s5'!&EG%!sY&!u36V!u3%!#LO4!u31J!u3+!tC4X!tC1X!tC+!R|H&Z!&W10!%aZ$mXQ_!%|k6!:I9$!89617X!80^@X!xk%!s[5!xk5XQ!&W@'Z!,H]&Z!&W=0!&Lm$mYQ!&V,'[!{6-!tI2!0Z%$!&&J2Z!t~AZ!t~%!s[5!t~5!tT-\!|<4!&V7'@O2SmZO2Sm[Q20QmZQ2H!t}8!9ZG$!&'U2\!t}A!9ZQ$!s[6!t}5!tM$!te+!wW$H!u$+!&Ws'!3%G$m\Q!&Vc'_O!&Vc$!tL6!0Mg$!&+d2!@S%@7!@S%$!s[6!u%5!tT-`!tT'Z!&X60!Cjr$m]Q!#Ju'a!#4>,!tI2!0HT$!&,p2!?4/@7!?4/%!s[5!t~5!tT-b!#4m,!sw,o!to&!9-Z5!&K'+!sg%!PF>'O2O1Sm!+ch1j!so8j!so27!so4!uV6!@R\%!&Y&1!@R\-Sm!~m7!@R_$!s^6!#Yv,`!s^8?c!s^8!#jE:!tL%m`!w,+!v&7b!9-K7b!v&2!9T0A7!8Pf%!&ZX1!8Pf@7!8Pf%!s[5!#a`>!9UB%!s[5!u|8Z!&[h0!72H$m!&Wg$!s8'!#9y%!P0d%!t?4!@UV$!&5N2d!uQA!?7p%!s[5!{b5!t[-f!t[+!/Kz$Z!&\'0!>`d$mbQ!#:7'g!#:7'g!u4:!=-P$!&6e2f!u4A!@V9$!s[6!u45!t[-h!t[+h!u4'!z&2g!9+-7g!z&2i!}w1c!to6h!uL%!&[?1h!}10d!s^8!uO$!s^5!}1-e!s^8!z3$!s^+jF!u}0!|}&!t@$me!v:+!u07!8UW%!&[m1!8UW@7!8UW%!s[5!|7?!9U>%!s[5!|75Q!&]$4!<p`$!&]$2j!w$0f!tD6!?:U%!s^5!w$-!&^}6!<nr$!s^6!#lo6!tH%m!&_w'!tX8!8W\%!9$n1!?;N@7!9Ud%!s[5!tU4!vQ5l!t?%!8K91l!uq0h!tB6!?<j$!s^6!#jv=!sJ'!wk$!s`5!yc0mh!vF+!tM7!9Td%!9$=1!9Td3!ug6n!s`%!8LC1n!s`-Smi!#l\2!sK'!u0$!sa5!{m?n!w#%!s[5!#4E4!tE%!#>w&o!&X<%mjQ!&X+/8!9RJ18!9Q\'Smk!9#b081!9#b681!sg2!,Ws&!9#_7QmjQmk!#Zj1!t0$j!t[&fZO2SmlQ!9#Y/!t3/7!t30Smm!9#Y082!9#Y6!+Pa$!sg-4!tt>]QmlQmm!tt7J!sr$!x$%[O2SmnQ!9#S+8!8\0&Smo!9#P08!3+b$!9#M184!sV&!tR6{QmnQmo!tR<!8\|%\O2Smp!sz2!xz$Smqf!9#>/8!8\/%^O2SmrQ!8R|+8!8\2&Sms!tX6\QmpQmq!tX<!&=R$f]O2Smt!s}2!{l$Smuf!9#+/8!'Pq$f!-QZ$!8QM&8!<1l%!v+7WQmtQmu!tR3!&L@38!8_@%!8UU08!8_@+SmvO1Sm!9MC,mrQmsO2SmxO1Smy!~G%mv!#?_&!th&!s|$_O2Smz!u%2!||%Q?Q!s@%!8SP%8!8_3&!8UO388!sZ,!u=&!8U:AmweQ8RQ!tj$Qmx!th2!xB$!th${!th2u!th+{!th2!s@$!8U7388!sZ,!th'S!thAy!8Tz~!8Tzl!&Mj%2!8Tz+2!&NK&!8Tz,d!s9&!8Tz,^!s9&!8Tz,`!s9&!8Tz,b!s9&!8Tz+!+zo&2!8Tz,c!s9%3!89k$2p+05e!s9&!,h7$rp+05g!s9&!8Tz,i!s9&!8Tz+7!8Un&!8Tz+79!&O?7m:Qm;!#fj4m=Qm>!&c;@m8!#fh$!8Tz34U3CT!$|8$Ui4V3S!s3&Vi4W3FR!s3%Wi4X4SA!$|`%Xi4Y2Z!s2%Yi4Z3CL!s3%Zi4[4WM!Lb'$4[i4\4MU!s4&\i4]3SL!3HU$]i4^3WM!s3%^i4_3MU!s3%_i4`3MI!s3%`i4a2m!s2%aOYi4b4HSL!'T2$bi4c2Z!s2%ci4d3C!s?&di4e4WM!LaG$4ei4f4MU!s4&fQaqQ\TQ\x!$x]5!#r&2!%MN%!#r/+!#qYU!=fB-\xO2Sm|!#~z'}!saAm|Q!=fBR!t0%~Q20Q\x!,y@%!=fB&p!$Z[3Q8vQ\!/E-$Qm~!&@`/!s=&Sn0O2Sn1!#7L/9Z!sE,!'t\,\!D?$&!%uc$!sI+3O2Qn!El0-n4Q9`!sF,5!%uI%n1Q20Qn!-EF&Sn6!sV'7Q9f!sV,8!%u'/n!&:z%n!&:z1n9Q9l!s[,!IZ5,n!7NV/n;Q9p!sN,!IAW,n0Q\!BA8+n=!&6P%!sQ+>eQn>Q\dQn6Qn2Qn4Qn5Qn7Qn8Qn9Qn:Qn;Qn<Qn=!t@$!sv$11Q\eQ!8YR-!8X^O!8Wm~!z0'Q7Q!8W_dm}!s_+!8V9/!8Ud^!8UZ-\xQ!8UP,m~Q!8U='!8U0HQ!8Tmg!z1%!8TmRi4g3CB!#4<$gi4h3MU!s3%!$dt$g!s2%f}f=!@0A$4gi4i3MI3!s3$i!#yTA5i4j3WM!sS%j!sSC!sL$h!#zuA5i4k2E!sx%k!sREl2m!sR%l!tL7!8PW/4m3t!=gc$4m!sSEn3t!=h%$4n!sSEo3t!=hG$4o!sSEp3t!=he$4p!sSEq2d!3\b$q!sREr2d!x2%r!sREs2d!wV%s!sREt2d!#;Z$!8X/D4u2d!wV%!8X/D4v2d2!sR$!8X/D4w2d!3^V$!8X/D4x3t!=lW$4!8X0D4y3t!=lu$4!8X1D4z3t!@Hr$4!8X2C!sL$>O6i4{3HC!%`I${i4|3HD!%6k$|Q\w!?hO-!8HH,^O!$\`$Q\|O2!?hs6]O1!&l[$2Sn?!8Ww+n?!@?L7^!sT%Z!?hp<!sv+!@?P5!sd+!?hm8!tY,f7O4O6i4}3C!8a`$4}pB013!$,Y$!&n<$p!s+$ti4~2M!xj%!#Fa$!8Y/%Ol!J;}%Up!@/}'O3g03[<!s<4O6i503CLHpB2150i512PC!s2$1i522H!s2%2i533CLV!s3$3i543CMT!s3$4i553CP!s@%5i563CHD!s3$6i572C!s~%7i582CW!s2$8!sk%!sd%!s]%!sV%!sP%!sJ%i593SP!so%9i5:3HSLpB015:i5;3jsl!s3$;!yU=i5<!@Yg$5<i5=3WSL!s3$=i5>2T!yQ$5>i5?2T!to%?i5@3S!u0&@i5A3H!tL&Ai5B3PP0!s3$Bi5C3P!M+L$5Ci5D3HSR!s3$Di5E3W!s3&Ei5F4A_ph!s4$Fi5G4A_sp!s4$Gi5H2PU!s2$Hi5I2I!t\%Ii5J3PS!t%%Ji5K3WP1!s3$K!sl'L4A_s!sz%Li5M2H!sl%Mi5N2I!u>%Ni5O3H!sl&Oi5P3W!M&p$5P!-:R-!@6&7Mp!A\m&Hp!NYpCAp!NR[84!$f+%!NJ5,!V4F$5!VL$-!@7f+!NWu'^p!NPG&hp+04!VL$$!NWt-!-:@2p!NQH+Q1!$t++5!=Yz/!JB|8!$s6'4!=&~%8p!Nk`0gO!$sZ+4!=>>%6p!NXu90p!NR`%!vBK!NRe3O!wK$!VL/%5!VL/%5!VL//ei5Q3STB!x:$Qi5R3SP!z'%Ri5S3LO!xa%Si5T3WZ1!|,$Ti5U3WB!s3%U!|:+!8my9!sL$P!sLHK!sLCi5V3WW!tG%V!}[7!sS1W3WS!sS%W!sS=i5X4A_hb!sN$Xi5Y4A_p!s4%Y!u+HF!tWEZ4A_w!sz%Z!sTE[4A_wh!sT$[!sTE\4A_wp!sT$\!sTE]4A_s!tX%]!sTC!sL$L!sLHG!tHE^4A_sw!sT$^!sTE_4A_z!tv%_!sTE`4A_z!vP%`!sTEa4A_z!vP%a!sTEb4A_z!u-%b!sTEc4A_zs!sT$c!z2?d2A!#7F$di5e4EPBS!sZ$ei5f3EB!#:2$f!z=Ci5g3EH!sS%g!sSEh3EP!sS%h!sSEi3EW!sS%!#K,D5j4EWSz!sT$!#K-Ci5k3ELB!sS$k!sSEl4EHS!xI%l!sTEm3EHM!sS$m!sSEn3EH!w=%n!sSEo3EW!t$%!8{nD5p3EW!t$%!8{nD5q3HBR!sS$!8{nD5r3W!sS&r!sS?2!sS$s3HW!sS%si5t2BU!s2$t!xkEu2I!wg%!#JF'!#OJ:!sL$M!u-C!sL$N!srHH!srHI!srCi5v2W!uf%v!vtEw2IW!sR$w!s~Ex2S!s~%x!s~Ey2I!xu%y!s~Ez3H!#HC$5z!t#E{3P!sS&{!sSE|3SL!xu%|!sSE}3LA!sS%}!sSE~4STR!s4$5~!sTD603POPpB0160!sSE13PO!tV$61!sSE23B!{|%62!sSE33BV!sS%3!sSE43L!sS&4!sSE53WR!sS%5!sS?!}S$663DIv!sS$6i673APt!s3$7!s`+!}T;683WRb!sS$8!sSE93BLK!sS$9!sSE:2P!~V$6:!sRE;2HD!sR$;!sRE<2PA!sR$<!sRE=2W!sR%=!sRE>3DB8!sS$>!sSE?2DZ!sR$?!sRE@2RG!sR$@!xdEA2TL!sR$A!sREB2!|k%6B!sREC2SC!sR$C!sRED2G!uR%D!sREE2SH!sR$E!sREF2S!v~%!#FcD6G2S!s2$6!#D;D6H5PSTRM!sU$!#8@Ci6I2ZS!sR$!#8F=i6J4SA!>VC$6Ji6K2R!#3s$Ki6L2R!ui%Li6M3MT!wJ%Mi6N3N!#5q$6Ni6O4CTA!{f%OpB015!s+%Ji6P2S!tN%Pi6Q2F!sX%Qi6R4LOS!t4%Ri6S2ST!s2$Si6T2MI!s2$Ti6U3SA!~;%Ui6V1j!s1$Vi6W2s!s=%Wi6X2nl!s2$Xi6Y2gh!s2$Yi6Z1p!s1$Zi6[1!tR%[i6\1Y!s1$!#{]$<i6]2p!#3R$]i6^2lo!s2$^i6_3s!#Zz$6_i6`3s!'JE$6`i6a3ra'!s3$apB014!4@|%!s+$!xa$49!s+$:i6b2a!xG%bi6c3s1!sj%c!sE$!#[m$!#b3$!#be$5i6d3s11!sK$di6e3s1!se%ei6f2s!s}$6fi6g2s!yr%gi6h2s!tI$6hi6i2s!t[$6ii6j2s5!s2$ji6k2s!t0$6ki6l2!1S'$6li6m2s!tT$6mi6n2!;z,$6ni6o2s!tF%!v+$4!&/X$<!s+$=i6p2t!vx%pi6q2g!s2%qi6r2s!s2%ri6s2r!v;$6si6t2f!uh$6ti6u1F!s1$ui6v1m!s1$vi6w2H!#4g$wi6x1!~q%xo").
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
  intros s nl st ((R1 & R2 & R3 & R5) & (L1 & L2 & L3 & L8 & L9) & (Y1 & Y2)) NLR STR.   (* r16: no di_live *)
  destruct (sw_eqs s nl st) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13). cbv zeta in *.
  pose proof (cfg_row_range nl NLR) as (_ & _ & CN & _).
  unfold dsk_ranges4, dsk_legal, dsk_sym, Deflate.deflateStateCheck in *.
  rewrite E2, E3, E4, E5, E6, E7, E8, E9, E10.
  (*             speed (G08, as ZdParamsU): the plain lia without the two disjunctions E12 / E13 (zr14 5.8 s u: lia
     split on them) *)
  repeat split; first [ assumption | (clear E12 E13; lia) | (destruct E12 as [E|E]; rewrite E; clear E13; lia)
                      | (destruct E13 as [E|E]; rewrite E; clear E12; lia) | lia ].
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

(** ZdDeqResetU.shape_twin's first five facts, from the plain image's dsizesP / dsk_inv *)
Lemma shape_twinP : forall ds1 ds2 S p, DREL ds1 ds2 -> dsizesP ds2 -> tree_lens ds2 -> dsk_inv ds2 S p ->
  arr_len (ds_head ds1) = ds_hash_size ds1 /\ arr_len (ds_prev ds1) = ds_w_size ds1 /\ 0 < ds_w_size ds1
  /\ 0 <= ds_hash_size ds1 /\ 0 <= ds_strstart ds1 <= 65536.
Proof.
  intros ds1 ds2 S p DR SZ TL IV.
  destruct SZ as (Wb & Hb & Ws & _ & Hs & _ & _ & Lbs & Wsz & _ & Pl & Hl & Pbl & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw).
  destruct TL as (T1 & _ & T2 & _ & T3 & _).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp) & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  repeat split; try lia.
Qed.

Lemma shape0 : forall (m : mem) L HA pv z X Y S p gh, DEQs X Y -> srep_at m L HA pv z Y S p gh -> ZdDeqParamsU.dshape0 X.
Proof.
  intros m L HA pv z X Y S p gh DQ SAt.
  destruct SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL & _ & DZ & _ & _ & _ & _ & _ & _ & _ & _ & DIv).
  destruct (shape_twinP X Y S p (proj1 DQ) DZ TL DIv) as (Lh & Lp & Wp & Hs & Ss).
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

(** r17g: HZ1, DEQs' HZ without its prev_agree half *)
(* s2b            (the flip: DEQs' second conjunct is ZdHzNewU.HZ14; the     's              , way (B)): the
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
  D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks Y) a.
Proof.
  intros L Y S p a ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                    & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _) Ha.
  unfold D17b.DP.Tr2.LibRepP.fp_blks, LibInvD.def_blks. rewrite EW, EP, EH, EB. cbn [LibInvD.oblk app].
  unfold HOOK_HDR, DS6p.ds6p_SIZE in *.
  destruct Ha as [Ha|[Ha|Ha]].
  - exists (ds_self_blk Y), bs. split; [left; reflexivity|]. split; [exact LS | lia].
  - exists ih, bh. split; [right; right; right; left; reflexivity|]. split; [exact LH | lia].
  - exists ip, bp. split; [right; right; left; reflexivity|]. split; [exact LP | lia].
Qed.

Lemma sw_bufs : forall L HA (m3 m' : mem) pv zz Yt S p gh X outp oc no ao cs,
  srep_at m3 L HA pv zz Yt S p gh -> munch (dp_W S p Yt) m3 m' -> wmono psegs m3 m' ->
  LibInvD.def_blks Yt = LibInvD.def_blks X ->
  (forall a, outp <= a < outp + oc -> ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  Z.of_nat (cells_size cs) = oc ->
  ZdStmt2DP.zs_cursors m3 pv 0 0 no ao -> rw_cells psegs m3 outp cs ->
  ZdStmt2DP.zs_cursors m' pv 0 0 no ao /\ rw_cells psegs m' outp cs.
Proof.
  intros L HA m3 m' pv zz Yt S p gh X outp oc no ao cs SAt MU WM DB OBA SZ (C1 & C2 & C3 & C4) OB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPL & EHL & _).
  pose proof (dsk_apart_all pv S p Yt APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & A_zp & A_zh & _).
  unfold DS6p.ds6p_SIZE in *. rewrite EHL in A_zh. rewrite EPL in A_zp.
  assert (DZW : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from (dp_W S p Yt) (pv + o) n).
  { intros o n Ho Hn. unfold dp_W. cbn [disjoint_from]. clear - A_zs A_zp A_zh Ho Hn. repeat split; lia. }
  split; [unfold ZdStmt2DP.zs_cursors; split; [|split; [|split]] |].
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

Lemma frame_sub : forall W lo (sp : word), lo + 48 <= bv_unsigned sp ->
  sub_fp [(bv_unsigned sp + -48, bv_unsigned sp)] (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [lia | exact I].
Qed.

Lemma app_lo_sub : forall W lo a b, a <= b -> sub_fp (W ++ [(lo, a)]) (W ++ [(lo, b)]).
Proof.
  induction W as [|[l h] W IH]; intros lo a b Hab x Hx; cbn [app outside] in *.
  - destruct Hx as (Hx & _). split; [lia | exact I].
  - destruct Hx as (H1 & H2). exact (conj H1 (IH lo a b Hab x H2)).
Qed.

Lemma outside_blks : forall L ids x, outside (ZdStmt2DP.blk_ivls L ids) x -> ~ D17b.DP.Tr2.LibRepP.fp_blks L ids x.
Proof.
  intros L ids x H (b & blk & Hin & Lb & R). induction ids as [|i ids IH]; [destruct Hin|].
  unfold ZdStmt2DP.blk_ivls in H. cbn [flat_map] in H. destruct Hin as [<-|Hin].
  - rewrite Lb in H. cbn [app outside] in H. destruct H as (H & _). lia.
  - apply IH; [|exact Hin]. unfold ZdStmt2DP.blk_ivls.
    destruct (L i) as [bi|]; cbn [app outside] in H; [exact (proj2 H) | exact H].
Qed.

Lemma dpW_sub : forall L pv X Yt S p lo (sp : word) outp oc, dsk_blocks L Yt S p ->
  LibInvD.def_blks Yt = LibInvD.def_blks X ->
  arr_len (ds_head Yt) = ds_hash_size Yt -> arr_len (ds_prev Yt) = ds_w_size Yt ->
  sub_fp (dp_W S p Yt) ((ZdStmt2DP.strm_ivls L pv X ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]).
Proof.
  intros L pv X Yt S p lo sp outp oc BLK DB EHL EPL x Hx.
  apply outside_app_l, outside_app_l in Hx. unfold ZdStmt2DP.strm_ivls in Hx. cbn [outside] in Hx.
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
(** ** deflateParams_stmtP *)

(** r17g (          item 4): the guard's fact at deflateParams' switch on Params' input (pc-inflate's GSN_PA, this
    image's form): the one input the guard settles; Section Params takes it as [GSN_PP] *)
Definition gsn_stmtP : Prop :=
  forall (m : mem) L HA pv z ds level strategy,
    srep_def m L HA pv z ds -> ZArmsD.dslp_params_d2 ds level strategy = false ->
    ZArmsD.dslp_params_c1 ds level strategy = false -> 0 <= strategy <= Z_FIXED ->   (* patch C1 *)
    (negb (strategy =? ds_strategy ds)
     || negb (DeflateParams.cfg_func (if level =? -1 then 6 else level) =? DeflateParams.cfg_func (ds_level ds))) = true ->
    (if level =? -1 then 6 else level) = 0 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 -> ds_sym_next ds = 0.

(** patch C1 (       ): the guard's fact, PROVED. At a nonzero source level C1 not refusing says the sym buffer is
    empty (ZArmsD.c1_false_sym); at level 0, DI's di_sn0 says so (DI from dsk_rdi at gzhead 0, from DIG's normalized
    twin, same level and sym_next, otherwise) *)
Lemma gsn_okP : gsn_stmtP.
Proof.
  unfold gsn_stmtP. intros m L HA pv z ds level strategy SR _ PC STR _ L0 SB LA.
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

  (** the inner deflate(strm, Z_BLOCK) at next_in = NULL:             's deflate_stmtP instance, the stack premise
      lowered by 48 for deflateParams' frame, the model fact on the new state's avail_in (ZdParamsU's ZD_BLOCK, on the
      plain image); ZdDeflCallP.deflate_block_ok discharges it *)
  Hypothesis ZD_BLOCK : forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + (ZdStmtDP.ZD_STACK_P - 48) <= bv_unsigned sp ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      ZdStmt2DP.stk_apart L pv ds lo sp ->
      D17b.DP.Tr2.ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
      ZdStmt2DP.zs_cursors m pv 0 0 outp out_cap ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZdStmtDP.ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      (* E7.0f (E15 M4, ZdStmt2DU r12): the header progress lies inside the current record (ztinv's DEF conjunct holds it),
         and a non-NULL gzhead names a header whose name / comment carry their NUL and whose extra_len fits its
         extra buffer (ztinv's DEF_GZHEAD_NUL / DEF_GZHEAD_XLEN, inline as deflateBound_stmtU) *)
      DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, GzHeader.gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> Z.land (GzHeader.gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      (* r12b (E15 M1's call facts,                    ): the table's representation reads nothing deflate writes:
         the stream and its blocks, the output with the byte below it, the free stack (r9's munch form) *)
      (forall m' : mem, munch (ZdStmt2DP.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
                              m m' -> trep m' t LA HA) ->
      evt psegs
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                        (mkZCall [] out_cap z) Z_BLOCK in
           ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             (ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ ZdStmt2DP.zs_cursors m' pv 0 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                                 CB (Z.to_nat (out_cap - Prelim.zlength (zr_output zr))) junk'])
                        /\ Prelim.zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ cs_avail_in (ds_strm ds') = 0
                        /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 Z_BLOCK) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZdStmt2DP.P_DEFLATE) fc None m (seg_rom psegs)).
  (** r17: deflateParams' switch keeps the RDI text (ZdRdiStmtU's row of its own) *)
  Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
  (** r17g (          item 4): the guard's fact at the switch on Params' input (pc-inflate's GSN_PA, this image's
      form). It is the one input the guard settles *)
  (* patch C1 (       ): GSN_PP is gsn_okP, proved above *)
  (** r17g: the header record's extra field is bytes (ZBLK0's premise; trep's, ZdRdiProj*'s byx lemma at the top) *)
  Hypothesis TBYX : forall (m : mem) t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256)
      (match GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).

  Theorem deflateParams_stmtP_ok : ZdStmt2DP.deflateParams_stmtP srep_def trep.
  Proof.
    unfold ZdStmt2DP.deflateParams_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.P_DEFLATEPARAMS.
    unfold Result.output, Result.prefix. cbv beta iota zeta.
    intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv level strategy outp oc z ds junk SR TR (MI & ST & LOSP & SP16 & RA2 & FRM) SA URO ATL PVI CUR OBUF OCR OBI OB0 OBS
      LVL STG GUARD PD2 PCP OBA SPH PVH2 OBH TRF HDP NXL.
    unfold ZdStmtDP.ZD_STACK_P in LOSP.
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
    assert (SA2 : ZdStmt2DP.stk_apart L pv ds2 lo sp).
    { unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact SA. }
    pose proof (stk_apart_ranges L pv ds2 S p lo sp BLK SA2) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    dp_hide_disj.
    destruct (strm_ivls_explicit L pv ds2 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    assert (ER0 : ZdStmt2DP.strm_ivls L pv ds = ZdStmt2DP.strm_ivls L pv ds2).
    { unfold ZdStmt2DP.strm_ivls. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). reflexivity. }
    pose proof DIv as (WRR & LVR & _).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    unfold DS6p.ds6p_SIZE in *.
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
    pose proof (DS6p.ds6p_strm _ _ _ _ SC) as CSTRM. pose proof (DS6p.ds6p_status _ _ _ _ SC) as CST.
    unfold DPImg.psegs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    (* the blocks apart from the stack, as stk_apart lists them *)
    pose proof SA2 as SAe. unfold ZdStmt2DP.stk_apart in SAe. rewrite ER in SAe. rewrite !Forall_cons_iff in SAe.
    cbn [fst snd] in SAe. destruct SAe as (K0 & K1 & K2 & K3 & K4 & K5 & _).
    dp_hide_disj.
    assert (LOSP48 : lo + 48 <= bv_unsigned sp) by lia.
    assert (SPM : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (rewrite unsigned_lit by lia; reflexivity).
    dp_hide_disj.
    (* the entry: the frame and the state checks *)
    eapply (dpp_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv S (ds_status ds2)
              (Z_to_bv 64 AddrP.f_fa_zalloc_hook) (Z_to_bv 64 AddrP.f_fa_zfree_hook)
              MI ST LOSP48 PV0 PVH PV8 S0 SH S8 PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST
              ltac:(rewrite EST; exact SOK)).
    intros m0 j a3' a4' a5' MI0 ST0 FR0 MU0 WM0.
    pose proof (frame_sub (ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + oc)]) lo sp LOSP48) as FS.
    assert (SAt1 : srep_at m0 L HA pv z ds2 S p gh).
    { eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; unfold dp_hide in *; clear - PVS SS WS0 PS0 HS0 BS0 LOSP;
        repeat split; lia. }
    pose proof (srep_twin16 m0 L HA pv z ds2 S p gh SAt1) as SAtY1.
    assert (URO0 : D17b.DP.Tr2.ArmStmtP.prelro_cells0 m0).
    { unfold D17b.DP.Tr2.ArmStmtP.prelro_cells0 in *. intros a Ha. rewrite <- (URO a Ha). apply MU0.
      change (bv_unsigned (?f a)) with (bv_unsigned (Z_to_bv 64 a)).
      unfold DP.RDriver_iface.PRELRO_LO, DP.RDriver_iface.PRELRO_HI in Ha.
      rewrite unsigned_lit by lia. cbn [outside]. clear - Ha ATL AL LOSP. split; [lia | exact I]. }
    pose proof (cfg_tab_cellsP m0 URO0) as CT0.
    pose proof SAt1 as (_ & _ & _ & _ & _ & _ & SC1 & _).
    pose proof (DS6p.ds6p_level _ _ _ _ SC1) as CLV. pose proof (DS6p.ds6p_strategy _ _ _ _ SC1) as CSG.
    pose proof (DS6p.ds6p_last_flush _ _ _ _ SC1) as CLF.
    cbn [ds_level ds_strategy ds_last_flush set_gzhead] in CLV, CSG, CLF. unfold DPImg.psegs in CLV, CSG, CLF.
    apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSG; [|lia|lia].
    apply CellBridge.cell_ro_cells_C4 in CLF; [|lia|lia].
    assert (CUR0 : ZdStmt2DP.zs_cursors m0 pv 0 0 outp oc).
    { destruct CUR as (C1 & C2 & C3 & C4). unfold ZdStmt2DP.zs_cursors. unfold dp_hide in PVS.
      assert (DC : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from [(bv_unsigned sp + -48, bv_unsigned sp)] (pv + o) n).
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
    (* + 0x84: the arguments and the flush test *)
    eapply (dpp_args _ m0 F fc ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 a3' a4' a5' a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S pv level strategy (if level =? -1 then 6 else level)
              (ds_level ds2) (ds_strategy ds2) (ds_last_flush ds2)
              S0 SH LVL STG eq_refl CLV LVR CSG ltac:(rewrite ESG; lia) CLF ltac:(rewrite ELF; lia) CT0).
    - (* bad arguments: Z_STREAM_ERROR *)
      intros BAD a1' a3''.
      rewrite (dpm_bad _ ds _ level strategy _ CHK eq_refl BAD). cbv beta iota.
      eapply evt_mono; [eapply dpp_ret; [exact ST0 | exact LOSP48 | exact FR0] |].
      intros ms' (E & ST').
      unfold ZdStmt2DP.zd_ret. do 16 eexists.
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
    - (* the flush: deflate(strm, Z_BLOCK), then + 0x140 *)
      intros NLR STR FL LFN a3'' a4''.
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
          apply (gsn_okP _ L HA pv z ds level strategy SR0 PD2 PCP STR); [| exact L0 | exact W1 | exact W2].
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
      { eapply (ZD_BLOCK L HA LA t m0 F fc (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x140))) (Z_to_bv 64 (bv_unsigned sp + -48))
                  gp tp t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 pv) (Z_to_bv 64 strategy) a3'' a4'' a5' a6 a7
                  (Z_to_bv 64 (if level =? -1 then 6 else level)) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv outp oc z ds junk).
        all: rewrite ?SPM.
        - exact (srep_def_tw m0 L HA pv z ds ds2 S p gh DQ R4 RD SAt1).
        - apply TRF. eapply munch_weaken; [|exact MU0]. intros x Hx. apply outside_app_r in Hx. cbn [outside] in Hx |- *.
          destruct Hx as (_ & Hx & _). split; [first [ (clear - Hx; lia) | (clear - Hx LOSP; lia) | lia ] | exact I].
        - exact MI0.
        - exact ST0.
        - unfold ZdStmtDP.ZD_STACK_P. lia.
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
      assert (MUA : munch ((ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp)]) m m2).
      { apply (munch_trans _ m m0 m2); [eapply munch_weaken; [exact FS | exact MU0] |].
        eapply munch_weaken; [| exact MU2]. apply app_lo_sub. lia. }
      pose proof (wmono_trans psegs m m0 m2 WM0 WM2) as WMA.
      assert (DW1 : disjoint_from ((ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -48)])
                      (bv_unsigned sp + -48) 48).
      { rewrite ER0, ER. cbn [app disjoint_from]. unfold dp_hide in *. unfold ZdStmtDP.ZSTRM_SIZE.
        clear - PVS K1 K2 K3 K4 K5 OBS LOSP SPR. repeat split; lia. }
      pose proof (rw_cells_transport psegs _ m0 m2 _ _ FR0 MU2 WM2 ltac:(simpl_sizes; exact DW1)) as FR2.
      assert (DT : disjoint_from ((ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + oc)]) ++ [(lo, bv_unsigned sp + -48)])
                     AddrP.d_configuration_table 160).
      { rewrite ER0. unfold ZdStmt2DP.strm_ivls. rewrite <- !app_assoc. cbn [app disjoint_from].
        split; [unfold ZdStmtDP.ZSTRM_SIZE; unfold dp_hide in PVI; clear - PVI; lia|].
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
      assert (SA3 : ZdStmt2DP.stk_apart L pv y2 lo sp).
      { unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in *. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ2), DB1. exact SA. }
      pose proof (stk_apart_ranges L pv y2 S p2 lo sp BLK2 SA3) as (_ & _ & _ & PS2 & HS2 & _).
      assert (DBY : LibInvD.def_blks (twin16 y2) = LibInvD.def_blks ds).
      { change (LibInvD.def_blks (twin16 y2)) with (LibInvD.def_blks y2). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ2). exact DB1. }
      pose proof SAtY2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZY & _ & _ & _ & _ & _ & BLKY & _).
      pose proof DZY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EPLY & EHLY & _).
      dp_hide_disj.
      (* the cells + 0x140 reads *)
      pose proof (DS6p.ds6p_block_start _ _ _ _ SC2) as CBS. pose proof (DS6p.ds6p_strstart _ _ _ _ SC2) as CSS.
      pose proof (DS6p.ds6p_lookahead _ _ _ _ SC2) as CLA.
      cbn [ds_block_start ds_strstart ds_lookahead set_gzhead] in CBS, CSS, CLA.
      unfold DPImg.psegs in CBS, CSS, CLA.
      apply CellBridge.cell_ro_cells_C8 in CBS; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CSS; [|lia|lia].
      apply CellBridge.cell_ro_cells_C4 in CLA; [|lia|lia].
      pose proof CUR2 as (_ & CAI & _). apply proj1 in CAI.
      assert (EBS : ds_block_start y2 = ds_block_start y1) by ZdTwinU.deq_eq DQ2.
      assert (ESS : ds_strstart y2 = ds_strstart y1) by ZdTwinU.deq_eq DQ2.
      assert (ELA : ds_lookahead y2 = ds_lookahead y1) by ZdTwinU.deq_eq DQ2.
      assert (EMT2 : ds_matches y2 = ds_matches y1) by ZdTwinU.deq_eq DQ2.
      pose proof DQ2 as (_ & _ & _ & BSS1 & LA1 & _).
      pose proof R42 as (_ & (_ & MTR1 & _ & BSL1 & _) & _).   (* r16: no di_live *)
      (*             speed (G08, as ZdParamsU's dp_post): dpp_post's arithmetic premises one sentence each, first in a
         small context (inline lia over the whole context, one after a rewrite in every hypothesis: 3.3 s u in zr14) *)
      assert (PBS : -2^63 <= ds_block_start y2 < 2^63)
        by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2; lia) | (rewrite EBS, ESS in *; lia) ].
      assert (PSS : 0 <= ds_strstart y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2; lia) | lia ].
      assert (PLA : 0 <= ds_lookahead y2 < 2^32) by first [ (clear - EBS ESS ELA BSS1 LA1 BSL1 STR2 LAR2; lia) | lia ].
      assert (PBSS : ds_block_start y2 <= ds_strstart y2) by first [ (clear - EBS ESS BSS1; lia) | (rewrite EBS, ESS; lia) ].
      eapply (dpp_post _ m2 F fc' (Z_to_bv 64 (addr! (AddrP.f_deflateParams + 0x140))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
                u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                S pv (if level =? -1 then 6 else level) strategy e1 0 (ds_block_start y2) (ds_strstart y2) (ds_lookahead y2)
                PV0 PVH S0 SH RCR NLR STG CAI ltac:(clear - PV0; lia) CBS PBS CSS PSS CLA PLA PBSS).
      + (* deflate's Z_STREAM_ERROR *)
        intros E2' a3x. subst e1.
        replace (-2 =? Z_STREAM_ERROR) with true by reflexivity. cbv beta iota.
        eapply evt_mono; [eapply dpp_ret; [exact ST2 | exact LOSP48 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DP.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      + (* Z_BUF_ERROR: input left (none) or window data left *)
        intros N2 NZ a1x a2x a3x a4x a5x.
        assert (SN : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 <> 0).
        { rewrite <- EBS, <- ESS, <- ELA. destruct NZ as [NZ|NZ]; [lia | exact NZ]. }
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with true by (rewrite AI0, (proj2 (Z.eqb_neq _ _) SN); reflexivity).
        cbv beta iota.
        eapply evt_mono; [eapply dpp_ret; [exact ST2 | exact LOSP48 | exact FR2] |].
        intros ms' (E & ST').
        unfold ZdStmt2DP.zd_ret. do 16 eexists.
        split; [exact E|]. split; [exact FRM2|]. split; [cbn; unfold Z_BUF_ERROR; lia|].
        split; [exact MUA|]. split; [exact WMA|]. split; [exact MI2|]. split; [exact ST'|].
        exact (conj (srep_def_tw m2 L HA pv _ y1 y2 S p2 gh2 DQ2 R42 RD2 SAt2) (conj CUR2 (conj OBUF2 (conj OLE2 (conj OBY2 HDP1))))).
      + (* the switch over the normalised twin *)
        intros N2 A0 SZ0 a0x a3x a4x a5x.
        assert (SZ : ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 = 0) by (rewrite <- EBS, <- ESS, <- ELA; exact SZ0).
        assert (CCy : ds_strstart y1 = ds_block_start y1 /\ ds_lookahead y1 = 0) by (clear - SZ BSS1 LA1; lia).
        replace (e1 =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N2).
        replace (negb (cs_avail_in (ds_strm y1) =? 0) || negb (ds_strstart y1 - ds_block_start y1 + ds_lookahead y1 =? 0))
          with false by (rewrite AI0, SZ; reflexivity).
        cbv beta iota.
        eapply evt_mono.
        { eapply (dp_sw_srep L HA m2) with (Y := twin16 y2);
            [exact SAtY2 | exact MI2 | exact ST2 | exact LOSP48 | exact FR2 | exact SS
            | rewrite twin16_len; exact PS2 | exact HS2 | exact CT2 | exact NLR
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
    - (* no flush: the switch on the call's state, over the normalised twin *)
      intros NLR STR NF a0'' a3'' a4''.
      rewrite ESG, ELV, ELF in NF.
      rewrite (dpm_noflush _ ds _ level strategy _ CHK eq_refl NLR STR NF). cbv beta iota.
      pose proof (srep_at_set_strm m0 L HA pv z (twin16 ds2) S p gh (cstrm_of_call (mkZCall [] oc z)) SAtY1) as SAtC.
      pose proof (deqs_set_strm ds (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)) DQY) as DQC.
      pose proof (shape0 m0 L HA pv z _ _ S p gh DQC SAtC) as SHC.
      eapply evt_mono.
      { eapply (dp_sw_srep L HA m0) with (Y := set_strm (twin16 ds2) (cstrm_of_call (mkZCall [] oc z)));
          [exact SAtC | exact MI0 | exact ST0 | exact LOSP48 | exact FR0 | exact SS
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
                                  conj (proj1 W) (conj (proj2 W) (fun L0 => gsn_okP _ L HA pv z ds level strategy SR0 PD2 PCP STR CH L0
                                                                          (proj1 W) (proj2 W)))) SAt')|].
      destruct (sw_bufs L HA m0 m' pv z _ S p gh ds outp oc outp oc [CB (Z.to_nat oc) junk] SAtC MU' WM'
                  (ZdTwinU.DEQs_def_blks _ _ DQ) (fun a Ha => proj2 (OBA a ltac:(lia)))
                  ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r; apply Z2Nat.id; lia) CUR0 OBUF0) as (CUR' & OB').
      split; [exact CUR'|]. split; [exists junk; apply dp_CB0_cons; exact OB'|].
      split; [lia|]. split; [constructor|].
      apply (ZdHdrpU.HDRP_hpk _ _ ds); [rewrite ZdHdrpU.hp_params_switch; reflexivity | exact HDP].
  Qed.
End Params.
