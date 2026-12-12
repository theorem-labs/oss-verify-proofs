(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 126376553c0445ccc5b05053707ebd2a *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the final copy: from +0x14dc to its
   __asan_memcpy [fin_a], and from its crc32 return (+0x15cc) to NAME's body (+0x161c): adler, gzindex := 0, status
   := NAME_STATE [fin_c]. On DGzA_1's kit, the EXTRA head (                     ) and DGzA_9's spill cells. NEW. *)
(* BOTH image (ASan + UBSan; A2 =              ,           ): a re-walk of D6A/DGzA_G.v (template         ) on the
   both code (both-patched.dis e786d02d, deflate at deflate+0x0, frame 256), on seat C's kit and forms of Both/D6A/DGzA_9.
   fin_a runs from the final copy's head (deflate+0x19f4 = f + 0x19f4; the template's +0x14d4 / +0x14d8) to its
   `jal __asan_memcpy` (deflate+0x1aa4; ra = deflate+0x1aa8 = f + 0x1aa8); fin_c from the final copy's crc32_z return (deflate+0x1b78 = f +
   0x1b78; the template's +0x15cc) to NAME's body (deflate+0x1bb4 = f + 0x1bb4). WHAT THE BOTH CODE DOES DIFFERENTLY (the
   OLD / NEW rows are in my note for this text):
   - ONE entry point: the fit test (deflate+0x1574) and the copy loop's exits (deflate+0x19ec) both arrive at deflate+0x19f4; the
     destination offset is a2 = the value of s->pending (= beg at both arrivals; HCRC's beg is the frame cell
     SP + 32, not read here); so the template's second lemma (the same copy from the loop's exits) has no twin;
   - the entry's registers: a5 = (&s->pending_buf) >> 3, a2 = beg, s2 = left, s8 / s6 = the shadow addresses of
     &s->gzhead / &s->gzindex, s9 = &s->gzindex, s5 = the shadow base (the template: S + 56 in s3, beg in s4 / a1,
     left in s11, the shadow base in s2; S reloaded from the frame);
   - UBSan's pointer checks on pending_buf + beg and on extra + gzindex, and its null / alignment checks on the
     gzhead pointer: they close on the kit's `0 < p_pending_buf p` (zrh_PB1), on the record's `0 < G`, `G mod 8 = 0`
     and, for extra + gzindex, on `0 < E` and `E + (extra_len & 65535) < 2 ^ 64` (the record, with an extra
     field): fin_a takes `gzh_extra gzh = Some l` and `ds_gzindex Y <= Z.land (gzh_extra_len gzh) 65535`, which
     its caller (the stage lemma) has;
   - fin_c: strm->adler's address and its shadow address are s7 / s4 (the template: s3 / s6); &s->gzindex and its
     shadow s9 / s6; S + 8 and its shadow come from SPLD's cells SP + 88 / SP + 96; nothing is reloaded into
     registers at the end (D_NAME's live-ins on both are s0 s3 s5 and the frame cells). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DGzA_9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_G () := KReplay.lz_vm "#%0gC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C<!tRZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DeflStgA9DEFL_FR6a!t+n:!u+&A6a4AF6a!w}25Logic3and!vJp!uJ+5FRMSD!t$w4SPL!t#x7SPLD176!vH82eq00C8!{?[PropExec4getrK!|sD!~0>1Z!~%/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!sC=add!tR_8DSLayout6p_strm!t7=div!sC=po!u6=2le!wI@1!s`>t!#4&w<region_facts!v\h8p_wind!u|>3mulC!#7sw9ds_w_size!xwkprev!srkhead!uny<ds_hash!uqm=p_pending_buf!u+y>ds_lit_buf!u-dZ!w,'zp_out!z:<6of_natC!#?T;length!ugy:cs_out_rev!t/y7ds!#4i$!y|ycs_avail!w$$!wtg5zp_in!t|l6ZIface7arr_len!u|y8cs_input!#=g9x00I!v:[4LibA5ExecF7mstepsF!#A~o6Segs6a8s6a_segs!#?`emkst!tpu7s6a_rom!y|_6MemRel9!s7$_outK!~S;4list02!#KI;4prod00K!sFA1!t-B1!#3[yset_status!t/y;set_gzindex!|az!u9%!#4fz:cset_adler!t/zNAME_STATE!yZ=bool00!{7_9!#GK$Tac6reg_inK!t;A2!#D`w5dsh_K!#Pax6dka_fr!u-x9dsh_flush!u2~hiC;!t'h7!#;g$A:HIGHMEM_LO!yQ_7BitsLib2BR!#WixFd!s~yRZ!#JH}!#Km$!#Bh{p!#Cn~!#Jl$!#;ed5cells!#3P;3nat!#Up3!sE21!#CGwge!#E:h;zsl_scalars!swh9zsl!#D0$!{Yn!xM$BlkApi6a:zsl_outA!#`Io!|d,6RZmisc!t&x3CST!v6{5rod!v1z3GDo!|\f6mappedC!#dD7no!#EY<!#i\&2!#84f6BR!#Nac!#U_&;d!|Mj!sw':dsl_array!#F-l9TreeM!s0$tree_len!t{i9dsl_pendA!suh8dsl_SIZE!#h7nRtCellsA9rt_c!s0$!#?jjShadowA4shz!#F7\3D6S3DS68ds6!ur%!#7'f8z!vh'!ubq3shz!syj6StackA8stk_!v`$!xbi5AUB218Ck6aStmt<ck_tabs!t1o!#FX14rwin!t%y!#hM%s_amem!#Gaq8amem_rng!#9#w8!#88$_iC4!#bI%9micromega;ZifyClasses;rew_iff_rev!#8e2Peano2lt!siB5mkrelI!#Bb?0!#cx24Znat5Nat2Z6inj_lt!#r=72eq!#n44!sb-9is_nonneg!ts69SatDivModCZ_div!sP&!sW'!#eZ:>pow_po!t#'!#_-7!#s}$0!sj<:pow!sf+!tg4:ZM!vg,!s_$!xe$!$#L=!#ZA$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#XsA1!sxA=!sx0C!xo<4find!#ml;3fs!#n1,5Lists7ListDef3nth!#<K_@!#GI,_free3ZRF!tY=snd!#}c@;bv_unsigne!#Pof4cellK!us:6Forall02I!t7_!#^V$8sidecond!#_L`!st+c_denot!#`@h3mkE!wZ=app!t5i6NoVals!ssi2F!#c5i3F0'K!xOo5!st_!$,B,4expr0:!stp3!stp2!stp1!wLp1K!$?6?5Instr;branch_!sX&!tNo3!stf6!#EW$01!#DSn!#Jj$Sym6sh0_rd!#?<?2!#>vE8!sJF5!#<rH3!#=dD!t`G3!sJF6!t9E!t\F7!#|V8or!$;?f3rdnC!|pi2ed!#Z|C1!$HP:?!s<26BvBase=bytes_le_to_Z!#73h=symex_read_le!#]@78eq_ind_r!yiI!$9l<6modulo!sF<9mod_small!#LqA9and_morph!sOB6eq_iff!uM9!#NE$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#OCDapp!v@<7div_mod!sG<=mod_pos_boun!sMBneg!sM25!u&%PreOmega1Z;div_0_r_ext!sL>mod!sL'!y:6!#N=:2!yfD5Psatz!#3@7!sO8!sxL4!#3o=3Pol!$FZA3!t6K5!sOK7!vVN!#Mu6!#97+!#71F7!#6fD5!sIE4!#7175False!$R:y8apart_ij!#7L_FillWinMem5!sv$!#N-p:zr_!#]^%!#LVB1!#K`e9scs!#Kan=!tj%_of_rev!#[l73and!u2a!t=,7pins_okI!#FWn0!#=[jvv!u\i8vb_go!#NIk8f!sup7rg!su$I!#Ggl!$?MoDGzA_G:sh_top_leS!|Ef7flat_ok!sqf6sok_ok!#CSJ>Riscv!sE+8store!tXb!x:,>!#CV$!s{'!#7I2!#h2%e!#gHEe!#@9A7!#iA%!#Cu<to_na!#4Ei8!zb&!{Y]!$G4,6acc_in!sqg<rng_acc_litZ!#=[M3!v5_7!v5%F7accs!yQb!sr'8run_accs!#SMe3cfg01!#3Ue5aview!$@vj;entry!$ka$!vQg<!|z$F!#h#%!ude9sym!$mO%!v[g6s!uf$00K!srm!tfg!u]-!#eqf3run!$pu=N00!#iW@5bv_eq!#9Ifregs!#9Ij_reg!#=ujchang!#l+`!st-sr_pi!$/w`!~<'sr_id!vMginv!w?i4s_pc!snf9mem!#Hdd!vF+_log!#]u[7CatExec6wbytes!#\cRZ_to_le_!sc$!#~t9x!#L9a!#rz$>!s7$!$cZ%fl!#DqoKitDA=DI_s!$X,&DC>!t-nGzA_G3FXG4Walk>!t7%!$X5%E!u@u<!t/%adlerD!t,vAF_!yD%_ZD!z7dD!$i|$_!y`0!#_z76!#bI$!ybf:in_franges!v=vframe_keep3D!#6Uh:!$Yz$_sub".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (as          's DGzA editions; proof only) *)
Local Ltac symex_read_hook ::= sh_rd.
(* speed (proof only;          's port of          's DRlA6a_4b edition         ): a shadow byte's address bound, for the
   runs' side goals, and E1.SymEx2Tac.symex_auto word for word with these two shapes tried first *)
Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 256).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 112 bytes (the both image: `add sp,sp,-112`) and
   __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 112 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
(* RETARGET (         , AU): the image range and its shadow by name (DeflKitF6a.DKF's form); the 11-15 literals were the
   11-15 image's *)
Let FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) := ltac:(eapply FRisD; eassumption).

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations.
   The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
(* r2: FRis's bounds are shadow_of terms over AddrAU numerals; computed before lia (11-15 had literals;          's step) *)
Local Ltac shadow_num :=
  repeat match goal with |- context [shadow_of ?x] =>
    let v := eval vm_compute in (shadow_of x) in change (shadow_of x) with v end.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | shadow_num; lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* a spill read whose value is a shadow address: its bound goes through the division (       's DflA6a_1) *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* a disjointness between two of deflate()'s regions (the frame, the state, the pending buffer, the stream): the
   regions' pairwise apartness, brought in only here (each is a disjunction, and lia splits on all of them) *)
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].

(* speed (proof only,          's side_fast as           ported it): the shadow-address bound goals first, by the
   lemmas above; side_closer for the rest and as the fallback *)
Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* a register at the run's end: kept from the entry, or the run's value *)
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the frame cells across the run's frame stores *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)
(*     (2) (         's edit, proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
(* the region band facts (HIGHMEM_LO literal) are not used by the frame disjointness goals (         ) *)
Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.

(* DI, AF and the frame cells across a chain of stores outside the frame *)
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).

(* the frame, the state, the pending buffer and the stream pairwise apart *)
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

(** * The record (deflate()'s call premises over its entry memory) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : gzx_cellsA mem G E N C gzh.
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.

Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* the last-resort apartness closer, with the record's hull apart from the regions (from a 12 <= PBL in context) *)
Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;
  (* one apartness fact at a time: lia splits each disjunction it is given *)
  first [ pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end
        | pose proof (DGZ_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | pose proof (DGF_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA
                        ltac:(pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA); unfold DEFL_FR6a in *; lia)); lia
        | let A := fresh "A" in apartF 1%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 1%nat A; lia
        | let A := fresh "A" in apartF 0%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 6%nat A; lia
        | let A := fresh "A" in apartF 1%nat 6%nat A; lia
        | let A := fresh "A" in apartF 5%nat 6%nat A; lia
        | aparts; lia ].

Local Ltac side_closerB :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | div_lia0
            | apart_closeB ].

(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* BOTH image: the stops of this text's walks: NAME's body (deflate+0x1bb4 = f + 0x1bb4) and the three callees of the both
   EXTRA code (__asan_memcpy, crc32_z, flush_pending: a call on both): the list of Both/D6A/DGzA_9's dgCC. The other
   inner stops of the EXTRA code are listed by the texts that walk to them *)
Definition dgCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bb4));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_crc32_z; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending] [].

Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerB
  end.

(* the record's cells and its 80-byte shadow at a stage memory m, opened *)
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                         | lia | lia];
  clear WG.

(** * Spills into deflate()'s own frame. BOTH image (both-patched.dis, deflate+0x1488 .. deflate+0x24d0): the EXTRA code keeps
    its temporaries at SP + 8 .. 48 (stores at deflate+0x1508 .. deflate+0x1580 and deflate+0x19ec), NAME .. HCRC at SP + 40 / SP + 48
    (deflate+0x1c38, deflate+0x1c4c): all below SPLD's first cell (SP + 56), so the window is [SP, SP + 56): the saved registers
    (SP + 152 .. 248) and the spill cells (SP + 56 .. 144) stay. THE FORM OF Both/D6A/DGzA_9 (ruled          ) *)
Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  SP <= a ->
  a + Z.of_nat (length bs) <= SP + 56 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
Proof using G HH HKW.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 256 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  (* one 8-byte frame cell at SP + k, k a saved-register or spill slot, across a store into the spill area *)
  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   56 <= k <= 248 ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.

(* BOTH image: no SPLD144 cell (strm is SPLD's SP + 144), so the template's frame144_spillD has no twin here *)

(** * DI across a store of s->pending / s->gzindex (DGzA_7's gzindex store, restated for the EXTRA files) *)
Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof using HH. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof using .
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRmE := (BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
                               (DeflKit6a.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9E A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headE UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9E B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).

Lemma BR_st_gzindexE : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using G HH. scalar_headE dsl_upd_gzindexE. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using G HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.

(* DI across a run's stores, outermost first, chosen by the store's address (no backtracking: a mismatch fails at
   once): the state fields by their setters, deflate()'s frame by DI_st_topD (which moves the base memory with it;
   the goal's base memory is an evar) *)
Local Ltac di_peel HDI :=
  lazymatch goal with
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ (wbytes _ (zw ?a) _) _ =>
      lazymatch a with
      | context [sp] =>
          eapply DI_st_topD; [exact HA | di_peel HDI | unfold DEFL_FR6a; lia
                             | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia ]
      | S + 8 => eapply DI_st_statusD; [exact HA | di_peel HDI | reflexivity]
      | S + 40 => eapply DI_st_pendingD; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexE; [di_peel HDI | reflexivity]
      | S + 76 => eapply DI_st_last_flushD; [exact HA | di_peel HDI | reflexivity]
      | p_strm p + 96 => eapply DI_st_adlerD; [exact HA | di_peel HDI | reflexivity | first [assumption | lia]]
      end
  | |- _ => exact HDI
  end.

(* the base memory's moves stay inside deflate()'s frame *)
Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.

(* AF across the stores: the state / strm / buffers (AF_wbytes_ZD) and deflate()'s frame (AF_wbytes_topD) *)
Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.

(* the frame cells across the stores: outside the frame (frame_keep3D), or a spill (frame_spillD) *)
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot. BOTH image:
   the frame is 256 (the template: 336); the bound on k is the template's (the family rule of          ) *)
Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 256 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 256 + k \/ sp - 256 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 256 + k) 8 v.
Proof using HH.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 256 < K /\ K <= sp /\ sp <= 2 ^ 47).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    clear - Hsp HFK HHI. unfold DEFL_FR6a, HIGHMEM_LO in *. lia. }
  clear - Hc Hk0 Hk1 Hb0 Hb1 Hd HB.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(* a spill cell across a run's stores, outermost first: the store at its address, or one apart from it; every
   arithmetic side goal on the one fact SAP alone (in a stage's full context lia crawls: 40 such goals took over
   400 s); at the bottom, the folded cell of the same address and value *)
Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.

(* SAP: the frame against the state and the stream *)
Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 256 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
(* DGzA_9's spill cells at this Section (BOTH image: EXSP0 takes p: its third cell is &strm->adler; this text uses
   EXSP0 only) *)
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S p sp).

(* DI, AF and the kit's region facts of a stage memory, opened (DGzA_7's open_r4m) *)
Local Ltac open_mE HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let HRC := fresh "HRC" in let HRD := fresh "HRD" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  let HGR := fresh "HGR" in let HC := fresh "HC" in
  pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _);
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let A0 := fresh "A0" in let A1 := fresh "A1" in let A5 := fresh "A5" in let A6 := fresh "A6" in
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6;
  let T6 := fresh "T6" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T6; unfold ZRF, zsl_SIZE in T6;
  cbn [nth fst snd] in T6; pose proof (fun x Hx => HGR x (T6 x Hx)) as MZm; cbv beta in MZm; clear T6;
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP.

(** * The final copy: __asan_memcpy(pending_buf + beg, extra + gzindex, left). BOTH image (both-patched.dis deflate+0x19f4 ..
    deflate+0x1aa4; b4_path5 from deflate+0x19f4: 34 instructions, ten branches, every one a sanitizer check that passes; no
    store): ONE head, deflate+0x19f4 = f + 0x19f4, entered from the fit test (deflate+0x1574 `bgeu a3,a0,deflate+0x19f4`) and from the copy
    loop's exits (through deflate+0x19ec); the call's ra is deflate+0x1aa8 = f + 0x1aa8. At the head: a5 = (&s->pending_buf) >> 3,
    a2 = beg (the value of s->pending: the offset of the copy in the pending buffer), s2 = left, s8 / s6 = the shadow
    addresses of &s->gzhead / &s->gzindex, s9 = &s->gzindex, s5 = the shadow base; &s->pending_buf comes from SP + 48
    (EXSP0) and &s->gzhead from SP + 128 (SPLD176). s4 := the shadow address of &s->pending_buf. UBSan checks both
    pointer sums (pending_buf + beg; extra + gzindex: `snez; seqz; xor; bnez`): they close on 0 < pending_buf (the
    both ZRH6a's zrh_PB1) and on the extra record's 0 < E and E + extra_len < 2 ^ 64 (gzx_bufA with an extra field);
    the gzhead pointer's null and alignment checks close on the record's 0 < G and G mod 8 = 0 *)
Lemma fin_a : forall regs m1 m Y (regs0 : bvmap 5 word) beg lft l,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m -> EXSP0 m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw beg -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra gzh = Some l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y <= Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_len gzh) 65535 ->
  0 <= beg < 2 ^ 31 -> 0 <= lft < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x19f4)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1aa8)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + beg)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (E + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzindex Y) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lft
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 13; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRs FRsd HGA HKW HL.
  intros regs m1 m Y regs0 beg lft l HDI HAF HFR3 HX0 P2 P21 P15 P12 P18 P24 P22 P25 EG EX Hgx Hb Hl Hgz.
  pose proof HGX as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  (* both: the extra pointer's check needs the buffer non-null and its end below 2 ^ 64: gzx_bufA with a field *)
  assert (EB : 0 < E /\ E + Z.land (gzh_extra_len gzh) 65535 < 2 ^ 64).
  { clear - Bx EX. unfold gzx_bufA in Bx. rewrite EX in Bx. destruct Bx as (B0 & B1 & _). split; assumption. }
  destruct EB as (E0 & En).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  open_rec HDI m1 m Y.
  apply (cell_mD ROM mem S p zp ds sp K m1 m Y) in Ce; [| exact HDI | apply (DA 24 8%nat); cbn; tauto | lia | cbn; lia].
  clear Ct Ctm Cos Cxl Cn Cc Chc Bx Sn Sc.
  open_mE HDI HAF.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (ds6a_gzheadD _ _ _ _ Hsc) as C56. rewrite EG in C56.
  pose proof (ds6a_gzindexD _ _ _ _ Hsc) as C64.
  (* both: the frame cells the run reads: SP + 48 = S + 16 (EXSP0's second cell); SP + 128 = S + 56 (SPLD176) *)
  pose proof HFR3 as (_ & _ & H176). unfold SPLD176 in H176.
  pose proof HX0 as (X40 & X48 & X16).
  unfold cell in Ce, C16, C56, C64, H176, X40, X48, X16.
  unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  (* both: the pointer checks need the pending buffer non-null: the both ZRH6a's field zrh_PB1 (its 18th of 20) *)
  pose proof HL as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPB1 _ _].
  (* both: the gzhead pointer's alignment check (and a2,a1,7; beqz) *)
  assert (GA7 : Z.land G 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by (clear; lia). change (2 ^ 3) with 8. exact G8. }
  (* both (b4_path5 from deflate+0x19f4, no direction asked): ten branches, every one taken; the ten first reads in order:
     the shadow byte of S + 16, SP + 48, pending_buf, the shadow byte of S + 56, SP + 128, gzhead, the shadow byte of
     G + 24, the shadow byte of S + 64, extra, gzindex *)
  run_genC ([(2, EVar 33%nat); (21, ELit 2147450880); (15, EShr (EAdd (EVar 32%nat) (ELit 16)) 3);
             (12, EVar 36%nat); (18, EVar 37%nat);
             (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880));
             (22, EAdd (EShr (EAdd (EVar 32%nat) (ELit 64)) 3) (ELit 2147450880));
             (25, EAdd (EVar 32%nat) (ELit 64))])
    50%nat [true; true; true; true; true; true; true; true; true; true]
    [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 16)); RVal (EVar 40%nat); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 56)); RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0);
     RVal (EVar 41%nat); RVal (EVar 39%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 80); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63);
     (41%nat, 2 ^ 64)]
    [beg; lft; G; ds_gzindex Y; p_pending_buf p; E].
  (* both: the two UBSan pointer checks `snez; seqz; xor; bnez`: (base <> 0) xor (base + offset = 0) holds *)
  all: try (lazymatch goal with |- Z.lxor (if ?b1 then 1 else 0) (if ?b2 then 1 else 0) <> 0 =>
              let E1 := fresh "E" in let E2 := fresh "E" in
              destruct b1 eqn:E1; destruct b2 eqn:E2; cbn;
              first [ lia
                    | exfalso; first [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1];
                      first [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia ] end).
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-FINA" g; fail end.
  exists R. split; [exact Hms|].
  repeat (split; [reg1 HR Hfr|]).
  fr_weak Hfr.
Qed.

(* BOTH image: the template's fin_aL (the same copy from the loop's exits, one instruction past fin_a's head) has no
   twin: the both code has ONE head (deflate+0x19f4), reached from the fit test and from the loop's exits with the same
   registers; a citer of fin_aL cites fin_a *)

(** * The final copy's crc32_z return (BOTH: deflate+0x1b78 = f + 0x1b78, a0 = the crc): strm->adler := a0, gzindex := 0,
    status := NAME_STATE, on to NAME's body (deflate+0x1bb4 = f + 0x1bb4). BOTH image (both-patched.dis deflate+0x1b78 .. deflate+0x1bb4;
    b4_path5: 12 instructions, three branches, every one a shadow check that passes; three stores): &strm->adler is
    s7 and its shadow address s4; &s->gzindex is s9 and its shadow address s6; &s->status and its shadow address
    come from SP + 88 / SP + 96 (SPLD); no frame store, no frame cell of EXSP0 read. NAME's body reads s0, s3, s5
    and the frame (b4_livein2): the run writes none of them (a0, a1, a3, a4 only) *)
Lemma fin_c : forall regs m1 m Y (regs0 : bvmap 5 word) v,
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 96) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 64) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 64) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v -> 0 <= v < 2 ^ 64 ->
  exists R M m1',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1b78)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bb4)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.DEFL_FR6a)] m1 m1'
    /\ DI m1' M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_status (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_gzindex (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strm Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cset_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Y) v)) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.NAME_STATE)
    /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 13; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd FRz FRzd G HH HKW.
  ltac2:(KReplay.run1z (kr_t_DGzA_G ()) [] "#7Z<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nQ1=g005TS1Bg0062S1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kg007JS1Df4f3f2O<g008hS1E!sY>Q1Df4O8g00:CS1Fg00:^S1G!sF$f5f3O3Q!s<$<8S1H!sn,5flush!sL&O5g00=QS1I!sG%!s;%3O2O2g00>mS1J!u{%?GS1Kf8g00@NS1LQ!w&$A1S1M!vp/Ng00AOS1Og00AkS1PQ15Q1NO2dO3!sx$BNS1Qg00CXS1R!t=$Q!sh&2Q1:!sk%SO1S1TO2S1UO1S1VO3Q!tT$Q1Kf9Q!tJ$!s[$1!s%$!x_$WO1S1XO1S1YQ1OQ!tF&Y!tF&Q!tA$D5S1Zg00DRS1[p,1pO1!tJ-!s%+1!uC+\O1S1]O1!s$%S1^O2S1_O1S1`!ta/:!ta-!si%!ta$aO1S1bO1S1c!ta-c!ta,Q!t\$E^S1dQ1_g00F;S1eQ1N!uS'!tU&fO2S1gO2S1h!t~7!s%A1!s%O!t?&iO1S1j!s2%k!uu'!s$KS1l!s,%mO2S1nO1S1o!vL/;!vL1!x#$pO1S1q!vD-q!vD0Q1dQ1Zp,1S!s\$!}[$rO2S1sQ!v6%tQ!t<%uO1S1v!t</<!yE1]O1S1wO1S1x!t<-x!t</sO1S1y!sj/=!sj-!xC$z!sb-z!sb,f8O1!}%'FXS1{g00G4S1|f9O2S1}g00GRS1~f9Q!xU&rO2S20!|z&Gn!#30B!}o+ra!~b/p,2HHO<Q1F!s%${p,1K!sF$O2S21!s7$!|u$!yq+kO1S22O2S2!~F$S24!sb+Q1|p,1SO2S25!s5$!w=,!yl2!s++X!xr626O2S27Q23O2S28O2S29!t2'~Q1|g00IPS2:!}<%O2!t9%Q!s7'g00J^S2;Q1Ng00K;S2<!uy$O1O2S2=O2S2>Q!u3'?!u3/g00L[S2@!t#3!s7&Q!sc%A!sc+B!sc2MgS2C!sc3!s7&Q!t_'O3S2D!t_-EO2S2F!sz+G!sz2PVS2H!sz'S2I!s}'H!s}+g00QiS2J!sz&!w5$7O1S2KO2S2LO2S2M!vj&NO2S2O!t0/Q!#4{&O2S2P!t'&!#57;iO1S2QO1S2RO1S2S!wu%TO2S2U!t1&VO2S2W!u;2SNS2X!zK$!v8/!s8'!#4y$TZS2Yg00U:S2ZQ1Bg00UZg00W;S2[!vN'!tu$\O1S2]g00XYQ!sA2^O2S2_!vk+`!tS/Z<S2a!tS-~!tS$!s8'g00[GS2b!tH%\_!t$3cO2S2d!t$+eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2Q1FQ24Q2lg00^>S2mQ1=Q1=Q2mQ1AQ1A!s/,!~V$^XS2ng00_fS2op,3RNGg00aAS2pp,2fxfDQ1LQ1;!#7o91!|i-1!s;7!y+$qO1S2r!},7s!s73tQ1OO3S2ufBg00bHS2vO5Q!t['2!t[4!#8\,!ss5w!ss&xf1Q2vO5S2yO4!un%cbS2zg00doS2{g00eOS2|Q1BQ1BO2S2}g00eoS2~!s9%Q1UQ1DO4g00fOS30Q2}O1S31O3S32fCf0O3!xe$!#ArJQ1Df0f1g00foS33g00hPS34g00j2S35fAg00kQS36Q2[fAO1f?O2O2Q1|O2g00m2S37O2!#6@%!#BOB1O8S38!|+'!#BK%1f@!u%&!#BF91O5Q!#BA-1O3O2S39O2Q16Q15O1S3:Q1Jg00nSS3;g00o3S3<f0Q2{Q3!#?I'z!wI%3=!s=1MQ1WO1!sB$!s?41Q1\O1S3>!sG:2Q!s?'30Q3:O1O3!s$%S3?O2g010@S3@O3S3A!#;Z+4f1O2S3BQ1KfFf1O2O3!#G2$i201rpB11!#:v$!s$%i213m1'pB0121O2i221M!s3$!sB$31R!s3$3O2f0!|{%!}+$9Q2kQ!}#@Q2nQ!|u'!{;+HQ2ufF!z_$Q!z_&Q2zQ32fG!yo[Q33Q34Q35fEQ!y[%EO1fC!y[+Q!yV,!y16DO3Q!xX$3:Q!vb+!vY%J!vY/!vT3!vM'!vH'!vC/!v:$1FQ2?Q2j!vCVLQ2ufJ!vC7K!vCeI!vC&IO1fG!vCJH!vC=N!vC[!v:$1FQ2BQ2i!vCVPQ2ufN!vC7O!vCeM!vC&MO1fK!vCJL!vC=R!vC[!v:$1FQ2GQ2h!vCVTQ2ufR!vC7S!vCeQ!vC&QO1fO!vCJP!vC=V!vC[!v:$1FQ2OQ2g!vCVXQ2ufV!vC7W!vCeU!vC&UO1fS!vCJT!vC=Z!vC[!v:$1FQ2WQ2f!vCV\Q2ufZ!vC7[!vCeY!vC&YO1fW!vCJX!vC=^!vC[!v:$1FQ2`Q2e!vCV`Q2uf^!vC7_!vCe]!vC&]O1f[!vCJ\!vC=b!vC[`Q2eg010`p!#Rpd!#M9$D!#Kz%Dp,1KO2O2g012;!t,^AO<Q1~!sw+g013X!t|j!sO'O2S3CQ1{!s6'Q1M!#\I$3DO2S3E!tD$57!u;cFQ1{g016TQ!#_w%!uH%S3F!vR$!s9$Q!#]-/XO1S3GO1S3HO2S3IO2S3JO2f^!z9Qcfbfa!tP$g017nS3KQ2o!#M/<!#Kg3!s%&w!#Km13L!s71!s;%MQ!#^y;1Q3LO1S3N!s\5O!t]<!sT7Pg0195!ul>O6S3Q!v:1Q2LfcfbO;!u}%:MS3R!vbNdfcg01;eS3SfbO1g01=ES3T!s2&>cS3UfbO1Q2[fbO1O!#Xz$JQ1BQ2<!s?%!#YP'3!sB-D!sB%D!sB-!s?%J!s?%!#WP&!#gO$O2!#4wUiQ2ufg!#4w6h!#4wdf!#4w%fO1fd!#4wIe!#4w<k!#4wY!{8%3MQ3OQ3PQ!xj7efd!xj$Q!xePgffQ3SfeO1Q3T!s,%U!s,$2[fe!xV4e!xV>e!xV;e!xV8!twShfgQ3Sff!tw%!s,$U!s,$!wc%!tw2f!tw>f!tw;f!tw5!zMVmQ2ufk!zM7l!zMej!zM&jO1fh!zMJi!zM=o!zM[!x$OjfiQ3Sfh!x$%!s,$U!s,$2[fh!x$4i!x$>i!x$;i!x$5f1!ttQlfkQ3Sfj!tt%!s,$U!s,$!w4%!tt$g01@AS3VQ2ofl!#h2'Q1MQ13O1g01AJS3Wg01AiS3XO1Q2bQ1BQ3SfkO1O2g01BHS3Y!s:/O7!w|$!sy'!#h+&1NQ3W!s%$X!#8`$Z!sr'T!s^%Q!sm&T!sm8C!sm-!s`+U!s`1U!s`-g01C`S3[!se%!#fq&!vH&1SQ2[!sS$6!sQ%E1S3\!sQ$!sH$!sD'!#`O$1F@S3]!sA2!#o2$1GcS3^!wZNmfl!sh'<g01I?S3_!sL$!v]&!uu&!uB&!sQ'5!{%,!}wXrQ2ufp!}w7q!}weo!}w&oO1fm!}wJn!}w=t!}w[!y@$n!{&4!z1'!zx,m!yJ/!s5&!z+/o!zs1!zf-n!zf1n!s`6!zf:!s`0U!s`0!za$o!za9n!za&Q!z\%o!zA+n!z\&Q3]!s<2!x<$!zRPpfo!sc'<Q!zM-n!zM%!s,$!u%$!sL'!zM1!ut+p!vV<o!vV1o!vV3p!vV<!s`0U!s`0!vV$p!vV9o!vV1p!v@+o!vV-!s<1!vVUqf!sc+!vV0o!vV%!s,$!u%$!sL'5!}{`vQ2uft!}{7u!}{es!}{&sO1fq!}{Jr!}{=x!}{`r!y_<q!y_1q!y_3s!y_<r!y_1r!y_3s!y_9r!y_1s!yI+r!y_-!s<1!y_Utfs!sc'!y_0r!y_%!s,$!u%$!sL'5!}57t!ur<s!ur1s!ur3t!ur9s!ur1t!u\+s!ur-!s<1!urU!{9$!sc%!ur0s!ur%!s,$!u%$!sL'5!|Q^zQ2ufx!|Q7y!|Qew!|Q&wO1fu!|QJv!|Q=|!|Q`v!x{<u!x{1u!x{3w!x{9v!x{1w!xe+v!x{-!s<1!x{Uxfw!sc'!x{0v!x{%!s,$U!s,$!sL&5!{m0!u6$x!u69w!u61x!tx+w!u6-!s<1!u6Uyfx!sc'!u60w!u6%!s,$U!s,$!sL&5!{1\~Q2uf|!{17}!{1e{!{1&{O1fy!{1Jz!{1<p+01A!{4[!xB$z!xB9y!xB1{!x++z!xB-!s<1!xBU|f{!sc'!xB0z!xB%!s,$U!s,$!sL&5!zP-!tf$|!tP+{!tf-!s<1!tfU}f|!sc'!tf0{!tf%!s,$U!s,$!sL&5!z$Yp+01CQ2u!x4$!z-6p+01B!z1dp+01@!z4%!s1$O1f}!z7J~!z7@E!z7[!x%$~!wk+}!x%,!to$!s?+~!x+W!vk$!uj%!si&!x20~!x2%!s,$U!s,$!sL&5!yp+!tT$A!tT'!vR&!tWYB!xI&!sl+!tZ/!s:&Q3T!s0+U!s0'!sX,5!yp[G!yp&E!yp:F!yphD!yp,DO1!uj$!ysIp+01C!yv@I!yv[!x/$C!x//B!x/[E!uZ%!sl%C!x/6C!x/+C!x/+C!x/+C!x/&!tHVF!tM$!vy,!tH4D!tH+D!tH+D!tH+DO1O5!yOYK!yO&I!yO:J!yOhH!yO,H!yO%F!yOMG!yO@M!yO[!wiRH!tY$!u;&F!wi$1Fg01JXS3`!uO&Q1F!s{&!s6+Q2zg01L6S3a!t2A!t$&GO1O8!wW$!sj%3!t4%MOS3b!vh&Fp,1KO3Q1<g01NYS3c!v2$@!u@%f0O1g01O2S3dQ1?O1S3eO3O1S3fQ!sP+!xG$1O1Q!sB%!v[%i241x!v`$4!v\%!zB2H!zB+H!zB+H!zB+H!zB]O!zB&M!zB:N!zBhL!zB,L!zB%J!zBMK!zB@Q!zBW!sT%f0Q!yU%J!yU2K!yU'Q!yPJJ!yP'L!u#'1FQ!yK%K!yK/Q!xw2M!xw4!xr0!tb/L!tbSK!tb'!se&!tb-L!tb?N!tb>!zT2L!zT+L!zT+L!zT+L!zT]S!zT&Q!zT:R!zThP!zT,P!zT%N!zTMO!zT@U!zT_!xc,N!xcSN!xc'P!tr'!xc+O!xc?Q!xc?!tPPO!tP'Q!vv%!tP-P!tP?R!tP<!z32P!z3+P!z3+P!z3+P!z3]W!z3&U!z3:V!z3hT!z3,T!z3%R!z3MS!z3@Y!#5a_!xQMQ!xQ'!wV$R!xQ/S!xQ?U!xQ=!sg+T!sg?V!sg:!y82T!y8+T!y8+T!y8+T!y8][!y8&Y!y8:Z!y8hX!y8,X!y8%V!y8MW!y8@]!#;s`!wh$V!wh?Y!whIW!wh+W!wh+W!wh+WO1O5g01OT!$0,B!tA$!vG$fb!#DC&P_S3g!s_/!sK%!wJ'!vt$8!sQ%R0S3hQ2o!sH,!sD$4!sD%S@S3i!wL&!s8%T]S3j!sV-p!sV,!xs$!to'+01Y!{|/!t&$g01UlS3k!s?0!$fd,L!vo8[!#>`?!s$'!sx$!uk4Z!uk/Y!uk$Q!uf+Z!uf'Y!#Uj%!ua$Y!#9g$!u\+Z!se,!u\7Z!uC/!$ly$!uW1Z!uWD\!uWF!}dY`!}d&^!}d:_!}dh]!}d,]!}d%[!}dM\!}d@!$GFZ!xx5\!xx/[!xx2]!xx'\!xx/\!xx2]!se'\!xx8]!xd/]!xx6]!xxD_!xxG!u//^!u/']!u//]!u/2^!u/']!u/8^!ts/^!u/6^!u/D`!u/D!{#Yd!{#&b!{#:c!{#ha!{#,a!{#%_!{#M`!{#@f!{#[!xP'`!xP'_!xP/`!xP2a!xP'`!xP8a!x</a!xP6a!xPDc!xPE!tl+a!tl2b!tl'a!tl8b!tX/b!tl6b!tlDd!tlB!z<Yh!z<&f!z<:g!z<he!z<,e!z<%c!z<Md!z<@j!z<[!x5$c!x52e!x5'd!x58e!wy/e!x56e!x5Dg!x5C!t]/f!t]'e!t]8f!tI/f!t]6f!t]Dh!#WB@!yjXl!yj&j!yj:k!yjhi!yj,i!yj%g!yjMh!yj@n!yj[!w~'h!w~'g!w~8i!wj/i!w~6i!w~Dk!#\BB!tB3j!t-/j!tB6j!tBDl!#V=>!y@W20!y@&n!y@:o!y@hm!y@,m!y@%k!y@Ml!y@?22!y@Z!wc2l!wO/m!wc6m!wcDo!#ZzA!sn%n!t&6n!t&C20!#U%<!xeX4!xe%22!xe923!xeg21!xe+21!xe%o!xeL20!xe@6!#3#Zb!t&$!wK521!wKD3!#YND22!slD4!#Ti:!x7X8!x7&6!x7:7!x7h5!x7,5!x7$23!x7M4!x7@:!x7`4!w5D7!w5:!xa%!%3,B!vy$!#Wm&W:S3l!sz$!#WO&XXS3m!#9h$27p!#V{$YlS3n!#Gm%!sB+!$P9+2=!sB5@!sB>!%@C'E!sB5!uq-!sB3!$4s&g01[6S3o!sG%!%7\%{!%>0+f1O2S3p!%>G$f2!s5%qQ2_O2S3r!%Cl$f2O2S3sg01\DS3t!t2&<f4f3O4!vr%S3u!v{+000i254len'!w1$5i262P!s2%!$XR%]WS3v!tz,!%PO&DO2S3w!s6$!wD$O2S3x!u0$g01^nS3y!wD,!uB-a!uB0zQ1{Q3qQ2dO2S3{Q!th1!t`%!tZ/`QS3|!wk5!~x%|!w05!s?1!%Ap'2^O3!vM%Q2cO2S3}!sK&8!to,Q2c!{P'!{J,!s$3!~fY=!~f&;!~f:<!~fh:!~f,:!~f%8O!~fL9!~f@?!~f[!}H$9!#Jd%!{g':!#8/$!}>3:!}>>:!}>>:!}>>:!}>>:!%I7+!}913pQ3rQ3sQ!|]+?!|]1~!zs>Q!|J+:Q3wQ!|1&Q!|+%:!|+/3zQ3{Q!ssB|!v853!s?0!{c9:!{c3!{X+;!{XS!vQ/;!x$9;!x$>;!x$>;!x$>;!x$>;!x$M@!x$040!x$H;!x$5;!x$5!ssB|!v853!s?0!x$9;!x$<<!x$P!#4XXA!#4X%?!#4X9@!#4Xg>!#4X+>!#4X$<O!#4XK=!#4X?C!#4XZ!yr'=!{I9>!{I>>!{I>>!{I>>!{I>>!{IMC!{I11!{IH>!{I5>!{I61!{IE>!{I;>!{I;>!{I<?!{IQ!vO/?!wg>?!wg>?!wg>?!wg>?!wgMD!wg12!wgH?!wg5?!wg62!wgE?!wg;?!wg;?!wg<@!wgN!#40XE!#40%C!#409D!#40gB!#40+B!#40$@O!#40KA!#40?G!#40bA!{0>B!{0>B!{0>B!{0>B!{0MG!{013!{0HB!{05B!{063!{0EB!{0;B!{0;B!{0<C!{0O!vM/C!wI>C!wI>C!wI>C!wIMH!wI14!wIHC!wI5C!wI64!wIEC!wI;C!wI;C!wI<D!wIL!#3QXI!#3Q%G!#3Q9H!#3QgF!#3Q+F!#3Q$DO!#3QKE!#3Q?K!#3QbE!zj>F!zj>F!zj>F!zjMK!zj15!zjHF!zj5F!zj65!zjEF!zj;F!zj;F!zj<G!zjM!vK/G!w'>G!w'>G!w'ML!w'16!w'HG!w'5G!w'66!w'EG!w';G!w';G!w'<H!w'J!~mYM!~m&K!~m:L!~mhJ!~m,J!~m%HO!~mLI!~m@O!~mcI!zL>J!zL>J!zLMO!zL17!zLHJ!zL5J!zL67!zLEJ!zL;J!zL;J!zL<K!zLK!vI/K!ve>K!veMP!ve18!veHK!ve5K!ve68!veEK!ve;K!ve;K!ve<L!veH!~1YQ!~1&O!~1:P!~1hN!~1,N!~1%LO!~1LM!~1@S!~1cM!z->N!z-MS!z-19!z-HN!z-5N!z-69!z-EN!z-;N!z-;N!z-<O!z-I!vG/O!vGMT!vG1:!vGHO!vG5O!vG6:!vGEO!vG;O!vG;O!vG<P!vGF!}MYU!}M&S!}M:T!}MhR!}M,R!}M%PO!}MLQ!}M@W!}McQ!yhMW!yh1;!yhHR!yh5R!yh6;!yhER!yh;R!yh;R!yh<S!yhFg01al!xdC!%jmCg01cOS4<!$Y=&2S4=Q1FQ4<!#f=&2S4>!s8%!uW02S4?!s='!&?V/4@!s='!#AY,2S4A!s='!v'-2S4B!s=&!xU/2S4C!sQ$!v=/2S4DO2S4!ss$FO2S4GO2S4HO2S4IO2S4J!#4;$4=Q4J!|}YZ!|}&X!|}:Y!|}hW!|},W!|}%U!|}MV!|}@\!|}Z!vR%1FQ4>Q4I!v[Y^!v[&\!v[:]!v[h[!v[,[!v[%Y!v[MZ!v[@`!v[[!vR$1FQ4?Q4H!v[Yb!v[&`!v[:a!v[h_!v[,_!v[%]!v[M^!v[@d!v[[!vR$1FQ4@Q4G!v[Yf!v[&d!v[:e!v[hc!v[,c!v[%a!v[Mb!v[@h!v[[!vR$1FQ4AQ4F!v[Yj!v[&h!v[:i!v[hg!v[,g!v[%e!v[Mf!v[@l!v[[!vR$1FQ4BQ4E!v[Yn!v[&l!v[:m!v[hk!v[,k!v[%i!v[Mj!v[?30!v[[!vR$1FQ4CQ4D!v[X32!v[%30!v[931!v[ho!v[,o!v[%m!v[Mn!v[@4!v[[CQ4Dg01dg!#CE]H!%qs&!s%%ZO1S4KO1S4LO1S4MO1S4Ng01fES4Og01g0S4PQ4!%rQ&4NO1S4QO1S4RO!&VZ$M!&MP$4!&^>$8O1S4TO2S4Ug01gHS4Vg01gmS4WQ1BQ4PQ2YQ1~g01hLS4XQ4NQ4Sg01hnS4Y!sH$SO2S4ZQ4RQ4TQ!s:&!sw$[O<g01iHQ2!t>$\!&4d%2]O2S4]g01imS4^!#D?+1gO2S4_Q!&[5%|!s7&`!s4'd!sQ3aO!#}c/S4bg01j^S4cQ1NQ22O2S4d!$?l%1NO2S4e!tR'2!v'&|Q23!sl3f!t?'!sY$gg01kFS4hg01kbS4i!t&%f1O3pB0000i272Ha!xe$7S4jQ4gQ4h!t6'!t'/!sF$kQ!tl%1fO2S4lQ!ta+1f!ta+!uT%m!td1n!t#&!tO%1f!tO,!tI'o!sH'`!tA1p!tA&3HO2S4q!tA,3H!tA+3I!u|3r!t>03H!t>5s!ua0!sh0!sF$tQ4^Q1_!uE&u!u^'_O2S4vQ!xF,h!tI3wQ4!$oy$!s`%xQ25!sU-d!sA-y!sa3z!tB$!&j`%4{!sZ'sO2S4|!sk-t!s_3}Q4!$q%,!se%~Q2I!tG/!sF1!sh250!tI$RQ2M!%uW&O2S5!sr&5!&=?$|Q5!s<$3!s}05!sw94!sw'U!sw/5!sw&6!sw'5O2S57!sw1!sK'8!sz39!sz'7!sz/:!sU&;!sz':O2S5<!sz1!sK'=!sz3>!{9'rO2S5?!{9-r!|t,0!s\3@!{61r!yv45A!|Y10!yv25B!y=%G!tf&C!sO%p,1GO2S5D!yI2G!w&8E!v-&1Z!sI%!&;^'bO1S5FO1O1S5GO2!vL/H!t?&I!vL'HO2S5J!vL1H!t=8KQ30g01lFS5LO1g01m2S5MQ!s3'RS5NQ1B!s3$n0S5O!s3+NS5Pg01o2S5Q!s;'o]S5Rg020<S5SQ5Sg020\S5Tg021<S5UQ1Bg021gS5V!#7O'5Wg022JS5XQ!s<&TO2S5YO4g0231S5ZO7g023QQ!t6&Q5!sG$[g0243f0f2Q4YQ3;g024eS5\O2S5]Q1J!s9%5Ef0f2O2Q5\O3dg0261Q1BQ1|f1O3O4S5^i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q4Uf0i2;7__arith!s<$;i2<7__sat26!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>i2?!s7&9!s7$?i2@!s7%30!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7%4!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N4cstr!s4$NO4O>Q3b!#?u$g026PS5_!#^F$g026mS5`Q2}Q4Ng027Ip,1K!#@B$!#@#$!#@G,O6S5aQ!&iv+|Q1|O4S5bO4S5cO3g028[S5d!sF&5cO3O3Q1<Q1!&J3$!#=e%g0298S5eQ1;f0O2S5!#;Q%5fQ!#Y%$S5gp+01Lf1f2f1f0O2O2i2O2HxpB012O!s+$4Q1<Q5g!$^,-3!$c&1!sQ$!$^,&l!#D4,p+0!#Eb$!#E`&H!#C++!&ig,!sM$!&ij0!s9%!$a6%!sv03p+031!svD3!sv53O3!#goY39!#H:%7!#H:98!#H:f36!#H:'36O1p+034!#H:K35!#H:?;!#H:Y!w?-5!vb&!w?B6!w?56!'%&$!s]@7!s]57O3!wtY!$]=%3!$]=93!$]=g3!$]=+3!$]=$3!$]=L3!$]=?3!$]=Z!v~>9!v~5:O3f!$h1$29bS5!%0u%3;Q1ZQ3wQ1MQ2S!#=1$iQ4R!'0%'!#JM,MQ19!sH%j!#=S%k!'0'$5lO5Q1FQ!s{5rO2S5mQ4RQ5j!sJ;!#>l&2rO1S5nO1S5oO1S5pO2S5q!tZ/!#F2$!&z/,2q!&Sf%5r!tg%!#F2%5!'1l%5u!tC:5GO2S5v!tg$s!tgC1p!t2%wO1S5xO2S5y!td%!t^$!#>:$z!sk;^O2S5{!u<,5z!tq&|!tq&}!tMD2Q3>!&VH'5~O2S60!wi9!tZ$6!#GT%62!t0%63!t0:2!sT$4Q4RQ61!tTF!'7^%65!tY$2S66Q4R!&]$'!sfF1!#S0$67!&Xh'2S68!xP75F!sC%9!uA&:!uA&;O5!t2;5o!sx'<!sx$!v2&!&=D0!s$'!tz0<Q!{Y%!{,4<Q!zz:<Q!zW%!yv4<Q!yk:<Q!yK%!y?4<Q!y4%!xv4<Q!xT%!x,4<Q!wz:<Q!wX?<Q!w1%!vb1<Q!vME!#7=XB!#7=%@!#7=9A!#7=g?!#7=+?!#7=$=O!#7=K>!#7=?D!#7=Y!vz+>!yn;?!yn;?!yn;?!yn;?!yn;?!yn;?!yn;?!yn;?!yn@?!yn8?!ynG!sm/@!v2;@!v2;@!v2;@!v2;@!v2;@!v2;@!v2;@!v2@@!v28@!v2D!|xYF!|x&D!|x:E!|xhC!|x,C!|x%AO!|xLB!|x@H!|xcB!yS;C!yS;C!yS;C!yS;C!yS;C!yS;C!yS;C!yS@C!yS8C!ySE!sk/D!uo;D!uo;D!uo;D!uo;D!uo;D!uo;D!uo@D!uo8D!uoB!|BYJ!|B&H!|B:I!|BhG!|B,G!|B%EO!|BLF!|B@L!|BcF!y8;G!y8;G!y8;G!y8;G!y8;G!y8;G!y8@G!y88G!y8C!si/H!uT;H!uT;H!uT;H!uT;H!uT;H!uT@H!uT8H!uT@!{dYN!{d&L!{d:M!{dhK!{d,K!{d%I!{dMJ!{d@P!{dcJ!xu;K!xu;K!xu;K!xu;K!xu;K!xu@K!xu8K!xuA!sg/L!u9;L!u9;L!u9;L!u9;L!u9@L!u98L!u9>!{-YR!{-&P!{-:Q!{-hO!{-,O!{-%M!{-MN!{-@T!{-cN!xZ;O!xZ;O!xZ;O!xZ;O!xZ@O!xZ8O!xZ?!se/P!tv;P!tv;P!tv;P!tv@P!tv8P!tv<!zPYV!zP&T!zP:U!zPhS!zP,S!zP%Q!zPMR!zP@X!zPcR!x?;S!x?;S!x?;S!x?@S!x?8S!x?<g02:jS6=g02;KS6>g02<YS6?!s_&Tg02=eS6@!x5$g02>oS6AQ1BQ2{Q1Bp,1S!s0%Q1U!s9'!tf%!s='!#_l&!sC%+03QQ30Q!&LF$!s$'g02?LS6B!s0$@YS6Cg02AbS6DO4S6EO3S6Fg02BlS6Gg02D:S6Hg02EHS6Ig02FVS6J!$4:0!s%g4RO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6!sN$SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fg02GdS6gQ1^!#`_$h!$1_$6iQ1m!u$$XO1Q6gQ1|O1O4S6jQ2{Q6>Q6GQ6JQ!sv%kQ5x!y4$I!s:$!t7$lQ6gQ4T!s{%mO4S6n!s`%g02I2Q5\g02J@!t$'!t0/o!sN+K2S6pg02L@S6qQ6H!t/$!t#$1!#hR$6r!t|&sQ1mQ1!'@e$!'tf$6tO3S6uQ6qQ6fQ1^Q5~O3S6vO2S6w!u:-s!u^:x!sJ'!t]&Q6p!sr$!ub$!sr%y!s7$lQ4TQ5pO3S6zO2S6{!sV-yQ!t?%|!t?-kQ1^!vK'HQ6m!u8&}!tK$mO1S6~O2S70O4S71!tJ1}Q1mQ!uO$72Q!t<$73!sH,72!t<%74!t<-}!uU975!uU,30Q6>O1O3S76O3S77O3S78O3S79O3S7:O3S7;O3S7<O3S7=O3S7>O3S7?O3S7@O3S7Ag02MLS7B!~='!}V-TQ1_frQ4\Q4]Q4_Q4bQ4lQ4nQ4oQ4pQ4dQ4fQ4jQ4kQ4qQ4rQ4sQ4tQ4uQ4wQ4xQ4zQ4{Q4}Q4~Q50Q52Q54Q56Q59Q5;Q5>Q5?Q5@Q5AQ5BQ5CQ5EQ5IQ5KQ4^!#ln'7!$08%Q5!vR$!$07,5|O!$-o07Ep-0Q1BQ30Q5LO1Q!$-k'2NhS7FQ1Bf1O2S7GQ!$-k'2OFS7H!$,V+RQ5S!s%$Tg02OjS7I!sB7Q5P!s=9UQ1B!$-j%1|O2S7Jg02PNS7Kg02Q5S7L!sA$3O2S7MO4Q5ZO7S7Ng02QXS7O!s{7f3O6S7PO7S7QQ3dQ5SO1Q7NO8Q5[Q5^pB21!$,N%!$'I$:i2P4__x1pB012Pi2Q4__p!s4%QS7R!vB&1!'LX%f0O2S7S!v7%T!s:&1!vx-12P!s+$QS7Uf0Q2V!y7+p+03@O!$'{$;i2R!$+4$9!$,B$Ri2S!s7&!tl%Si2T!s7&!tw%Ti2U8!s7$10!$,C$Ui2V!s8'!$,D$Vi2W!s8'!$,E$Wi2X!s8'!tI%Xi2Y!s8'!$/A$Yi2Z!s8'!$/B$Zi2[!s8'!$/C$[i2\!s8'!u$%\i2]!s8'!u%%]i2^!s8'!u&%^i2_!s8&1!u&%_i2`!s8'!u&%`i2a!s8'!u&%ai2b!s8'!u&%bi2c!s8'!u&%ci2d!s8'!u&%d!s+$N!}5~!}5;7CQ7E!|T3Q!$8<%!|J'!{jA7JQ!$7\'2TO2S7V!{U&!zu;!$<j&TO2f!vy%;!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!tA%_!s+$`!s+$a!s+$b!s+$c!s+$!w92^Q!#vW&7W!#3{%69O2!#41+6:!#412X!wo'!$?K$MQ65O1S7YO2S7Z!$?S+7YO!$Gf'eQ1N!s7$S7[!su3\!$?^/7Y!$?^37]!$?^/!sh0!sF$^!yJU^Q!#~^&7_!#6j&s!um/5!$Eg27`!#87]!$%[%7a!t+'j!t:0k!t:3b!w_$!#}S%7c!wQ'1!w_02!s\3d!{<%p-0!#8s8Q!#8d+Q!#8_;R<S7e!{\8!#8v97P!|5@g02R`S7f!|@$MQ7VO3S7gQ7K!#9:&mO2S7h!|H&O7!t5<!#9084O6S7i!}_BgQ7Kg02SCS7j!#:\,NO2S7kQ10Q3G!#?G$l!tU+O7!#:#'!t&EQ!s}%!sr%65!sr%m!sr'!#:d;!#:\$!#:T$i2e4__p!#M]$e!x1+g02SfS7nQ1Ff1!xg$Zf0!#3t%o!vZ$O2Q1Ff2Q1{Q7oQ!#_=$O!+/`%f1!sQ&p!|D3!#;6%!s+$ef0!sU$!']O:!s%;1!s%R!se2S!$-F'7qO1S7!+,@5!s$QS7!'9p+O2Q2P!s4+fpO!#9x$!#6m~!#6m9i2f!#;:&!#=+$fi2g!s8'!#=+$gi2h!s8'!y7%hi2i!s8'!yC%ii2j!s8&2!#91$ji2k!s8'!#=+$k!s+$!#<<~!#<<@!#3xA!#E=U7M!|l$!#3C&!}n&^O2S7tO3S7u!#E6'v!soBuQ5XQ7g!#3m+!}J@!#Dl'f0!}$%!tB%wO2S7xQ1~Q7wQ7o!#XU$112Pf0!z8,1S7y!sr$!#=r~!#=r?O:Q2mQ5M!&sB$7zQ7z!uD$JQ1>Q7zO1S7{g02T@S7|!#M%%U!+I_&2UFS7}Q!#XI$WQ!#XDaR!#XD4Q6BO3Q6CQ6DO4S7~Q6iO!$9T$O!'Po'O4g02VPS80Q7zf0O2S8!'Zp'g02W2S82f0O1Q7}Q7~!#PF'2O3S83O2i2l2bs!x8$lO2eQ!#Zv+Q6EQ6jO4eQ6=Q6>Q6FQ6nQ7@g02WoS84!#P/+ZQ1UQ5xO2S85Q4RQ5zQ5zf5g02YCS86Q1BQ5z!uk$J!s2%f0O3i2m1z!tF$m!};~!};_!|3A!|v+YO3S87g02YaS88Q87!#FWA!|D-!v,$!|B$4TO2S89Q89O3!|5'p,1SO!#4\$!|,~!|,Ag02ZHS8:!x/$eQ1NQ2;Q4TQ2Y!#^;$8;O2S8<O2S8=O2g02ZhS8>Q5zQ8=Q4OQ1FQ7DQ1~!s8%O2S8?!#i?$!s<+!s|/!u|%@O2S8AO2S8B!sy$[KS8CQ7DQ8?!s+$Bg02\4S8DQ7!s%$4Yp-0Q7DO2O3Q4!#5M$BQ1~Q1Bf!#G>$4!s4%!{x%\ZS8EQ1~!$T:%1i2n1y!sM$n!sS%S8F!{%%!$m#%5zO2S8GQ8=Q8Ag02]8S8H!t4'!s%/e!t@0!s19e!sS&!t%$g02]^S8I!tj+^AS8JQ1e!tj&4O2i2o1m!sc$oi2p1!tq%pQ1NQ1N!tn&1NO2Q8<Q8@Q!tf82;!tfE!sJ$!tf+Q!ta'Q8JQ2;!t\,!tW%!tR&!ww$Q4[Q8;Q4Tg02^eS8KQ!$q2$!tI&YQ2Y!tA:4W!t;&2Yf0O!#j<&4S8LQ!$qE%[O<S8MOBOBS8NO<O6!#3/~!#3/3!#Nq$!zL%O!#Ni+8@!#Ni'8A!#Jt18P!#N^/8@!#N^38Q!#N^/!sh0!sF$R!#>dNH!#KBON!#5$J!#TT$6O2S8SO3S8T!#I,21kO1O3S8U!#?9&8VO7S8W!#\~+!#@NVJQ7K!#6=+S8X!sVA87Q5X!te-;O3S8Y!#K[+8!#@EG7S!#JH+!uh$Z!+S9$8[O2S8\!#^V'!#J@$!#4O$]O2S8^Q1~Q8]Q!#rF$!#JM-!#7`$p+03VO!#[7$!#7e~!#7e>!$hx$g!s+$NO4O3O6O8Q2mQ!#@v-7{Q!#@i2!#>j&kO2S8_Q5xO2O1Q4RO4Q!#?C+Q!#?>0mO2O3!}{&!#?06n!#?00oQ7?!#4n&|O2S8`!s|&7}!sU$!#@5&S8aQ8aO3!sv4oO4eS8b!sy-wQ7>g02_JS8cQ1s!ws&d!$e&&BQ4TQ1|O3S8eO1S8f!#<n&sQ1Z!#9w%1d!s_,gO2Q8:!s6,h!#x-+S8ig02_kS8j!sF,k!~t&!s4%l!yP,8h!#38$8h!sB$!yC'S8mg02`RS8n!sk,oQ1~!tv&2S8p!sk$!s7$!sk%{Q8h!sB$!sk,qg02a9S8r!sk,sQ8e!wj'!vf$!u,+tg02a_S8u!sS,v!sS-hQ1s!sS,w!sd$!s=%BQ8cQ5z!sZ&xQ!v\+5z!v\0!sI+y!v\%!s6+z!v\/{Q8j!sA,|Q!vL0z!vL&z!vL2}Q8n!s[,~Q!v<0z!v<&z!v<190Q8r!s[+91!ub-y!v7/92Q8u!sN,3!sN-zQ5z!sN,4!s_$!s=$!v2&j!sZ&5!v2-j!v21!sI'6!v2&!s6'7!v2-98!v2$!sA'9!v2097!v2%97!v219:!v2$!s[';!v20!s[%{Q97!v22<!v2$!s['=!ub,96!v20>!v2$!sN'?!sN-7Q5j!sN,@!s_$!s=$!v2&!yr&9A!v2-!|t1!sI+B!v2&!s6'C!v2/D!v2$!sA'E!v21C!v2&C!v22F!v2$!s['G!v21C!v2&C!v22H!v2$!s['I!ub-B!v20J!v2$!sN'K!sN-CQ5!|J,9L!s_$!s=$!v2%6!#93%9M!v2,61!v20!sI+N!v2%!s6+O!v2/PQ8j!sA,Q!v21O!v2&O!v22RQ8n!s[,S!v21O!v2&O!v22TQ8r!s[,U!ub-N!v20VQ8u!sN,W!sN-OQ61!sN,X!s_$!s=$!v2&9!sZ&Y!v2-9!v21!sI'Z!v2&!s6'[!v2/\!v2$!sA']!v21[!v2&[!v22^!v2$!s['_!v21[!v2&[!v22`!v2$!s['a!ub-Z!v20b!v2$!sN'c!sN-[Q69!sN,d!s_$!s=$!v2%1_!sZ&e!v2,1_!#:@0!sI'f!#:@%!s6'g!v2/hQ8j!sA,i!v21g!v2&g!v22jQ8n!s[,k!v21g!v2&g!v22lQ8r!s[,m!ub-f!v20nQ8u!sN,o!sN-gQ1_!sN,p!s_$!s=%B!#Ii&!#IW-!%;},!sr%q!%;}+!s7%r!#C;&d!sQ1O!#C/+!t9$s!#JL0^!$mp+9tQ25Q!so-!sA+!sj3u!%6;/!sc%vQ2I!sc/!sF1!sh3wQ4^Q5!sb'xQ53!sb05!s\9y!s\$5!s\&zQ57!s\15!s\8{!s\$:!s\&|Q5<!s\1:!s\8}!#M6/!%4$%!si%~Q5D!vF2G!sj7:0!tH$H!s]%:1Q5J!tH1H!s\82!#lM$!s%/Q!#RA4!#_^$5Lg02bES:3g02c1S:4!#S\$cZS:5Q1BQ6NO2Q!s<'dCS:6!s1&l!s-%e!%5>':7Q!sY&LO2S:8O3!s^+ekS:9!s1%fTS::Q!%3O&:;!sZ'KO2S:<O3S:=!s]%!s?&4QO2S:>Q!sf$Q!sV+!#`X&2S:?O3S:@!$:T,g=S:AO2S:!uX&Q!s/,3!t&06MO2S:C!s:'8!s/'!tP2!ti$D!tP4XO2S:EO3S:FO3S:G!#b^%:AO2!t=4!t2DRO2S:HQ:F!#cN'!sn$!#R$%!s;'S:I!$0`,giS:!~k$!s+/!$0r$5O2S:Kf7!$#X&O4f2!sG&!s8&f7!sQ&6O2S:LO4S:MO4f1Q!sy5!sX37O2O4S:N!t,03!sC&4O2S:OO4O4S:P!#S}CH!#RRW5XQ5!#Ql&!#SFe!$2p%wO2S:Q!#bh'!s^?:Q!tR0O7O8S:R!tY,!udOg02hGS:S!u4U5YQ88Q7J!tT'6S:T!#yLI!#W^$!un%8O2S:U!#oc&rO2S:VO3!t%$f!}j%hkS:W!t@&7MO3Q:QO3S:X!#yx+!upC!#~0P!#|y89O6S:Y!uON2!#4H'Z!#~V$:[!x]$!#~K&S:\!#~N<!w@A!vJ$7sO2S:]Q7KQ:Z!sz+^!u6;:O6S:_O7S:`!zu/!vPg!{KF:!#\g':a!vbG:UQ8SO3S:b!vR0!vOZ!vD&U!|lI!tA%!$%c7!#`NP!tbEg02iNS:c!yM-iO2S:d!s4'1!y[+eO3!u5'!xP:;O6S:fO7S:g!u#w!x7&!z%,h!tW;<O6S:iO7S:j!tW}!v?%2QO2!t_+k!t_;=O6S:l!x6\:a!t#;>O6S:m!t#E!#3<Ff!~9,1TO2S:nQ7VO3!s9'MQ7qO1S:oO2O3S:p!wS$e!ur+q!tQ,e!tQ\!#gp&6t!t3%r!$$-+:ZQ7tO3S:s!|SH!s[+!sw%5~O2S:!sf$u!$%&/7hO3S:v!#:h,!s$/S:wO8!#g=Bi2q4__x!#cN$qi2r4__x3!s4$ri2s4__x4!s4$si2t4__x5!s4$ti2u4__x6!s4$ui2v4__x7!s4$v!s+$Q!s+$ei2w4__p!sx%wi2x4__p!sx%xi2y4__p!sx%yi2z4__p!sx%z!#G,J!#OM,f7O2S:xQ1~f!#[~1:yQ8eg02j1S:z!s:'{!#P|&Zf6!%Wd%!#Q'%f2O2S:|f8O2S:}!#Ng&Q!$6$$9!t;$Zf3Q2TO2!$5}+Q1{Q7sf3O2f:O2S:~O2!sX%Q:x!sY&7!#k9$;0!s\4!#]Q%;0!$6c,!sB&Q1Rf7f6O2O2f=!s>+1|f6O2f?!s7/;O2S;1fA!s:%;1f!#[C%1Z!s%$T!u#%:oO2S;!ts$!tn$!th$9!zs$Q1Zf:Q1^O!$83+:!z;$!sI%!u'%!#Kw0!s+AS;3!s;2!$8l&q!s+$!,5|$s!s+$t!s+$u!s+$v!$98-!s+$w!s+$!'yu$y!s+$zf0Q28Q2NQ2VQ3JQ1{Q2U!v]$S;4Q2Pf!'>Q+!%E6+,1!&DT+fkfofpp+01Wp+01kp+03cp+03lp+040p+04@p,3HKWOFS;!$Jr$!#o?|Ni2{2r!t4%{i2|2q!s2%|i2}3H!%W'%}i2~3H!%WI%~i303H!%Wg$30i313H!%X,$31i323H!~F%32i332r4!s2$3i342q!s2%4i353H!~q%35i363H!%YG$36i373H!%Ye$37i383H2!t[$38i393H2!sg%9i3:2r!tg$3:i3;2q!s2%;i3<3H2!s3%<i3=3H2!u$$3=i3>3H!$9G$3>i3?3H!$9f$3?i3@3H!$:,$3@i3A2r!sY%Ai3B2q!s2%Bi3C3H!$:d$3Ci3D3H!$;'$3Di3E3H!$;J$3Ei3F3H!$Ok$3Fi3G3H!$P2$3Gi3H2r!tM%Hi3I2q!s2%Ii3J3H!$Pi$3Ji3K3H!$Q0$3Ki3L3H!$QO$3Li3M3H!$Qn$3Mi3N2H!u#%Ni3O2r!s>%Oi3P2q!s2%Pi3Q2H!t~%Qi3R2H!t}%Ri3S2H!t|%Si3T2H!t{%Ti3U2H!tz%!yh%0i3V1q!s7$Vi3W2H!tr%Wi3X2H!tq%Xi3Y2H!tp%Yi3Z2H!tK%Zi3[1H!s1$[!~G+!#st&sO2S;6!~S'!s<'fO2S;7!$:-$;8!#3C';7!#9x$;9!s4$6!~g+!#tR3w!#uJ0xQ7=Q!$^X+!$83$6Q1sp+01G!$4t~!$4t?7RQ!$Z%$8!#zV&TO!$Y|%!s+$!$3=~!$3=9S;:!$WN~!$WN~Q5XQ8S!#@e'!$WC@6!$WC~!$WCHS;;!w1&7WQ!$Vn'7ZQ7\Q7]Q!$UGU7_Q!$To[7aQ7bQ7cQ!$SgeQ!$SboQ!$/,%!$SDEi!soH!$R^T!s_&!$RKP!#EM$!ve,!$R>,8Z!$R428Z!$R456O2S;<!$R4E7sp,1SO2Q2!,/X$+01E!$Os~!$Os@!s+$!$/$-!%pO$i!s+$j!s+$!$O'%S;=!$O-~!$O-~!$O-D:VO3S;>!#OA&;?!sdA;>Q5XQ8T!{L,!$N{QrO2S;@O2S;AQ1~Q;@Q8Z!#GL%!$El~!$ElO!$Ns$!$4sIsO!$MI4!$4u$8!$4^>x!$4^3<Q!$3u/{Q7;g02jNS;Bp!&59WT!&59%X!$w|'4OQ4P!s7-O!$g<'!#o@';CQ4VQ!&4O0Q4XQ3XQ1|Q8`!sr+!sY&!$6c&!sg,DO<!$m[~!$m[~!$m[+!uF-E!#=CB;C!#=;~!#=;FO4!xI'!$}U&KO!&:/'3!ws%2qO1S;FO2S;G!xQ:!xH2;DQ6KQ;F!xQ&!sb%H!xL~!xL~BQ;E!xL,!uA%I!xGDG!xG~!xGJO@S;Jg02klS;KQ!&#c$3Xg02m9!&#c@;LQ5bO4S;M!s\'!xM&!s?+NO2S;O!#Cd5!#CX~!#CXI!#]fD!#ym2<!#y[/3ZO2S;PQ:EO3S;Q!#yZ%S;R!s^&!s/8!#yx1!y~+!#xu<5Q:OO4S;S!#yi35Q:KO4S;TO4f1!#x~%3O2S;UO4!#EoY!#d2F!#lK$MQ:eO3S;V!s-&W!#jk0;X!#d~I8SO3S;YQ7KQ;V!#>1+!#uX~!#uX&7O6S;Z!~1BY!#HA/S;[!#HD<!#tZ<8O6S;\O7S;]!uRs!#wiB!w_%!#swh!wg+S;^Q:_O7O7S;_!#nCY;^Q:fO7S;`!#o+ZkQ:i!#tzx!$$W/]O2S;a!up+bQ!#q0^hQ:mO7S;c!sgC!#ogg!}b,nO3S;dQ:tO3S;e!#om/5YO3S;fO!#omVpO2S;gO3S;h!sz,;d!sE'xO2O3S;iO!#ou8!#PMGq!s+$r!s+$!$lT$t!#Pe/B012w!#n|$!#nt$!#nl$i3\4__p7pB013\i3]4__p8!s4$]!#8NJ!#`2'1R!&AO$S;jf2O!'mn$;kQ1{Q;<Q;jO2!#mp&f!&IM$Zf2!#Qk%l!#mo32O2f7O2S;m!s[+9!t5,2f4O2S;nf4O!#o03Q;n!#o1$O2S;o!#nM/3f5O2O2f<O2S;p!#n?+8O2S;qf>!#n?%qf@!s0%:xfBO2S;r!u:$2f9O2S;s!ug08!#w\$;t!#bI%u!#n1$4!s;$v!#TL'9!xs&wQ1ZQ;t!$pS$;x!#nTP!#nKK!#n?ApB113\!s+$]!#nK41Z!&v<+;y!#nW%z!vH%Q3FO2S;{Q1{Q27!sB&|Q25!$u=,!#nz+!#AJ+fIp+0!+mF+3<p+03Ep+03Ip+03Y!#nm%E!{=$!#W%~!#W%VNi3^1ApB213^!#h_3kO2S;}!xk&~!s?-lO2S<!$rN%<!-65+<0!xx%<2!xx$}!xx%<3!#he7{!#QQ0|Q7:Q!#Q:d4N!#Q5+4N!#Q0'4SO2S<4!#Q'A4NQ4SQ4Z!#Pi~!#Pi~!#Pi%W!#K8B<4!#PY~!#PYO4N!#PT'4S!#MH$<5!wm9!wd'!#P=%!#P2~!#P2~BQ5WQ5XQ!#P#D<5!wm~!wmJS<6O@S<7Q;KQ!#OJ'4N!#OE'<8O2S<9!#OE~!#OE~!#OE$!#N\'!#ON+>!$J'0NO2S<:Q;P!$J#'S<;!s[&!s/+!sd,H!s/&<:Q;Q!$JZ;!#O`1!#N|$2O2S<<!$Il';Tf3Q!$I4$!#O6Y!#NEB!$Ba$!#N7{;ZQ:\O7Q!#LeF!#JgD!#JHD!$<N~!$<N$3>!$<N+<=Q:lO7S<>!tD}:d!t<+?Q!$<HF!#JVa!#J:$!$:sI!$:Z$!#IU~!#IU;!#IM$!#IES!#I'$7p!#I';TO2S<@!#HH&;mO2Q;oQ!#Gy-5O2S<A!#Gy&1}f@O2S<!#nB$}fBO2Q!#Go'!#GZ&!$6~/9!$6~$!#GI~!#GIY;zQ;{Q;4Q2P!$6g1!$6b,!#Ft%fo!#Fq~!#Fq}p!#Fl-;~Q!$/|&;9Q!#F&9|!#F&/71Q79Q!%>:31^O2S<C!%tm$Q5}f1Q!%>5%}!z<$!#`G$}f0O!$An$m!%6X&}!$sD%}Q8=O2Q8>!s1%Q8xQ8{Q8|Q8}Q8~Q90Q91Q92Q93Q!$wi1!%9Z$!#L4$1Zf1!%S&$<DO2S<EQ1~Q<D!%9o$<F!zr%!s<,AO2S<GO2Q8CQ<EQ<!sB$<GQ8D!s/$E!%9O%<E!%9OA8FQ<DQ<D!uK&<DO2!%8z$Q!%4d0!#>H9!#=p-8OQ8PQ8QQ8R!#ehD<:!#=@0MO2S<H!s:1LO2S<I!$`Y'!#=V%J!#>3<!w}$:7Q<HO3Q!$a~$!s[&K!#>3&!s/+J!#fOG!#f/&2Q;UO4S<L!$`f1;Tf5!$`J,5!#>2I!$]yZQ!$]-P:d!#[i$<MQ88Q!$\U{<?!t[J8SO3S<N!#c]l!#<R'!sSA!tA&!$XV~!$XV'Q!$XQ/\O2S<OQ:Z!$XA+;Z!$Ska!$S7%!#kw'<P!su,!#@<\!$Qo&S<Q!tMBvQ5XQ!%:K/!#>sg!#394!$P]$<AQ1~f!$sW0Q!$P?-!sA%Q1ZQ:|f6!$y}+!$OX%<A!#=U%5!#`g$<R!#`g35!#9?$<R!$OX85f4O2O2f!#9f&2!#?0$S!#7c/5!#7c%!tY$~Q<T!%<K2!#>T[f0Q3Jf:!$MO/f;f?f@fzp+033!#=M%!#=G$;i3_!%tI$8!$G7$_i3`!%tZ%!$Ec$`i3a!s7&!$F$$ai3b!s7&!$FE$bi3c!s7&!$Fb$ci3d!s7&!$G8$di3e!s7&!$GU$ei3f!s7&!$Gr$!#=]$N!$7%%!tH%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!%=yL8_!#Bx$!%=nA70!%=n@71!#>_03Q78!#=UM95Q98Q99Q9:Q9;Q9<Q9=Q9>Q9?Q!%3^19AQ9DQ9EQ9FQ9GQ9HQ9IQ9JQ9KQ!%0|19MQ9PQ9QQ9RQ9SQ9TQ9UQ9VQ9WQ!%-B19YQ9\Q9]Q9^Q9_Q9`Q9aQ9bQ9cQ!%'`2dQ8iQ8kQ8mQ8oQ8qQ8sQ8tQ8vQ!%;n19eQ9hQ9iQ9jQ9kQ9lQ9mQ9nQ9oQ!%%PC9qQ!%$a19tQ9uQ9vQ9wQ9xQ9yQ9zQ9{Q9|Q!$}k19~Q:0Q:1Q!$|aQ!#>C,8!#>C2:H!${~&!$yg&:!sa$MQ1iO1O2Q:>O3S<UQ!${9&!$yg8<!#Us3U!#?x0!#?--!#?&1!#Ug,!s+&Nf7Q:KO4f3!#?G14Q:LO4!#>z~!#>zK;f!#>l~Q:YQ;[O7Q!$qsF!$lm~!#=8%jO2S<!#{d'<W!#z8G!#V6D!#xu~!#<u$rQ7KQ!#xKI!#x2$!$hk;!#=P_u!s+$!$h6/!s+$!#UQ6!~:J:y!#=w/3!#=w$!$f|>6O!#vr':~!#=U16!#v`+!#UA%>O2Q<BQ;r!#UG+1Zf8!$Yy$!#ux&;w!s;%!$e@T!#=qK!$e7\;|Q25fj!#u96!#>`%p,1S!$e++!$e#>!#UE~B!#Tg&2{!s+$|!s+$}!s+$~pB21!$dT&!s+$!#?d$!#?Y$!#?N$!#?C$!$d+%!s+$!$`P$!#@i$:!s+$!u0$3<!s+$=!s+$>!s+$?!s+$@!s+$!#v%$B!s+$C!s+$D!s+$!ur$3F!s+$G!s+$!$`4$I!s+$J!s+$K!s+$L!s+$M!s+$!#W1$O!s+$P!s+$Q!s+$!v\$3!v\$3!v\$!$ap&!s2$!#A4A!#wm3}O2S<X!zS$S<YQ!#wW&!#wL$<X!#EF%Z!#XH673!#@g04Q77!#@g~!#@g~!#@g~!#@g~!#@gZ!%9P+Q!%7^D!#VG~!#VG-UQ5Y!%49$!#>V6!$zzF!#9:~!#9:E6!#9:3!$ue~Q!$tQ~!$tQ$!s+$!#6S~!#6S~!#6S~!#6S6<Y!#gT/!#6284!#6205Q76!$p?55z!$p?$;:Q;;Q!$`K~!$`K~!$`K=!%o'+<[!sVA!%o'$!$`=W89O2S<\Q1~Q89!$`3~!$`3~!$`3&}O!$`3V75!$`32!&Wg%Q8bg02nRS<]!sB%O2O6!s$;g02o3S<^!t$/!&X`%jQ7AO3O4S<_eQ<_g030@!s?$!tU'UQ7~O!&Yo'!&[f&!&YI'!&Yv'!&Z;'!&Zf+!&[O'{!se3!&\_+w!sA4n!ti,!&ZK'!s$;S<`f0O4Q!uQ+UQ7~Q<`O4S<aeQ<ag031TS<bQ1JQ1<!&hX&!/>F&NQ1OO3O2S<cQ!/Yh$F!sO9Y!sO+dQ1`O3S<e!sR<c!sR+fQ1oO3S<g!sR<q!sR+hQ1vO3S<i!sR<x!sR+jQ1yO3S<k!sR53=O2S<lQ1Qp!&l1$O3S<mQ4hO2S<nO2S<oO2S<pO2S<qO2p+03OQ<bQ<eQ<qp+03N!s4$gQ<pp+03M!s4$iQ<!v{$L!s4$kQ<np+03K!s4$mQ4hp+03JQ1O!#WA$!#WG%!ti+<cQ1QQ!&8T'X!&8TbSQ!&8TA<rQ6kO2!-7[&!tT&d!tT&<rQ6h!sD4f!sD-IQ6iQ6~O2S<s!sO4h!sO1s!sO&t!sO4j!sO-r!sD4l!sD-JQ3WQ6eO1S<uO1S<v!sT&4hO!&p-'O2S<weQ<weg031oQ<r!vj%2{Q2|Q1Bg033=S<xO2S<y!'`A%<xQ1NQ6kO!}Y$!s=0YQ6h!s=6cQ<s!s=6qQ<t!s=6xQ6r!s=6zQ<vO4Q30Q<y!}r1S<zO3S<{eQ<{Q<bQ1FQ25Q1~p,!/Yd5!s%~!s%Q!&Jid!s$GS<|O1S<}O2S<!#WB&!#mO'UO2S=0Q1~Q1UQ!sJ$=1O2S=!sM'3C!vd$!|G&4SO2S=3O2S=!}=%FQ2P!sc$!|Z'!si%5O2S=6!t8/p+03TO2S=7Q1~!s3$!w]&<|!tr$=8O2S=9O2S=:!#3Z$=;O2S=<O2S==O2Q<bQ25Q<~!%2H~!%2HQW!%2H~!%2HF!v&~!v&@!%,k\!#DD87PQ8VO7S=>!#O{IM!$oT+!z/%?!#Db&=@!%+HI!#Nv%Ff1Q8[O2S=AQ1~f!{#'B!#NT3Qf0!%'a+!xi~!xiJO4Q<bQ=2Q==!s/$0Q=1!x}~!x}C!#Rk;!$0E2!$01'?Q:EO!#o&4S=C!$//7!$nC53Q:KO4O4f!$Lv'O4S=D!zBZ!$&8LMQ:ZO3S=E!$&0-S=F!#mAY:kQ;\O7S=G!sgZ;bQ:YO7S=H!#nk|<O!uc':_O7S=I!#n`CP!~%J!t,$;!$/n&!$CG{!#ZN>!#kr,!+@<$!$&?$=JQ1FQ<Af7O2S=K!s3&9O2S=L!s3&;O2S=MQ<S!#<=&Rf5!$cC$=N!$&Yf!#[+4!$b:2!$aY5Sp!/t_&p+03:p+03Cp+03Gp+03W!#k;%>!vl$!#:X~!#:X~!#:X~!#:XR!#WyF!%ie&O7S=O!|#I;dQ5XQ!#:w'!#:tT1{f0!/qS&=!#C'$Rf1!z\&QQ<}!%?x6f0Q21!yR+[!#;+~!#;+M4Q=<Q<bQ3CQ=3!#D/~!#D/G3E!$g6'+03;!#D3~!#D3~!#D3~!#D3Y!|YF!#C{$3DO2S=R!#a/+!#DeNW!|aa3!,8B%~f1Q4S!|S:3C!y:~!y:U!|V&6Q=;Q<bQ2PQ=5!#M_~!#M_H!'4+0C!|W~!|W~!|W~!|W{g!#:2/S=SO7S=!#w6+!#MYV!&}k$23O2S=UO2S=VQ!#MZ:P!xd~!xdV!|%&:Q4h!s/$7Q=9!|%~!|%I!#Xq$i!+KA$+03ip+03_!#9`~!#9`~!#9`~!#9`y!$P00!#W<T=8!$ks'!|[V~f0!$N<%!#9]$=8!#9]9!#_A'i!y>~!y>TO4!#kx/!#a=-g034KS=W!#kx%Y!#kxbT!#kxB=XQ6bO2S=!'=;%=YQ<!/,<%!#d5,=WQ=XQ6cO2S=Z!sO&Z!sO>dO2S=!&R:%=[Q4S!sO;eO2S=\!sO&\!sx=<uO2S=]!sO&]!yV%2!#kn/S=^eQ=^eg035UQ=!#kg&4WQ1BO2S=_Q2~!%$M%6bQ<}O4S=`Q2{Q!s@0c!s@&a!s@4dQ4SO4S=b!s@4e!sZ&c!s@3<uQ=8O4S=dQ30Q=_O1S=e!#k[,=fO2S=geQ=gQ1OQ4heQ4heg036d!xo&Z!xocU!xoBQ=!wI$heQ=hQ<bg0383S=i!#wz%Y!tU&[!tUcV!zFDjQ2~g039AS=kQ3;Q6qQ!'Zz$6tO3S=lQ3@O4S=mO4S=nQ1FQ!ts-!sc$Q!s^&y!sP&oO4S=p!sP?v!sP&qO4S=r!sP?u!sP&sO4S=t!sP?z!sP&uO4S=v!sP>72!sP&wO4S=x!tvA5\O4S=yO4S=z!sP?qQ6lQ1r!'[,$={!s^&|O4S=}!s^D4!#n1$]O1S=~O3S>0!sf%>1O4S>!|{%S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9!#nH$!#[4%nO!&/:'h!$HK$20O2!#;mH!#;a$!#;s-!#;mi!#;p5!#df0!s63!#e-22Q<<O4S>:!%++G!s=9!#a&E!$=0$<VQ7t!$h'+!#b4A!s}G!&{q-!0Y:&O3S>;!t24NO8S><!$UvE!$mM9WQ7!$Sr-<Q!#c>O!$gX-!$v@,^O2S>=O2S>>!'Lq'f2O2S>?!#>A$S>!0cm%Q1FQ>?f3!zC&!sg$!$PT&!#bG?Q!#N;0Q1hf>p+03EO!$>4~B!#>wDg03:MS>AQ1_!#EB~!#EBw=!$EgJuQ7K!#E3,!#DLN=VQ1{Q>=!+nQ2!#Mt;EO3S>B!sv$!#D<~!#D<@2!#D1%!zb&Q7}Q=jQ6iO2S>C!$o2'{Q1ZQ>C!#6E+O2eg03;jS>DQ=jQ=lO2eQ3;p-0Q5d!#8#%=mO3g03=5S>E!#8H-5_!sG-S>FO4Q!sl%>FO2n010!s#$20101eQ=neQ<bQ=pQ>9!#8'+85!#8'+U!%/_$!#8'L!#vb~!#vb4!#v1,!#uUD!#tVD!#t7D!#spD!#s#si!#s#~!#s#A=JQ=KQ=LQ!#rI/ZQ=N!%[n$!#rG~!#rGL!%4{9!#rG~!#rG~!#rG~!#rG>!#qVKe!#7n]!0g=&=Q!#3`+!#qCB]!#U,~!#U,J!#7m4kO2S>G!{o&!#7m&G!uM,O2e!#6z%6y!#7h6oO3Q!#7c:oO3S>H!#7c+H!#7c5p!#7c$rQ>8Q<bQ4v!#7[&!|?'!tX+S>I!#]X~!#]XxQ!#5|N!'[m+>J!zOIS>K!tj&7TQ>>!zB5S>L!#kq4E!&Ey~!&EyG>M!#DO~!#DO~!#DOD!&93'tO3!#3j/S>N!#D]U1Zf!{k0O!xS5Q!#DR~!#DRG!#3a7fO2S>P!#M%%Q!#3d+P!#3d-S>R!#3g'v!#3g6q!#3g=qO3S>S!#3g+S!#3g5r!#3g$tQ>7!#UQ,u!#DL+t!#UQR!#DLz!#@@+!#UWP3Q<L!#UB~!#UB&:dQ:V!#UB4!#T1a!&$F85O6S>T!%@v[<?!t#;6O6S>U!#UM3!#EfS!&J:3!#Ua4rO2S>VO2S>WQ!#UK-!sJ$f3O2S>X!%vl$FQ>Xf6!#U_-3!#U_8!#Ee<!&Jk+28!#8>/,1SQ1tf:!#E5'YO!uV%!#E&~!#E&@>AQ1s!#8O~!#8Ox!$KdI;>!#E0]AQ1{Q>V!#E$=!$KJ'YO3S>!w[%!#Us~!#UsWsO2S>Z!#Us1Z!#Us/!#8C&u!#8C6s!#8C=sO3S>[!#8C+[!#8C5t!#8C$vQ>6Q<bQ7D!tR%!{s$5p!#<:'\!#E#~!#E#~SO1Q8X!#DRJ]!#DR+8^!#DR6^!$W~/!yo$!xm%!#DP~!#DPA`!#3#~!#3#~!#3#C!#DP';g!#DP3a!#35U!#DP$!{<,b!#DP6!#3/~!#3/F!#3,7lO2S>c!&'W$>dO2S>e!#33&c!uH/f!#36,z!#366u!#36=uO3S>g!#36+g!#365v!#36$xQ>5!#DS+5}!#4j'5|!#DS~!#DSN!#?T0!#DYJ!%H{2;UO4f4!#sO4O!%I:H!#Dx\<M!#Dmp!#CQ/!sdR=!%]bG!#E8<;\!#Du5!#c_Y!#cY0!xX88^!#Dt54O2S>h!%[H$FQ>h!'++$!s0$9!#D~-4!#D~>!#ckB!#ce/!#c_-!#c\7Q5|!+eK$!#cS,!%Z{&!s+$!#EI~!#EI=5z!#9H~!#9H~!#9HC87!#EIb!'vK%!#90~!#90Z!#E99}O2S>i!#E91i!#E9672!#9%6w!#9%=wO3S>j!#9%+j!#9%5x!#9%$zQ>4Q!$yh$4vQ>IO!%N{&!+cq$2S>kQ!,c+%3>?S>l!t@+1`!%a4$5\O3S>m!#9O~!#9O@Q!$B;oNQ=S!#6T-!sM9>JQ>NO!'~gM=U!#5/%>Q>O!zg1!+?{,!#cd$!'~7~!'~7DNQ<bQ>kQ>!+;b~!+;b@!x<3!&BmPtQ7KQ:t!#=?&!wg:Q>k!&=~~!&=~Fg03??S>n!|a,_Q4RQ!#h'~!#h'~!#h'Lu!%{^$>o!#8EUS>pp!#h-0Q>=!#HQ%q!#8S9S>r!#h2~!#h2GQ4Og03@TS>s!&wY+R!#8I%!&vm&!u<$t!&HW+>sQ2YQ1{g03@nS>u!&q}6!+:O+!}f~!}f~;EQ7K!'cN,!}f<t!'5E~!'5EG>vO4S>wQ!,q?+_Q!,q&,1ZQ1_Q8;O2S>xO2O2fYf1g03APS>y!sX-eQ1;f1O2S>zO2S>{Q1~Q>zQ>xO2S>|!#8v%!s<'!s{%!y0%}!#n0$~Q8CQ>{Q>|!sM3!+@q-TO1S?0O2S?1O2Q8EQ>{O1!&3Q@>zQ>!+EP&!tj$?2Q>xQ?1!+Cc81Z!+CcD!sJ$Q1!+Cc61Z!+Cc8S?3!uB$_!'#e&_O2S?4Q8;Q?0Q8MOBS?5O<O6f0O4Q>~!#?^~!#?^B!#Qx;<<!%'^/?6!#?vY!$<{E!&,a'!sSA:ZQ5XQ>o!#6l&!#@rC!tIAM!tI0S?!tLH!+Zw,!#PwH!z$'!|J$7wf!'-T$f1Q1ZQ7w!{}%?!,qL%FQ1{f1f2O2S?9Q1~f2Q7p!#PC/!#P1'f0!}<&GO2S?!/M5+f!$#A~!$#AGi3g3Hx!%YS$g!{~&!,}=%O8!$\}&>R!s+$!#Hh%Q!#Hc-QQ>QO1g03B7S?;Q1RQ5~!&'3%!#Hz%!#Jy%!#JY/6vO4!#K%4y!#K%=yO3S?<!#K%'?<!#K%5z!#K%$}Q>3!#K%&|Q>\!#K%+r!&c?$?=!u?6y!#J|,?>!#J|~!#J|v!+KVg!'<h+??Q>a!#K5H!+JV$>WQ>b!#K,2!#j?+2S?@!s_$!#K'~!#K'C?=Q?>!#@C~!#@C|:V!wg$g!#@CB?=!#@C~!#@CFQ!#J~-sQ4R!#s:~!#s:~SO1Q??!#JCI?A!#s:+>W!#J05?BQ!#s&~!#s&F!#s#~!#s#~!#s#I;>!#OL$?C!#OLV?D!#s&1Q>V!#>,%E!#OL:?F!#`|~!#`|GQ!#J</s!#J<2s!#J<$?GO2O2p!0H~$Q!#J:+s!#HD%H!#IK%?GO2S?!#_z%!s<+!so%!v&%JO2O2S?KQ8CQ?HQ?I!sM3!#Ix$L!#Ix$?H!#IxH?2Q?GQ?L!#Im_?3Q1s!tx$!#I<$sO2S?M!#I</N!#I<'?K!#I<~!#I<U!#I#x!$0&$!#I#O?C!#I#K!#HRH!%s7,S?O!#HUU;@!#HU/;@!zJ&!/$b%FQ!#HL&;<!z\%Q!#HO7?:p,1SfEO3S?!}`%!}l~!}lAp!#H<?!#l'->c!$:v$?SO2Q>f!uf&!#F>6QQ?SO1Q!#HR%p!s]$!#HR?={!#HR6|!#HR=|O3S?T!#HR+T!#HR5}eQ<bQ>2!%2>%!+uT%!$2k'=!$E`+!u^&4T!s;$S?U!uK85zO1S?VQ4L!#Hk'W!#Hk~!#Hk~!#Hk<8X!$/%I!%/U%!vO$X!$/41!#H~N8^!w[%f1!wY/!|F/Q!#I$~!#I$KUQ?W!#I$~!#I$|5YQ7KQ?X!#I$CU!#I$~!#I$R5zQ4LQ!$8[~!$8[~!$8[K87!+xH&KO2S?YO3S?Z!#DeW[!#De28]!s{&\!#De;]!#De~!#DeH4OQ!#m--L!#m-0!u7%^!#m-4Q!#m%9LQ2K!,$p&!sb$_!#m4~!#m4~!#m4$?!#m4C?^!#m4~!#m4G?`O4!#Is+5z!#Is15zQ2YQ4LO1S?aO2S?b!#I{75z!#I{%c!#I{&bO2S?d!#?Q%c!#IT+5z!xK&e!#BE$fQ8CQ?cQ?d!sM3!,0;-KO1S?gO2S?h!#J3%c!#J3LbQ?h!#J3b!,4M$8GQ?aQ?gQ!,1+M8L!{@&?_O<OBS?i!#J^+f!#J^~!#J^~!#J^O!$5?$!#J^PZ!#J^4!#ImW89!#Im/89!z<&!'1F$!#I[6Q!#IN~!#INg!$H>-!#G11!#F~9>d!#IK'=~!&u'$!#IK>>0!#IK5>1!#IK<>1O3S?k!#IK+k!#IK4>2e!&7z1!s$%g03BW!s|/!%GI$!t#$O2S?lQ=mQ2{Q?lQ=o!s/'q!s/'s!s/'u!s/'w!s/'y!s/'|!s/&>1Q30Q?l!&>@6S?mO4S?neQ?nQ6=Q2|Q2|Q<xQ1BO2S?oQ4WO2S?pQ?pQ2|Q!s7$p-0f0!sM+p-0f1g03CfS?q!-&N&~Q1<Q4W!&CA+!%F9$a!%F9b\Q!%F9@f1O2!,BK$f!,@c$3h1si3i1kn200112n00012113h13ii3j1a!s?%3j!s?&2n12ppB013jS?rQ2~!uj%Q2~!ue%!%G/$O4!&ET+S?!wS%p!sS7kQ5xO4Q4RO4S?t!sN=fQ1^!sN+u!sN=s!tK4v!sS=lQ1r!s{+w!ts?!tK-x!sN=}!tK4y!tK?4TO4Q4LO4S?z!z@$pO1S?{O3S?|O3S?}O3S?~O3S@0O3S@1O3S@2O3S@3g03E1S@4!ye&1ZQ4aQ1mO2Q1ZQ1RQ58Q4aO!/#U,Q1n!#B9'2Y!tp+1S@5p,4FRzd!#B?%@5O2S@6!#B=~!#B=~Q7KQ!+$UD!#Ec,!v@+!#BO~!#BOG@7Q8c!%CN,gO2!,;w+1!,94$S@8O1S@9!s<'!sS+ZQ2;Q1g!xd%8:!sm1S@:!',_,8j!t324m!#[[+@:!#Ck$@:!/,O/Q8n!s[21~!tb&2S@;!sf$!s7$!sf%{!sf$!,$i,Q8r!sf2@8!u:&4a!,$i,Q8u!sN;@!uK,!sT+4a!s@'!,'x&!sZ%!v>+_!v8,1h!,'j'!v2%<!v22_!v+6<!v+&<!v+5!t:'!us/<!us&<!us5_!uE21h!um3!sH3@<!,'R,!sV$!s:%!,8#$5!ua255!ua,58!'CS%!/6~%@=!ua1!sc'!ua0=!ua&=!ua4!t:+!ua/=!ua&=!ua4!sU+!u?'58!ua2!sH4@=Q55!sH+58!s:&!&iw+!#4/E!#3],!&289!#H`$!&9y1I!&9y&D!s/&;P!''B3?O3S@>!+|t3!'C@:!'D<'!&:~+!sq+DO3!+}d<S@!t8$@!$6;1!$a'67Q:MO4f2!$6S,@A!+}=7:O!+}#/7Q:N!''x,!s|4K!sJ$!s|-B!$ay}5XQ!%Tx'S@C!#cNB!+x5C!+qR&2QO1O2S@D!t00O7O8S@E!$aYC!s=9!+|yV>;!+|y2@F!#\7H!&?D%f!uM,67O2S@G!+n:$;E!+|y,Q!+|t$>;Q:eO3Q@DO3S@H!#\X+!ufY!wUE!xLC!'-U'2RO2S@I!#OMG@I!wz6J!u:[F!#`EN@GQ7t!vv9ZO3Q@IO3S@K!vv~!vvS11!/%N$2S@L!v{':_!vQ%M!vQ~!vK&!vF57MO3Q@LO3S@N!vF6!ueV:vQ!++R-7hO3S@O!y`H!xC&O!|;%!sl,v!s/'!|q$:e!u+%;EO3!%4|'O7S@PO!'3X|!#:>=4mQ1Ff8!+sq$!#<x-S@QQ@8Q!+sl'@R!#?0&R!'J-%T!#Ig0!#>L%f4!'Ic$S@S!#An+mQ1FQ;qQ1~f8!t42TQ!t$,Zf!+f2$!ss,5O!+''$@U!ss21}f!/NP'!sh+f9!s`,6!++b%!#@_'!#?`$Zf!+ft$S@V!t>&!s3$WO!$g+&@W!uK1!sN$Q1Rf8!%5z$!sB'O!'5-3S@X!s5/!s+2!#Zv'!s+$!&|OGf0Q1~f!/N6%@Y!#Ap$f:O2S@Zf:fAfH!$Ga+;fBfIf?f@fFfGfMfNO?!yI$;i3k!'Jy$!+mQ%ki3l!s7&!&{Q$li3m!s7&!&{\$mi3n!s7&!&{g$ni3o!s7&!zL$3oi3p!s7&!zW$3pi3q!s7%!&z8%qi3r!s7&!&|w$!/HR%!s2$!&{W~!&{W?O:Q!#XaC\!#XabW!#XaAS@[!,}d8O2S@\eQ!s&'6=Q?pQ?rQ?tQ@2Q!#T''!+1B$Q!,|_$8;p,3FRf!$U7&;O2S@]Q>v!#fO~!#fOw!'Z#a=!#T9$i!#7QM;i!'1N$!#7Q'=E!&YS$@^!#>L,!#fhN{Q;!+;'$@_!#3v&R!$Rr%@`Q!%ZQ%xO2S@a!#3v+a!'Yx'@`!sQ%bO!$S=9!%`A+!%`,$3S@!#U&$!#VD~!#VD?!|`A@[!%[%$@d!,m`-O2S@eeQ!s&'!{N,uQ@1!{N,!|h,T!$ka%!{S&zQ!{H~!{HI!#}h>!$u09!-69A!$kT$!-69R7xQ1{Q?8!-5}/Q!-5p~!-5pI!y'BfO2!'\r-O2S@feQ!s&'!y$,vQ@0Q!#bU/y!#=G%g!#=+$Q5=Q4y!#=--S@hQ1!#}n+!#bN%sdQ@6Q@7Q8c!%KZ$gO2S@i!#Wv'!s;%!#]l'!,o&$!sP-j!,_G,@kQ8j!sB-l!#X#0j!#X#%j!#@w1mQ8n!s\-n!#X-0j!#X-%j!,_I0@oQ8r!s\-p!#]_,!,o-/@qQ8u!sO-r!#X<,!t{$!sP,s!sa$B!t:$!#]^$!-Nc$!#]^,s!v&,1t!#]^%!-O0%@t!#]^1!sc&!uz0t!uz&t!uz0Q!,uF$1!#Z{3t!us&t!#]^4s!#ZY11t!#]^2!sH3@t!,tz,!sV$!s:%!#]^$!/l=%@u!#]a,:!ud,5=!#]a%!sN'v!xg/wQ8j!sA,x!uj1v!uj&v!xf2yQ8n!s[,z!up1!'S5%@v!xe2{Q8r!s[,|!#]s,=!xd0}Q8u!sN,~!u|-vQ5:!sN+A0!s_$!s=$!#]|v!#\23!#[c4O!#[Q+!#[&$SA1!#>RB!#Y3[!#XE\2qO2SA2Q8S!#XE,!#X+,SA3!tbC!#V=~!#V=,A2Q!,X0&!#U|M!#TW~U!te&88Q!#T>6!#RA$SA4!#RD~!#RD8@Q!#Pt,RQ<R!#OJ,!#Q^+SA5Q!#QF4rO2Q!#Q5,!#OKu@YQ!#O7&p,1S!#O26SA!-R5$;pB213k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$!,;r$!#N5~!#N5i@[!+}@8O2SA7eQ!s&'!#>S+wQ?~!#>S'!#N`$6!$e3%!#DP%s!#DP~!#DPz!,'fB!$`X%!'JOQ;AQ1{Q?P!'JE~!'JE\!y,BlO2SA8!$Tk%!#DX&A9eQ!s&'!y',xQ?}!#S&3!+9O$!#S&'!#Rw~!#Rw~!#Rwe!#RP%d!,Ys$A:!#S,MA:!#S,'!#RwZ!#Rm'!#Rd'1^O2SA;!#Rd'A;!#Rd$!#RZ:Q!#RG~!#RGa@d!#L:1A<eQ!s&'!z`,yQ?|!z`,@gQ@hQ5}!#Ko;@iQ@kQ@lQ@mQ@nQ@oQ@pQ@qQ@rQ!#I84!/$r%!#FR,z!#FR,|!#FR%!/%?%A!#}52z!#I84A!#}5%A!#}55z!#I84!sU%{!sU$!#}52z!#Hn15|!#}52!sH3A=!-<$,!sV$!s:$1BQ@uQ@wQ@xQ@yQ@zQ@{Q@|Q@}Q@~Q!#Fa~Q!#}_&g03FB!#}a>@>!#|X&!#}='EQ:?!#|i%O2Q@?!+$w,!#G$f!#Ef~!#EfR!'i]&!#Ef6!#C}~!#C}=!#CY6!#3p$!#CY|Q!#C3~!#C3~!#C3H}!#C39>eQ!s&'!#5L+zQ?{!#C33!$_>$?a!#C3%!#i2$?aO2Q?`!#C;~!#C;t!'fdB!$_-%!#C;Q<\Q1{Q?j!#C;~!#C;tA8!$NP%Q4L!y$%?eQ!s&'<]!y$%!'ee4g03FnSA@!#;_&[!$EY%?sQ@3O3SAAO3SABeQABQ4YQ5M!$EN$ACQAAO2Q1JQACg03H:SADQ2og03IGQ=eQ3!$LA&<!#hI$2{Q<x!'\D%!$D{%AEQ30Q<xO1!'fH$1BQ2w!#r7&!0%>1!s/+!-|X-1Q5w!'Wb<!sp:1!sp12!s83!0&L,!t#Q!sp2!s/-5!'ZJ?!#t_2Q30g03JPO1O5SAFQ6`Q5\Q2{Q3;!s/930Q3;!sf'SAG!tn$>!vw$Q80!w=$!-Z4'AH!sD6m!$:=$!s<'!sJ770!sJ430!s4'!#vk-SAIg03K[SAJQ2tQ<zQ=fQ2ZQ!#wz^X!#wz4O2Q?mO5O7Q!z_%KdQAKg03Lmp,2fxQ2oQ!vY%AGQAI!tU&?mp+03^!tW]Y!tW5SALQ6B!#yT$Q2t!/Wu%\Q2vg03N>Q6gQ2wO1SAMQ!{i,X!{w+AE!s='k!sF,4K!|?/4L!s40M!s40N!s40Q!s40R!s4/6!sz-g!zz$1Q5nO!}>$NO1SAO!sD-|!s`0!t2-m!s/&70!sF-!tD06!tD1S!s40T!s40U!s4+<s!s=-W!s=,t!s='h!sF-Z!sk,r!s=-\!t&0]!s40^!s40_!s40`!s40a!}F%!#4C$!s$aQ2{g03OMSAPg03PYSAQ!&t9%4LQAO!'hr$APQ!s=%1rQ4R!/OD+!sB-f!/P{%!'i6&AP!~J,RQ3WQ<u!u9%=_Q!&~4'!&}{'!&}j'!&}Y'=dQ!&}b13XQ=8!tB%!s=0!#M2%!sB8Z!s=84K!s=9L!s=9M!s=9N!s=9Q!s=9R!s=86!tX96!tX96!tX96!tX96O!s=9P!s=9!u-96!u-:S!s=9T!s=9U!s=9V!s=9W!s=9!xm96Y!s=9!xh96[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=%!',e-!s$c!t2$kQ=l!s/&6y!s/'v!s/'u!s/'z!s/&72!sJ3={!s/&>0Q30Q=k!~#,S!t<3!$i2$=kO2SATQ!'$]$!s{%6v!uj%!s=3z!s=5!/]S$!s=8!sT7u!sT%30QAT!$5W/AS!ta&?pQ<xO2SAUQ2~!s4%Q?y!#4e1!sB/xQ70!s=6v!sY>tQ6m!s=6s!sY-30QAU!#7H/9SAVQ<`!#FD%4YQ2|g03QeSAWQ5M!+'6$2SAXQ2~Q!s9,Q!s[$O4SAY!#FJ%Xg03S4!#>}+5\!#?$%!#@]4AL!#?k%SAZQ!++B&8QAYO3dQ5]g03T;SA[Q16f0O1Q16f1O!1<j$JQ16f2O1f!0y;%!#Z7$ef3!0be$ef3!/mk$SA\!#S&%!sI+2f1!sI%!$k^$!sc%6f3O1f!0r<%1000SA]QA\!sB&4O1!t$$!sB&g03TY!0]$%3f0n20!$pp&12!s-%0i3s2b2pB013si3t2b1!s2$!#U[$pSA^Q!uM4A]pB113s!s+$!#TI$pSA_f0Q1;Q2uQ1QQ2tO1SA`!%&y&t!w8%!uM$!sK%!uO$Q1;QA`O2O3d!+dn$3[f6f5!4dy$Q86QACQAA!s+$!#Kz&!$>8$_!$>8bZQ!$>8AAaf0O3i3u1l!v-$uf1QAD!yB7ZO7f0O6ON!/uk+1Fg03U=SAbQAag03VHQAVO1SA!2b8'3:Q!$vs$3<f0g03WRg03X`Q<zg03YnO2QA!2ZN$3@O3SAd!v\$<Q1K!2=I%Ae!+0>%a!/tA4!tM%[7SAf!$uz%]QAaQAVO4!/w@:_!#FI%]!/w@%!s@%f0!++Q%!u;$\A!u;&gO2O1g03]ISAhQAa!s_$g03^V!sG&iO3!sn$O!2Rz%!ya$!0ag/1FQAb!x:&`!x:c[!x:DjQ!w@0!vm+!vd+b!vd8Q!v_+^QAj!v_@!2oz%3^!v_:jQ!vU%QAhQAj!sy&!vF9!/|JXc!tO&a!sx$SAk!/|M-2{Q2}Q2!4Tt-TO4Q31O3SAl!uw%!/|iTT!/|i3`!/|i+`!&0r$!,2u%!/|i0!2HSATf1O8SA!#jA$!/}61_!/}6?e!|&%n!x81O!'GA'!w#$!0`~9!zS1b!zSc]!zSDo!zSCd!zSB`QAo!zS@!1Bi%3`!zS:o!zS/!sy'!zS3!v50c!v5c^!v5DpQAcf1!v551K!#;p$Q!xM3!v20aQAp!v25Ak!us+1!us'p!us/p!sb&!us1!}@Yg!w<&e!}@&q!}@/!||%f!||hd!||,d!||%b!||7!|W9c!|W@i!|W%r!|WV!yB+e!yBc`!yBBQAc!4{r%!y?36!%7#$!uA$h!|TB!'Pp&f!t}ca!{ADs!}d@!1Ir%3d!}d14!zo's!zo/s!sP%!zo3!v%57!|B%r!ux>e!ux&g!uxcb!uxDt!}R6q!ua+5!ua't!ua/t!tr%!ua0!}PYk!w$&i!}P&u!}P5j!}Phh!}P,h!}P%f!}PMg!}P@mf!099X!y,29!|0-k!|0Bh!y6&j!y6ce!y6Dv!|0@!1OG%3h!|018!yM'v!yM/v!sP%!yM1!uM/i!uM&k!uMcf!uMDw!{]6u!u6+9!u6'w!u6/w!tr%!u6-!{[Yo!vS&m!{[&x!{[5n!{[hl!{[,l!{[%j!{[Mk!{[?41!{[Z!xZ+k!xZ&m!xZch!#:2C!z~>!1Sj%3l!z~1<Q!+V[-n!tqci!zMDy!y~/y!t`%!y~0!zf/x!tv+=Q1Q!#oF%zg03__SA{Q!s%$!vy%1`g03`gSA|Q4R!xn'3Q1yQ!s8$!xw$SA}O3Q?V!s9$LQANO2SA~!tI+SB0!%T/+!tT>!vL+o!vLcj!vLCB1QAM!vL'B!zk$mQAR!vL9!x[,4!2|W%3n!x[1>QAzQ!vV/nQ1`Q!vQ+k!vQ+!vF'!v;,!{e%ef0O1QB0QA^Q!#Yj'xQA!&D}&2w!#Yb2x!#Yb+z!#Yb/!#8]&L!sM$w!554&;!sj$dO3QAzO3Q86Q1<QAzQ1<!ub;!1XN%4!1XN$SB2!ue+@f0!ud/40!ud0mO2SB3O3SB4!uj'SB5!um'SB!2u;$O4i3v1bpB013vf1Q2xf0O6!tZ;1!w>&o!w>1?!vC$!w>-o!tX0l!w>>g03adSB7!#6{T45!v7&!sq%!#6x344!#6xf42!#6x'42O1!w,$!#6xK41!#6x?7!#6xTf@QB7!vAM!3$$%42!wv1BQ!5-,'!vR23!vRh!3$9+4!3$9$3o!vRM0!vR71KfD!#B4+4!3$?MQB6!vQ,!vH=3!vH&1!vH1A!{@241!{@0nO2SB8!{C5SB9!v|72!v|YQB9!v}00!v},0!v}%nO!#[PUQB9O!0Y^1QB9!wt%!tt%!1<U8QB!1<S1QB9!1FA%!wy2C!wy-5!wyE!v~%<b!wj0!#5F-Q2xQ!#4f'!vx0!||'SB:!v~S!tD%B6!#BN/!1g5+3!1g5$3mO2O2SB;!#<X$B<!w/&SB=!w2I6O8SB>!w536!x+%!w5A!1EA1QB6!w5%SB?!w83B!w8-!1hF5SB@O2SBAO2SBBO2SBCO2f0Q<bQB:QBCg03b>!vp'!'vc$B=QBBg03cPp!-0+Up,2HA!w#&5Q!vS$Q5zg03e0!s<&4Q!vq$Q1sg03fZ!t3ap!,?<%3o!wx$Q1_p+03lQ?4p+03cOCQ?MO7Q8GOB!uR$>QBAg03h9SBD!tH\QB5Q5zQA~Q!sk`4Q1sQA}!sk_!~z%1_QB3p+03k!$Dq~!$Dq?>KQ!'WX6\O!+;B~!+;BGveQ86Q4WQ4RQ4!0Ja$ZQ1_!/|0'SB!&Bv&012pSBF!vb~!vbBpQ>r!'sS4!vb~!vbJ1{Q>x!'7y$BGeQ2ZQ1?QB3O2g03iXSBH!#EV+O6Q1!%qo&1_f0O2!+;]$!w:'!sc'8O2!%>I&g03jnSBIQ4W!sD&!#<['!#?&$4W!sw,2O2SBJ!&==$BE!#9?'pf0Q4RQ!tX+o!tX%!s\'!%sF'!&iU$!%{;%!sn'>xO2SBK!#Wv$!s;+!&i&$BLQ8CQBJQBK!sA+!&hf&BJ!%z_Af2!1d+$!-0v%BM!&hc%!&g+,BL!z,%!'on-!'3M2!$NZ2!$yS->:!%VX-f2Q7GO4!%xPv!$du%a!$du$BNQ!/A3-!$yaAeQ5X!sg&BNQ5Y!%I4,!$Z>+!,Zk9i!s@;>!,[G;>U!-4K;Z!s@<\!s@;:Y!,\WQ!v&@;a!vWZ;aQ7V!vW/!-X\$!s$-!$\LL!-/PH!zP>!|g%>=!~>,>!4b$$7nf3Q7nf4Q7nf5Q7nf6Q7nf7Q7nf8!,p#%1{!$&S%BO!}K%<@O2!%Ks$!s$/!#@S,!$\u-!--'Gf!,q;&!3BI/5!t{%5Q2!3fx$:zO2SBP!sN'!';Q%!sM-M!~a%Q!sH'C!sH4F!sH%R!sH'@!sH4A!sH%!,qk&!2Fg&!sH->!sH%T!sH%p,1S!sC-7O!#nF%1{Q3F!s?,;y!s\%U!#8y'f5f2O:!x`$!#8x$!&#l%!s2$Og03kJSBVQ!$$J1!-QU%4!s>2p!$]E$!s>4!2{>1!sC3@!sC?!2c^/!sC3!/lY&2L!sC5!#\T+T!s`6!2I@-!$&b$!s$1!z%%WeQBVQ5a!s4%X!{b%Oi3w2x0!{V$wOB!#>7~!#>7??AQ?B!'Ty-40O3SB!&=r~!&=rG|!#Aq7s!#Aq,Z!#Aq/[!v`~!v`BDQ?F!'_L-!v`%!up%!#Ao~!#AoC?G!#Ao%]!#Ao&A}O2SB^!#@;$!#Pj%_!#An/s!#An0sQ2YQB^!#Af&Q!#Aa$B^!#AO,s!#?G$`!#AO%!$dj%!#AO,_!#AE+s!#AE+!&`^$!#AE&!sd&?GO2SBa!#AE%!s;'!&`?$BbQ8CQB`QBa!sA,!&`3%B`!#AEFBM!&`1%!&_',Bb!#A;-Q!#A+D<<!#A+5SBc!#A/|!%fE%7O2SB!'p]$SBe!#A:Ze!#A:j!uFWBd!u,[!-5_$!u,,>TO7O7SBf!#?aU!#?45V!{\,?!1PI$!#?4%!zF$!#>j%;lO2O2!-/?$SBg!#>c@!#>E$BT!s+$S!s+$R!s+$Q!#>]+!#<,+!#<b'!2Y'$BPO!#?r'QBU!#=-$f2O5SB!2,+%!~C%p!#<T,QBWeQ!#9T'!#9N~!#9NG>]Q>^Q!#9>~!#9>G7D!#9>'L!#9>+5z!#9>,i!#9>/j!#9>~!#9>@[Q?]Q!#9-~!#9-Kb!#9-%k!#9-'~O2SBlQBH!#x9'Bm!#9--5z!#9-/!&Nv$Bl!#9-2l!#9-+5z!#9-$n!#9-%i!#9-0LQ!t/%!sR'!#9-+b!#9--!sd&?bO2SBo!#9-%!s;'!&OJ$BpQ8CQBnQBo!sA,!&O-%Bn!#9-JbQ?hQ!&MS,Bp!#9-E!#8d~B!-F#%Bq!#6RZqQ?!#8Y7!#6Si8]!#6S,\!xt%!#63AQ!#55S<bQB?QB@Q;JQ;O!-pdfM!-pd,M!u6$Q1|!,+l$Br!-pdBMQ3!-O}&!sX%s!-po~!-po~!-po$!,/V'!&@s;Br!&@a~!&@aF!-po+M!-po'3D!-po$Bt!-po9!wo$Bs!-po~!-po~!-po'=RQ!-poGB!'O/~!'O/GO4SBuO@!-pl0M!-pl'BvO2Q<7Q<9!}{d!&g7&M!/HR1!~,+!&Hc%!}X%w!/HJK!yK'!/H?~!/H?~!/H?$!~1Fw!~1~!~1K!yB+NQ!y1$!y'kN!y'3N!y'14SO2SBx!y'M!/&#~!/&#~!/&#%!/ND%!/&#CBx!y'~!y'K<6!y'+<8!y'e4M!x~,!s2$!#93'!xt%y!#93A!xj~!xj~!xj,!#93$!xjFy!xj~!xjSBv!xj$g03lXSBz!$%:\!$5{'6!$5{-43O2SB{O3SB|!$5~'5zQA~p+044!#SV~!#SVD!#e~/6O3SB!-4p$!#Sf~!#SfM!#SC~!#SCF!#e[/!v=$~!tu$!v=~!v=BBkeQBl!#R%$!#W,-!-6a$BiQ!5}8/5zO2SC!#W3'!vk&!/30~!/30O!#OD&!'eU?;UO4SC!%XpC!/Ndb:Z!/Y@$C2!&QE$7KQ!1^O+C3!soA!/w>$C!,Ad'7SC4!#d7B!sw@!%P>$!sw+!#T2A!%Pk$!-9%&!#|+Or!wJ,!yY%@bf0O2SC5Q!/x\$@`O2O2SC6!sF&?\!/M>$3O2SC!0<T$f2Q8]O!#{+<r!&9h/1SfNO4SC!tf%!|X~!|X@!/$o;!u]'b!|X%C0O2!}$,!#8l^B|!$;$$!#8D~!#8DD?AQ?BQ!#84~!#84G!#w4/!#vi~!#viFQ!#7|~!#7|H]eQB^!#u/$!#zC-!#7|%Z!#7|01sO2SC9!#7|~!#7|x!#7lD!#65bC!#65S!'ke'!#65Z!#5p+EQ!#5g+>V!#5g>Q!#5T~!#5TfG!#5T%9O2!zX,!#5T]!#G<%_QB{!#Ft~!#FtE!$Hi8b!$Hi~!$HiT!$HF~!$HFX!v?~!v?J!$H;,{O2SC:!$F_'43O2SC;!#6:8E!#6:1_O2SC<!#6:~!#6:~!#6:>!#6/9!#F:B!,jh$!#F:,!#7$_!&Q6$!#7$O!,+_'!#F7]!#F,$7o!#F,%!xk&>q!#78-=!#EyI!$%|+L!0?b~!0?b]!#7M&>x!#7M%<O2eQC:QC;O6!$8>$COCOCi3x3A5!&ed$xi3y3A!&eq%yi3z3A!&f7%zi3{3A!2#l$3{i3|3A!2$3$3|i3}3A!2%0$3}!$_R$f:f1g03n7f1Q3?Q3?Q5]f0O5O2i3~2HrpB013~!wi$0!'@i2i403HmspB21!30\$3[i414__r!ul$41pB0140i424Hinv!s4$!3-0%n211100001012!s/$0!$@9$[i433Hf!tF$43!sSE42HR!sR$4!sRC!u:$!sx+0!sL-124000i451e!u-$5i465Hacc!uQ%6i474Hac!uK%7i484Hsok!s4$8i493Hf!xZ$49i4:3Hv!s3%:i4;5Hpin!sk%;i4<4Hsc!wC$4<i4=4Hsc!vT$4=!%'4XY!$tl%W!$s73!2Ey$X!2EygV!$ga+V!#92$TO!$kd5!2Ey8U!%3f?[!%'1Vei4>3_H3!xc$>i4?3Q96!s3$?!yDE@3Q88!sS$@!xw7!sS1A3_H!tE$4A!sSEB3_H!{V%B!tUEC3_H!s3$4C!t$ED2_H!sR$D!t#?2!{H&4Ci4E5HSPL!v@%E!t/+0!{}=!t%,!sL7!~6%F3MZm!zm$Fi4G2T6!s2$G!v>%i4H2A!wL%H!t?Ci4I2A5!sR$I!tkHB!sLH!vhD!u_2!w6<J2A!x7%J!sREK2A!x6%K!sR?!wb+Ai4L3SST!s3$L!t,EM3SPB!sS$M!uTHB!sLH!vHlN3SSS!sS$N!sSEO3RTC!sS$O!vJH>i4P2MP!s2$P!t,EQ2M!tY%Q!uTHA!vn~!vn\R3Hsc!sS$R!sS'!~I;i4S2H!vm%Si4T3HG!#;L$Ti4U2MF!s2$U!t@EV3HA!}y%V!sSEW3HRD!sS$W!sSEX3HR!tn%X!sSC!sF+!#37;Y3_H4!ss$Y!sSC!sL$>!sLHA!sLH!xr~!xr1!xE%Z3HS!#7`$Zi4[3HRZ!s3$!vCF\2H!#32$\!yS+!#7s;]3HHIpB214]i4^3Hfl!s3$^i4_3HFK!s3$_i4`3HKF!s3$`i4a3HIN!t/$ai4b4HOU!#4v$b!tiEc5Hstrm!sU$c!yREd3H!#5M%d!sSEe3HH!zT%e!sSEf3HPV!sS$f!sSEg2HW!sR$g!sREh2H!#4,$h!sREi3Hsp!sS$i!x~Ej2H!#G_$ji4k3P1!sl$4ki4l3P2!#<4$li4m3P2!#@9$mi4n3P2!sM%ni4o3P2!yf%oi4p2P!sL%pi4q4HFR!s@%qi4r3HA!#3<$ri4s3HDI!s3$si4t1!tN%ti4u5regs!t%%ui4v1Y!s1$!&HF$oi4w2m!#<$$wi4x4regs!s4$xo").
Qed.

End Walk.
End FXG.
