(*                          (                      ; for          's K_DEF and          's K_INF, spec                 ): closing
   [MemInvPc] after dsl_serialize on a library kind (K_INF / K_DEF), UBSan r2. The DU r2 port of      's plain
                            (        / unit-d Orig r1, 238 lines, never compiled; its UBSan twin                    is not in
        ), name for name with U for P, over the DU Tr2 vocabulary. Tree path D17b/DU/Tr2/Sp/SerFrameU.v.
   The serializer writes below the caller's sp, S's 20 bytes (the caller's struct at sp + P_S_OFF = sp + 264, ABOVE sp) and
   dsl.c's static ser_win (the image, AddrU.d_ser_win, 32 KiB; PDSL_STATICS = its end). This is PA_minvR's close over the
   exclusion [serXU], in rpres form (DU/Sp/USpPres), over the FINE librep frame law LR_FRAME_S (statics + 88; ArmStmtP
   lr_frame_s, = DU minvc_close_pure's; at librepP it is LibRepP.lr_frame_s_ok).
   DU changes by hand (the rest is the plain text): PCONSTS_any = exists af rp, PCONSTS m (ac_sp F) (ac_k F) af rp, THREE
   rw_cells (band C @48: 2 C8, A @96: 6 C8, B @152: const_cellsB_size 112, ending at P_S_OFF = 264), each carried by
   pr_stk_serU; DU RMalloc_ifaceP; the agree lemmas of DU Tr2/Sp/PA_supd (top level). The ser_win facts are in
   D17b/DU/Tr2/Sp/SerWinU.v (ser_win_views, ser_win_freeU, serwin_stk). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep VmCells ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supd.   (* LAST: rw_cells_agree', bytes_at_agree' *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SerFrameU () := KReplay.lz_vm "##j6I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00C;!siU4D17b2DU3Tr28ArmStmtP:scratch_okI47Corelib4Init5Logic3and00!sA82eq!s@49Datatypes4bool00C!ub^8zt_in_okC!xue3d_tK!tzA1!tz_9zt_out_ok!sl_:zt_dic!smc9zt_w!vX$!x#:x!x#?list!|=`<!s,%Blocks5bloc!tV-7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C!v5;3appK!vRA2!vr=prod!u;/!sF81!u[>Z!u6I1!tqB1!xEW3Lib4Step8rw_cellsC:!#4,\5DUImg5psegsC56Stdlib6ZArith6BinInt1Z3add!t3e<PDSL_STATICSI!upZ5Cells4cell00K!skf1C!{U@7Z_to_bv!t9g5!{523Nat;of_num_uin!#5h26!yn%4uint!ya47Decimal!sD%:!sD@3!sD@;!sD@4!sD@!tdA8!sD@5!sD@6!sD@9C4!zi&5Lists4List2In!s=79in_or_!#374!#6}%or!~'/!s@21C!s@78eq_ind_r!s^83and!v84!#8:+1C<!#>l`2Sp7PA_supd?!~a'!sM%'!}x<2le!sB>t!sB<6of_na!#=B<3nat!v]4!sE21C>!ugd9SerFrameU9CloseSerU>TransportsSerU;pr_img_serU!xv+9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!xa:q01!sfB5mkrel!z%9iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!xd@0I!sj5:ZM!su,!z#$!x|$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#?;<uni!t\?4ki!~u%!t|D5!sJF4K!uHL!tA77EnvRing5PExpr03!sIE1!t?D3Op2!spG!#34<!va%!t8J5!sm<6option02!x9<8B!v;&C!zb@CZ!sT$Checker_sound!sXA=!sX0C!zv<4find!u7,!#E65!y?G3!sJF7!sJF6I!#;E:!#Py85False00!#4_73not!#DZ^=R!#Kv$_iface=r!s3%staticC!#Bc_:!#;p$sizeI!yRC0!t9[3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!#;v~!#;v0blk_serU!#6~?3!sD@1!#QQj8blk_addr!swp!x\$!swV4Spec5Stdio9stdout_st00!{@_:!st$Files;!sy&file!syj:file!#Ov%!ufco_active!so\6Prelim7zlength!t_b6so_buf!slb8so_first!v=flbf_nl!#G\;4land!#Pf@;bv_unsigned!#6F+!#K}$7ListDef6!t}$n!#XS;6!v|h8to_bytes!#=-<bool02!#WS_>!#Kp'bound!#Vi<pow!sC<>pow_pos_nonneg!#:;74True00!sj<:pow!sf9!ug,:comparison!sp>7!sL%e".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** what dsl_serialize may write among the caller-visible addresses: the stack below the caller's sp, S's 20 bytes, ser_win *)
Definition serXU (lo sp : Z) (a : Z) : Prop :=
  (lo <= a < sp) \/ (sp + P_S_OFF <= a < sp + P_S_OFF + 20) \/ (AddrU.d_ser_win <= a < AddrU.d_ser_win + 32768).

(** a big CB cell's size as a Z literal (lia's zify does not take [Z.of_nat] of a large nat literal) *)
Ltac csz H v := match type of H with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with v in H end.

Section CloseSerU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.

  Section TransportsSerU.
    Variables (lo sp : Z) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (serXU lo sp) m m'.

    (** image data outside the allocator statics and ser_win rides through *)
    Lemma pr_img_serU : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a ->
      ~ (AddrU.d_ser_win <= a < AddrU.d_ser_win + 32768) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros a Ha H35 NS NW. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| exact (NW X)].
    Qed.

    (** a block of L rides through *)
    Lemma pr_blk_serU : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| Lia.lia].
    Qed.

    (** the stack at / above sp outside S's 20 bytes rides through *)
    Lemma pr_stk_serU : forall a, sp <= a < 2^64 -> ~ (sp + P_S_OFF <= a < sp + P_S_OFF + 20) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof using HP CE LOSP PR.
      intros a Ha NS. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply PR; [Lia.lia| left; Lia.lia|].
      intros [X|[X|X]]; [Lia.lia| exact (NS X)| Lia.lia].
    Qed.

    Lemma arena_chain_serU : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) ->
      arena_chain psegs m' head ar LA'.
    Proof using HP CE LOSP PR.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agree'; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_blk_serU (b', A, sz)); [unfold L; apply in_or_app; right; apply in_or_app; left; apply SUB; left; reflexivity| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma librep_serU : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof using HP CE LOSP PR LR_FRAME_S.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk_serU b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk_serU b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_img_serU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma scratch_ok_serU : forall d, scratch_ok m d LA -> scratch_ok m' d LA.
    Proof using HP CE LOSP PR.
      ltac2:(KReplay.run1z (kr_t_SerFrameU ()) [] "#&0Cp%1p%2p%3p%4p%5p'2g0000g001<S10g002ES11g003FS12O3g004IS13p,1mf0p,2LA!s;$5]S14g0068S15g006RS16g0072S17g0087S18Q10Q11Q12f1O4S19O1g009>S1:O3Q14Q15Q!s[$9^S1;Q19O1Q!sA3:dS1<!sA9;kS1=!sA,g00=1S1>g00=KS1?g00=kS1@O1Q1?Q!s-%>!t`$0!s/Ag00?9S1AQ1A!s=$!s/>?g00?Wg00@:S1Bg00@XS1CQ!s%$g00A=S1DO1O1S1EO1S1F!s2%GO1S1HQ1H!sj$!s/2!uV%!u#%!w5$g00AbS1IQ1@f;g00B?S1Jg00B_S1KQ1K!u'$AO2S1L!s-&Mg00C?S1NQ!s9$Q1N!sJ%f7f3O4g00C_S1OQ!tw'!tz%D=S1P!s:/!s%-FO1S1QO1S1RO1S1S!u=%TO1S1UO1S1VO1!s$,S1WO4S1XQ1JQ1MQ!tT58f4O4Q!sL%Y!sL<9f5O4Q!tu1Q1PQ1U!t;1ZO4S1[!sm<:f6!sm9T!sm1\!v7$DbS1]Q1MO1S1^O3!s$%S1_!s,%`Q!{Y$EBS1ag00FHS1bp,1mg00GPS1cg00Gm!t:$!vO$dO2S1eQ!ws$I<S1fg00JAS1gg00KFS1hQ1BQ1SO1S1iQ1cf6!sa$!w,$jO2S1kO2O1S1l!uR$fQ1gQ1hQ!sQ%5Q!sI%m!sI%n!sI64!sI&o!sI%p!sI63!sI$O2O1Q1]Q1fO1O3S1qO3S1rO3S1sO3S1tO4!zS$aQ!uc%Q1k!sq%g00KlS1ug00M1S1vg00MPS1wg00MmS1xg00NKS1yg00Nig00OGS1zg00OeS1{!wC1|f2O2!tR/}!tC4m!u6'uQ1vQ1wQ!t#$PCS1~g00PaS20Q!tB$Q?Q!t,1O1S21f1!t/022O!t+0o!t+320Q!t{$Q]Q1~Q1x!sz63f0!sz14O4S25O2S26O2O2S27O2i202j3pB0120O2i212j2!s4$1O2i222j1!s4$2O2i232A4!s4$3O2i242A!s^%4O2i252A!s^%5O2i262A!s^%6O2i272p!s^%!t>$82p!s^%8O2i292p!s^%9O2i2:2p!s^%:O2S28i2;3LA0!s8$;S29O2S2:!y#$2Q13p,2m'f2!#8A%f0!#6v$Q17Q!#8#-3O4!#7A2Q1;!sI0!v6$;!sL5<Q!s<7=!s<-!t\,!t%:5O4S2<!t%8<!t%8<!t%1!u]+6!u]4!t717!u]7<!sI08O4S2=!tD8=!tD3!si:9O4S2>!si8>!si/!u,+:!u,4!sw1;!u,7=!sI0<!sI,!t%%!sN:=!sN/!tO+>!tO4!s\1?!s\1>!#<y'29!sj+B!sj-!sD'8!#=BIQ!#==G!#<ZKQ!#<U$<Q!#8A$Q27O2!}s'!}m'!}g'!}a'!}['!}U'!}O'!}I'!}C'!}='!}7%!ut+F!ut-!uc~!uc=>!uc~2!uG~!uG<?!#>K&!#?i'!#?L'!#>f<;!#>f$\O4Q!#>8+!v5z!xj+J!xjF!v@wA!v@W=!v@~!v@,!u|~!u|3B!u|=!#Du55O4Q1ZO4!sI<>!v>~!v>'!yP+N!yP=!vIwD!vIN<!vIE@!vI~!yY3!v,wE!v,4!#L,5!#LS&!|_>!vGDA!vG~!yb+R!yb4!vRwG!vRE;!vRE?!vREC!vRx!v6|H!u?<8f3!v,C<!vPE@!vPED!vPv!yt+V!yt-!v[tJ!uJ<:!v[E>!v[EB!v[EFf6O4S2?!v^l!vBsK!|~>!vBD?!vBEC!vBEGf7O4S2@!vB81!#T8/e!sk$!#WN07!#Wq$2AO2O1S2BQ1sO!u0$!s`/2AQ1}O4Q!#T'$!w=S!zm+Z!zmF!wHSM!v7<=!wHEA!wHEE!#Rf$C!wKAI!#Pm$D!wKZ9!wK&E!wK%F!wK9E!wKY!w/jN!~J>!w/DB!w/<2?!vxAJf:O4S2G!vxZ:!vx&H!vx%I!sI'lQ1r!sk$!w'3HQ!#^_5kQ22O4Q25!w@%!wBK!{_+^!{_=!wMSP!vH<@!wMED!#gD+2!#8,<H!#Ye$K!w_ALf<O4S2L!w_Z<!w_&M!w_%N!sI68!sI&O!sI%P!wy;M!wy62O!wyS!w]aQ!#3j=!w];2C!s=9D!w?AMf=O4S2Q!w?Z=!vt&R!vt%S!sI&2F!sR'nQ1q!sv&!vs3R!w07EQ!#fp2mQ24O4!w?I!|2+b!|24!wJSS!vQ<C!wJ=@!{u&T!sc<Kf;O4S2U!w\AOf?O4S2V!w\Z?!w\&W!w\%X!sI6;!sI&Y!sI%Z!x#'B!wv=W!wv7Y!wv32A!wvH!wZX!vu'!#3u42K!wW9L!w-APf@O4S2[!w-Z@!vc&\!vc%]!vc'!#4-&2P!s['p!#n=+!v|:\!v|7M!v|4O!v|F!{l+f!{l-!w/PV!vg4?!v~9G!{W&^!w%<Nf>O4S2_!wOARfBO4S2`!wOZB!wO&a!wO%b!sI6>!sI&c!sI%d!wi'!#=[-!wiBa!wi7c!wi4H!wi@!wMOW!{V'!#3V32U!wV9V!w,ASfCO4S2e!w,ZC!vb&f!vb%g!vb'!#3g&!#3M/!vkBf!t-'uQ1|f3!#wG-!sR4W!w&4Y!w&>!{e+j!{e:!w5;!#^h32D!w+9Q!{\&h!w/<QfAO4S2i!wUAUfEO4S2j!wUZE!wU&!$#e$2!$#e6A!sI&!$#e$2!$#e&!#=?/!woBk!wo05!wo@m!wo4R!wo8!wSF!ya%MQ!#3a42_!w\9`!w3AVfFO4!w0ZF!ve&o!$&a$!vY%!#3l&!#3R/!vkB!$$M-|f6!vk@a!sR,21!$&V0O!#412!w&4!{k+n!{k1!w5;\!vm4L!w+9[!#J3@TfDO!#VbAXfH!wO\H!wO&p!{6%q!sI6D!sI&r!sI%s!wc'!#=4-!wlBp!wl08!wl@r!wl04!wl=\!wl0!wP=!tv%MQ!#3d42i!wY9j!w6AYfI!w6\I!vk&t!vk%u!vb'!#3r&!#3X/!vtBt!vt09!vt@k!vt05!vt=!$34,23!$2Z0!w3'!{q+r!{q-!wA8_!vy4V!w89e!{kAWfG!{kC[fK!w[\L!w[&v!#4<-!{q'!{W0!wXBv!wX0<!wX@p!wX08!wX=!{w/3!{w3!{c-!uZAM!uZ&w!uZ/!z=8!uZBw!uZ0=!uZ@t!uZ09!uZ=!z]/3!z]3!z20v!z2-!uhAO!uh$!|v%x!sF6K!sF+!sC6G!sC32g!v8C1cfP!w'&y!vB0@!vB@v!vB0<!vB=!yG/3!yG3!xt6cfQ!t]&z!t]0A!t]@w!t]0=!t]=!xJ/3!xJ3!ww-z!ww8cfS!tk&{!tk0C!tk@y!tk0@!tk=!vs/3!vs3!vH3!v>/21!v>5!v;93!v;5!uh&~!uh7!u^/21!u^5!u[93!u[5Mg00R;S2|Q1Mf0!sR$!#5f6^fNO!#bNAbfR!sICffVO4S2}!#6z@jfZO4S2~!#6}2S30O3S31g00RRS32Q1@p,2LB!#8l$!vD$p,3LBLO3S33f1g00S0S34Q2|Q1@f1!sS$O3!s5'Q33O3Q!sm+!sb&!s]%JS35!s]/A!s],!t1'g00Sd!#:D&!#:?%o!uJ<_fO!v;CcfS!sICgf!sD$!v[?kf[O4S36!v[57O3S38!u$+!uE%2f0O3i2<2LApB012<!v/%foQ37f1Q!v[,fo!vX/7O3f0O3O5!v;$f?O6O3O5O3O!vT%Mf1p,1!wN$9ei2=2Hb!t+$=i2>1!s1%>Q1MQ31Q39pB1000pB112>g00TBS3:Q1!$Fa5p+01CO4S3!$F'5;Q!s<+S3<!s?-<!s?/=!s?-=!s?/>Q1!$AH+!s-+!$A/~!$A/+`!#3E,2m'Q1eQ!$OR1!s<$k!#X+2!s<$!#O80!s9$oQ24O4S3?O2S3@O2O2S3A!#epB!s-&!$AtS!s-&;S3BO2S3CO2S3DO2S3EO2f~Q3:Q3<Q3Efz!s1$=Q3Dfv!s1$>Q3Cfrg00T]S3F!w:+3BfnQ3F!w?~!w?,!#E:7y!$Bc&!vR}fj!uXC!uOwx!#39&!$?QNt!$-O;!v=uff!v5:!v+ww!v+=!u{4o!$&vDs!vF~!vF'fb!v>1!v5wv!v54!#=45!$%}Cn!vOEr!vO~f^!vG$!v>wu!uG<e!#}#Di!vXEm!vXEq!vXvfZ!vPC!vGSt!u6<d!vGEh!vGEl!vGEpf`O!#TqB!#<^&!#No3`!#Jm$3G!#Nr$!$0p22m'Q3G!#=$$!#<R$!wASfV!w9:!w0Ss!uw<c!w0Eg!w0<36!v|Aof_!v|]_!v|&H!#S59[!sF&IO2O1S3J!$+;6!wI$H!#AK63I!#AK$3?O2!waOfR!wY1!wPSr!vK<b!$#y<}!s=9~!wDAnf^!wD]^!v|&K!wD:Z!sF&L!wD%M!sI6V!sI&N!sI%O!$#|8!wS$K!wi8L!#F633N!$+wMfN!wq$!whSq!vo<afQO!|:BefU!sICifYO!#4DAmf]!x$]]!w=&P!x$:Y!sF&Q!sF:U!sF&R!sF72zO!$t//!x?;P!x?8Q!x?5R!x?FfJ!x77!x-;p!vu<`fP!wc&S3!$29<dfT!sL+!$1z<hfX!x4&S3U!sL<lf\!x7&S3V!x:$S3WO3S3XO3S3Y!xCM\!w[&Z!w{:X!sF&[!sF:T!sF&\!xC8y!xCI!#~X&!#^u$L!#^u;!sS$[!xZ5\!xZ>fF!xR-!xI538!vF=3J!ug6W!ug&]!ug8{!#e<-x!up3S3^!uF5I!us0K!us/S3_!sV5]!sV,21fG!sV1`!v812{!v86fBQ!#X2%!{J5nQ30!yQ?!#76'3O!v:6R!v:&a!yC:N!sF$!y&7S3bO4S3c!#7P4!v;/J!uc1dO4S3e!sY3N!v>0F!sY1fO4S3g!sV0!#|8-3fB!sV1hO4S3iO2S3!uO$kO2f>Q3:Q3cQ3kg00U7S3lp,1m!vF+3bf:!}a$4g00VRS3mQ1ef0O2S3ng00VnS3of0Q1cQ1eg00WJS3pg00WjS3qQ!s%~qg00XI!%$L0!s$US3rO1S3s!yf%g00Xhf1g00ZZQ14Q3m!uN$O!%010!s+/P!s21!s/+E!t'%t!tLCuQ1dO2S3vf1O2S3wQ3of1Q1cQ3vQ3sO2S3xO2S3y!#j5$!sF11OQ1RO1S3zO2S3{O2O2S3|g00[A!sP$y!sV3Af0i2?1x!|E$?Q3zO1S3}O2S3~!ur$[j!sX$wg00\PS40p-0Q3wO2Q15!s1%Q3wO3eO3g00\j!#Cb%3o!t#$!sz'o!s=%g00]O!tK$f0O2O1i2@1y!sJ$@!sP%f1f1Q40Q1Af1O2Q3xQ3~g00]m!s}&!s%0c!t1/!s1:c!sS&!sz$g00^S!tX+_6Q1c!tX&4O2i2A1m!s]$Ai2B1n!s1$B!w8$v!se%Q3v!ul$!s1%Q3vO3eQ3sQ3}g00_Zg00`?S41!tp,3pQ3p!th:4!u^&Q3pf0O!#=B&?Q3rQ3z!sA'zO2O<OBO<O6f0O4S42Q3|!t'$]g00`^S43O1Q1?Q43O1g00aJS44!v[&S45g00ahS46Q1A!sE$bFS47g00bjS48!s;'cUS49g00d4S4:Q4:g00dTS4;g00e4S4<Q!sQ&Q49Q!sG$Q!sB%XS4=!sB:f<S4>!w'%fgS4?!s1%gJS4@!uM$uO2Q!s1%!{M$4AO3S4Bg00gmS4Cg00hTS4D!sF$DO2S4EO4g00i7S4FO7S4GQ!tH9Q!tC$Q4Eg00iWS4HQ!tI$Q4B!t<&!vn$3O4Q4FO7O7S4Ig00j>S4JQ4:O1Q!uc9!t<B!u>%!%;y1!s%%!%>$%S4KO1S4LO1S4M!s7%NO2Q4CQ4E!t[&!uHCQ4H!t8@!s%A!#4'$D!t\'OO!#4,?O1S4PO2!vE+O8g00j`!tn,;O2S4Qg00kBf0f2!zk$6Q1:!|'&6g00l4f0!$6m$:O3dg00l`!xs%m?f1O3O4S4Ri2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x!%79$!#PQ$4Q3mQ3vf0O2S4SQ3of0Q!#5H%4T!sE&4N!#3P$of1Q!uM$2S4U!#ou,Ff0f3f1O2i2G7__arith!t?$Gi2H3Ha0!s3$HQ4UeQ!}5$p-!}R$1]Q!}3/Q45Q!|w&Q47!x:9!yt:Gg00m]S4V!sE7f3O6S4WO7S4XQ!zf+!zO[!y7>C!y:1Y!s,%Z!y;?[!{'2O8Q4QQ4R!x?%!x3%!x&%!wz%i2I4__!%<C%I!vf'4Q4S!#4^$\!wv$[!s3%]!wj/!s+$If0Q3of3!xQ$S4^!w}$3!wr%!wk']!wk,!s%+!wtZI!w5'g00nAS4_!#5C9neS4`!x_P!x+UP!s+7!s/-!wu%!wb/aO1S4b!wz5c!#4#3WO7Q!u7~P!u=4C!u73!#AFC4d!u+4!|;94O6S4e!uG~!u54!w&7f!t|J5O6O7!tb<!sZ96O6!#8zG?!ycO!s/$!~JAgO2Q4A!#<',!s$&6!~SC!~K%i2J4__!%H+%Ji2K4__!%HH%Ki2L4__!%Hd%L!}p34Tg00oIS4h!#7w&cf1O2f2O2Q!s:,d!s:$3!s:0f!s:$!$2Y$f5!#Fq'4gQ1d!#P9&!#IU%ocS4i!#3w'!#3}1!s+$J!s+$K!s+$Lf0!t/$g!t?$3of3!s~$f!s~&!s8,d!wB$EO1!s=0!#JW5!}~+a!wB5!#7q6PQ!#=[32O2f3f1O6!#5g-g010@S4jg010Yf!sO$!#5w/!#5qY!#:$,_!|vPe!zz`!#5V4!#5b4F!v_5!s$1S4k!#ET+OQ4MO1S4lO2S4m!{D/!{>J!{6%!zl-\Q14f3!z',kQ4l!#?[$nO2Q!y{C!yo&k!{0%!#;$$4!#;$0j!{E'kf1O2Q4nO2O1eO5i2M2Ha!t^$Mi2N1!s1%NQ!#A^%nQ!#T>+Q3pg0121S4oQ3^O!yT&!#PZ$15g013:Q1GO1S4pp,2m'g013\S4q!yW%p,1mQ!s3'O3!t`$5Q4pg014[S4rQ1b!sI/3Q4J!st&sO!yv$!sV&Q!sQ&2m'Q4qf2!sR%!sJ$!v=%O2!vE-NeO6Q3:Q3eQ3jQ!#W3-3LQ3df6Q!#D?+If0!|}%!uf$3IQ3pQ4oQ3_!ua,g015XS4tQ3Vf1f2Q3VQ3!#^t$MQ3SQ3V!$6G%M!s@$YO3!sE-T!sE3X!sE0U!sE3WO3Q35!sE'V!sE21^O3Q40!s4%O2!#at'2!uG$!}U4g017J!z$$4Q1Af2O2f!s:$h!|b$O4S4u!#E^Z!}P@?!}V'!|G%jO2O3S4vQ4CQ!#Nh%C!#Dl$2S4w!|U&S4x!s|Bw!~N-v!}K-KO1S4y!#Nk/Q!#Nc_E!tw$!tg,z!tgN!uk+\!t_0!#FlDO4__x!#;9$O!x<'!#\+%f0!#az$4{!#Fl$|!#38+{Q!up$!}F&3mf1f2O2S4}Q3of2Q1cf1!tY%2!|/0!#3N$Of0f2f]!#G?+!sj%g018FS4~Q3VO1S50!#M%+1cQ50g019WS51!sE$!t$%eO!#<~$M!#3M$!}3&gQ3i!}31NQ3ff2!uQ,3]!}31]!}3'`!#3n,4tQ3U!}-%U!}-1U!|%,U!}-6!sE1X!|g0U!sE3W!|g,U!|g+!|e:Q!|E]!{J[LO1S52!{JQ!zuXZ!zuP!zm3!zY152!zY,!zP1Z!zP@Y!zP3Q4~Q3UO1S53!zK13Q51!s@$!zF<!z=/aQ3hf1!z=,2{!z=02{!z=&!#ir-!$NF0!zT1T!zT%T!zT1T!yn,T!zT&5!zT-!sE1X!z5,T!z5&!z3~!z3Im!y{~!y{%W!y{n!#Ah$!y{7W!y{@U!y{8TO1S54!y{14!y{$T!y{<O4!s$Ii2P3INL!tB$Pi2Q2C!#LB$Qi2R2C!#8I$R!#h1$n20010!s#$12!s/&i2S1H!sK$Si2T2C!#Xh$T!sW+1!sW3!sR'U2C!s2%U!sR'1!sR<V3E!$PF%V!sSC!s+$0!tM712?!sL11!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLCi2W2F!{9%W!ycEX2F!zt%X!sREY2F!{<%Y!sREZ2F!{7%Z!sRE[1d!s1$[o").
Qed.

    Lemma allocinj_cells_serU : forall d : DS, allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof using HP CE LOSP PR.
      intros d (E1 & E2 & E3 & (rest & ER & E4)).
      assert (IMG : forall a, PAEF_EXT <= a < PAEF_BLOCK + 24 -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
        by (intros a Ha; unfold PAEF_EXT, PAEF_BLOCK in Ha; apply pr_img_serU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia).
      split; [eapply rw_cells_agree'; [exact E1|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      split; [eapply rw_cells_agree'; [exact E2|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      split; [eapply rw_cells_agree'; [exact E3|]; cbn [cells_size csize Nat.add]; intros a Ha; apply IMG; unfold PAEF_EXT, PAEF_BLOCK in *; Lia.lia|].
      exists rest. split; [exact ER|].
      eapply rw_cells_agree'; [exact E4|]. intros a Ha. csz Ha 4096. apply IMG. unfold PAEF_EXT, PAEF_BLOCK in *. Lia.lia.
    Qed.

    Lemma vat_serU : forall c, VAT psegs m (sp + P_V_OFF) c -> sp + P_V_OFF + 648 <= 2^64 -> VAT psegs m' (sp + P_V_OFF) c.
    Proof using HP CE LOSP PR.
      intros c V SPB. unfold P_V_OFF in SPB. unfold VAT in *. eapply rw_cells_agree'; [exact V|]. rewrite vcells_size. intros a Ha. unfold P_V_OFF, VSIZE in Ha.
      apply pr_stk_serU; unfold P_S_OFF; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_serU : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof using HP CE LOSP PR.
      intros [U1 U2]. split.
      - eapply rw_cells_agree'; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_img_serU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply rw_cells_agree'; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_img_serU; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma prelro_cells0_serU : prelro_cells0 m -> prelro_cells0 m'.
    Proof using HP CE LOSP PR.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_img_serU a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia) ltac:(Lia.lia))
        as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_blk_serU : forall b A bs, In b L -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof using HP CE LOSP PR.
      intros b A bs Hb LOb HIb BA. eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply (pr_blk_serU b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_serU : forall so, stdout_file m so -> stdout_file m' so.
    Proof using HP CE LOSP PR.
      ltac2:(KReplay.run1z (kr_t_SerFrameU ()) [] "#%f~p%1p%2p%3p'2g01:hg01<3S10p,1mf0O2g00=1S11g00?WS12g00@:S13g00@XS14Q!s%1g00A=S15O1O1S16O1S17O1!s4%8O1S19O1S1:Q1:Q11Q!s/'g00=KS1;Q12Q13Q!sY%S1<O1S1=Q1=!sR$=Q1=g005]S1>g00EBS1?g00FHS1@p,1mg00C_S1A!t`5D=S1BQ1B!s:'B!s+'B!s515!tx'CO1S1D!s4%!s$9S1Eg01=FS1Ff3g006RS1Gg00?9S1Hg01>XS1If5O1g00GPS1JQ!tg3!t\/B!s>1!s%%C!t6%K!tUAL!t#48!sC,MO1S1NO2S1Og00m?S1Pn010!s#$20100Q1GQ1HQ!ty%Q1JQ1Lg01?aS1QQ!u>$@iS1Rf5O1O2S1SO2Q!sh00!sh4L!sG:g01AoS1T!sL%!v%;!s22!v+/4!we&S1UO1S1V!v2=!sL%W!t41B!sq1B!s84!swDX!uM3LQ1N!t3$5O1f2!u]+C7S1Y!u]/U!sf%Z!s6$B!s%~!v?'[!uAA!s$AS1\!u_01f1O;O4Q!}&$68S1]!u]%D@S1^g01D^S1_Q19f3O2!w94!~^$`!t%,a!yW$O3S1bQ1>Q1?Q!}q%!z5$0B?S1cg00I<S1dg00KlS1eg00WjS1fQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00XIO1!s$~!s$~!s$~!s$~!s$~!s$&S1g!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1h!#nR%DbS1iQ1dO1O3S1jO4S1kQ1>Q1]Q1=g01EHS1lQ1<g01EgS1mQ1HQ!#i?&f0O3g01FGS1n!s;'1O3!#ci$VRS1oQ1SQ1NO2!su$G!#iS%g01GOS1pO3!s=$;Q1HO1Q1Rf6O1Q1i!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pI1Q!#p/0!#e,1EQ1Ff3!#kj+7O1Q1OQ!#lu<7!#lu&Q1Q!vR&7!#lk$q!#lk?7!#lk>Q1T!sG%WQ!#jeHQ1Y!sW%ZQ!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1oQ1q!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%r!wh@8!whC8!whS8!whD]!sP$^Q!#m8$4O2Q!#lq'!x&B8!x&28!x&1r!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%s!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01s!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%t!wq@;!wqC;!wqH!#7`'Y!sW%!wqN7!wqN;!wq2;!wq1t!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%u!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1u!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%v!w`@>!w`C>!w`H!#7G'Y!sW%!w`62!w`::!w`N>!w`2>!w`1v!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%w!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1w!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%x!wO@A!wOCA!wOH!#6l'Y!sW%!wO65!wO:=!wO4!$1W,Q1cQ1dQ1eQ1hf1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1x!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1Q!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00T]S1yQ!$R73!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S1zO!#:E>!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-LQ!#fg${!{H<!uB$!#Cd,Y!ym1z!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+%|!x+@X!x+CX!x+SXO!#R;PTO!#:V2!x3=X!x32X!x31|!x32X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S1}!sJ2!w}1W!w}%~!w}6S20!sa2!x$5S21!x',W!x'9S22!x-2O!x-,W!x-9S23!x1<S!x1NW!x12W!x11~!x12W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu$24!|t@V!|tCV!|tHN!wl,V!|t:JO;S25!wl8R!wlNV!wl2V!wl024!wl2V!wl9W!wlEfEg00TBS26!w`5Q!v_,U!w`CU!w`5U!w`%7!w`@U!w`CU!w`HM!w`,U!w`:IO;S28!w`8Q!w`/S29!zf3!#E+0EO!#E+,S2:O4S2;!x8<!u|$fE!x8+U!x8%S2<!x;'7!x;$S2=!x>,U!x>9V!x>5S2>O2S2?O2S2@O2S2AO2g00U7S2Bp,1m!x>+28fA!ta$!~F%Ef0O2S2Cg00VnS2Df0!x,$Eg00WJS2Eg0121S2FQ2!#|q$!yI$g01Go!#T40SQ1}Q20Q21Q!#5'523fKO;S2GfCO5!tI'PQ1EO2S2H!s4$J!tk$EQ2FQ2G!t9%g01I;!$bO&!$d#$2I!s6$8O1S2JO2S2K!t^%0XhS2Lf2g00ZZS2MQ1>Q!t#21gO1S2!w$$OQ2KO2S2PO2!sO31!$ce14Q1[O1S2Q!ta$!tQ$RO1S2SO2S2T!sn$O2S2Ug00[AS2VQ2HQ2P!sy1Hf0i241x!|x$4Q2SO1S2WO2S2X!sg$g00[jS2Y!sb$Hg00\PS2Zp-0Q2H!~<$!s1%Q2HO3eO3g00\jS2[!x4$!t6%Hf0!t'&!s4$Q1Hg00]OS2\Q1of1f0O2O1i251y!sM$5!tX'OQ2Xg00]mS2]!su'!s%/J!t%0!s19J!sS&2Z!tE%^S!tP+_6Q1J!tM&4O2i261m!s]$6i271n!s1$7S2^!vD$E!sh%!y'$Q2NQ2Wg00_ZS2_g00`?S2`!tg,2!x@%!t_82`!so&2Ef0O!#>x&4S2aQ1gQ2S!sD'SO2O<OBS2bQ2K!s%$!s>%K!#6O%H!s=%O3eO<O6f0O4S2cQ2UQ!yt%!|K%3O2S2dQ2Df3Q2OO2S2e!yj&!s;'T!y7%fQ2V!s;$e!sA,XO2Q2Y!s6$dQ!x_&d!x_,dQ2d!x_$Q!xZ+2D!u`0D!s='\Q2D!xU'!xP/S2gf3f3!uQ%f3O2!xa%Q2b!uJ$2O4S2hQ2fg01IXQ2IQ!|c%i!t%$PQ2IO2S2j!}d&2JO2!s?'KO2!#3~&k!s/'l!sN'!s\$mg01J@S2ng01J\!t&%f1O3pB0000i282Ha!ts$8S2oQ2mQ2n!sf'!t'+pB1!sF$pf1Q2Zg01K@g01Kf!t4'O2Q2jeO1S2qQ2k!v'$ig00`^S2rO1Q1;Q2rO1g00a!{/$1O2S2sg00ahS2tQ1H!sB$bFS2ug00bjS2v!s;'cUS2wg00d4S2xQ2xg00dTS2yg00e4S2zQ!sQ&Q2wQ!sG$Q!sB%XS2{!sB:f<S2|!{~%gJS2}!{R'S2~g00gmS30g00hT!s>$5O2S31O4g00i7S32O7S33Q!t&9Q!s}$Q31g00iWS34g00fgS35!y1$~Q!t9%!{V$3O4Q!ss%6O7S37g00j>S38Q2xO1Q!uM9!tDA!u>&!$}$2!s%$M!#62&O1S39!s,%:O2Q30Q31!tX&!uJCQ34!t2@!s%=!#7Y+!s$;S3;O2!tV&O7S3<O8g00j`!t_,yO2S3=g00kBf0f2!|V$Gg009>S3>!#BW&g00l4f0f2O2Q3>O3dg00l!#4[$Pf1O3O4S3?i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!~'%<!sr$>Q2CQ2Df0Q2TO2S3@O2S3A!#49%3:f1!}T$f1Q!uL$2S3B!|S-<f0f8f4O2i2=7__arith!t8$=i2>6__sat7!s6$>i2?!s6%6!s6$?!s<'@3Ha0!s3$@i2A2B!s2%!tN-!}D$Df2!tN&eQ!#6+%hQ2fQ2iQ2lQ2oQ2pQ!}c$p-0!}f%Q!}a/Q2sQ!}P&Q2u!y/9!zc933g00m]S3C!sE7f3O6S3DO7Q!{R+!{;[!s%8DO1S3E!z$?F!{^2S3GO8Q3=Q3!w$%9!xu%!xl%!xd%i2B4__p!xr%B!vO'>Q2C!#qR$oQ3Ff1O2S3H!xX/!s+$Bf0Q2Df8!yB$!xh$3!x]%!x=%!xI/!xB%!x<'!s{$!x,H!s%+!x6Y3!wR+g00nAS3I!#669neS3J!xyO!xIVB!s+7!s/%!%0j,S3KO1S3L!xL5M!#5+2!z&%!u,}!%/u:B!u61`!ty3!u15NO2S3O!u42!|S94O6S3P!uO~!u=4!w27QO2S3R!u#H5O6S3SO7!#3;;!s]96O6S3T!#:8F!#<R%!yjJ!s/$!#3,@UO2!su-7O1S3VO2S3W!#=Q,XO7!s$&6!#3IB!#3A$i2C4__p!#G/$Ci2D4__p3!s4$Di2E4__p4!s4$E!~533Ag00oIS3Y!#86&Mf1O2!#;1$!s:+N!s:$3!s:0Q!s:$4O2Q1>f5!#:7$1JQ3UQ3V!#:=$Z!#W#&g00ocS3[!#4s'!#4y1!s+$C!s+$D!s+$E!#lH$3Uf8!#9j$8!t%$Q!t%$S3\!s;/!#Q<$6O1S3]O2S3^!sC-!#OR5!z:'3!%<A5S3_!sY,2R!s;'`O2S3a!#6d%6!#6dFg010@S3bg010YS3cf2O1O1!#6pG!#;zpDQ36!#;Z,!#7%8!~5k!#6\4!#6h1B!%C[%!s$?S3dO2S3e!~]2P!{sM!{k%!vl->f1Q3@O!#t7&3d!#<B$f!{7%!zTB!#<U&1JQ3dQ1AQ39O1S3gO2S3h!#=;$1Ef8!y4&4!y4GQ3b!tY,!#B3+h!|;$1eO5i2F1B!sR$F!#MW$i2G1!#Mb$GO6Q26Q29Q2Af=!s1$;Q2@Q!#[J/LQ2:f9!ur%!to$Lf0O2S3iQ!#[E'L!#Z$%!#^,-F!#^,-!wT$!}t$Q2Lf1!#Rr,L!v]%j!~Q+!ss%1hO1S3kO2S3lO2S3m!w7%!sN+O!~s%nQ2VQ3jQ3mQ!si1!#UB-NO1S3oO2S3p!#SH$3j!sT$Zp-0Q3j!#SH'!s=$!#SHB2gf1f1!#S$%1O2Q3lQ3pQ!#X^^2^!u$$L!#Ww&LO2Q3kQ3oQ2_Q!#WmKaQ1hQ1N!sk'N!#WU$!#W2'3qQ3nQ!~mo!~/GLO2S3r!#FH1s!#;qL3r!sp'N!#QE,!#42-<!}}C!sd$>Q!zm+!yP$Q!#L\33f1O2!|~-@Q3BeQ!vT$!#6FssQ3DO7S3t!u=,G!#4<I!#IL'3i!|G%uQ!#IE<3!ud$S3v!uT$3!uT1H!uT,!#Hlet!#8dB!#D2P3P!#B,R3_!#AA'3`!yB2!tIQS!z]NO!tA']!tA`!#DkM3RQ!#Cd,!#F&S7O6Q!#D@T!#;K%B012D!s+$Ei2H4__p!#an$H!yZ63u!#Cd$f3!#Vd%aO!#D4'f4!s:&^!s:-!#C{%3\!s:$1>f6Q!#Cz+Q!#CuN!s+$H!#C{'3!#R[%Q!s0+N!s0+M!#=L$!|/%7!|/1bQ3cf1O1O1!|80!|/{!{pf3e!zM'g!zM0!#@zZ3u!x//hO2S3w!#@sH!#?t$!vz-4!vz31>Q3fQ3w!#@3%!tI$8!s+$!#?{&<Q2?f5!s1$=Q2>f1f0O4!s$3i2I2F6!s^$Ii2J2F!sp%!#m\%n20!#ws&12!s/&i2K1H!sK$Ki2L2F!#L9$L!sW=!sR'M2F!#Ls$M!sR'11!sR;N2F!#MU$N!s~+!sR<O2F!#ZR$O!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2P2so!s2$Po").
Qed.
  End TransportsSerU.

  (** THE CLOSE: the relation at m (opened, as MemInvPc's conjuncts) and dsl_serialize's post at m' *)
  Lemma minvc_close_serU : forall F (d : DS) st m m' (c : vmc) LA LBL errv errv',
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    librep m d (pws c) LA LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
    pactx_ok F ->
    (* the serializer *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (serXU (ac_lo F) (ac_sp F)) m m' ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    PCONSTS_any F m ->   (* the constant band AT m, LAST; carried to m' below *)
    MemInvPc librep hp F d st m' c.
  Proof.
    intros F d st m m' c LA LBL errv errv' V REL WF CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AOK PR MI' ST' HP' ERR' AUX' BAND.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    (* DU: the three bands ride through (at / above sp, below S at sp + 264) *)
    assert (BAND' : PCONSTS_any F m').
    { destruct BAND as (af & rp & BC & BA & BB). exists af, rp. unfold PCONSTS.
      split; [| split].
      - eapply rw_cells_agree'; [exact BC|]. unfold const_cellsC. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_stk_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); unfold P_BANDC_OFF, P_S_OFF in *; Lia.lia.
      - eapply rw_cells_agree'; [exact BA|]. unfold const_cells. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_stk_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); unfold P_BAND_OFF, P_S_OFF in *; Lia.lia.
      - eapply rw_cells_agree'; [exact BB|]. rewrite const_cellsB_size. change (Z.of_nat 112) with 112. intros a Ha.
        apply (pr_stk_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); unfold P_BANDB_OFF, P_S_OFF in *; Lia.lia. }
    exists LA, LBL, errv'.
    split; [eapply (vat_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact V| unfold P_V_OFF; Lia.lia]|].
    split; [exact REL|]. split; [exact WF|]. split; [exact BAND'|].
    split; [eapply (arena_chain_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact CH| intros b Hb; exact Hb]|].
    split; [eapply (scratch_ok_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SCR|].
    split; [exact HP'|].
    split; [eapply (librep_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); [exact LR| eapply arena_chain_blocks_of; exact CH]|].
    split; [eapply (allocinj_cells_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact ALLOCINJ|].
    split; [eapply (stdout_file_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact SO|].
    split. { eapply (bytes_at_blk_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR (ac_buf F));
               [exact INBL| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { eapply (bytes_at_blk_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR (ac_buf F));
               [exact INBL| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_serU (ac_lo F) (ac_sp F) st (ac_lb F) LA LBL m m' HP CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVSP F)] from the serializer's client preservation (ser_win lies in plib_w's dsl.c statics) *)
  Lemma presP_ser_closeU : forall F st LA LBL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (serXU (ac_lo F) (ac_sp F)) m m' ->
    presP F (winVSP F) m m'.
  Proof.
    intros F st LA LBL m m' HP AOK PR a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    unfold pclient, winVSP, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; Lia.lia|]. intros [X|[X|X]]; [Lia.lia| apply H2; right; exact X| Lia.lia].
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|]. intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| Lia.lia].
    - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
      intros [X|[X|X]]; [Lia.lia| unfold P_S_OFF in X; Lia.lia| apply NU; left; Lia.lia].
  Qed.
End CloseSerU.
