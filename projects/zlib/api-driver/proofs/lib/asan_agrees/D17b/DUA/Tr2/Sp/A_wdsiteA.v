(*                      (api r2         , ASan pin         , lps         ; claim            ,                  ):
   the want_def site instance of the r2 ASan image, from         D17b/DUA/Sp (       /        ), relabelled by
             's               +              (my                    ). r2's want_def has the 11-15 layout (every call,
   return address and join at the same offset;           dis/asan_want_def.dis). Changes: imports re-pointed to their
   r2 homes; the relabel's misses named as every r2 ASan text names them. The         header follows. *)
(*        (                ),            (G2 ORIG_S, the want_def site's proof over the contract set, r5): EDITION s7-r2 over           the intros of want_def_siteA gain ONE name (OSL: the statement's out-slot premise sp + |flo| + 8 <= ac_sp F - 32, new in the set's A_wdsiteS), and the one call of HPUTL gains ONE bullet (the set's A_hputLS premise sp <= ac_sp F - 32, here from OSL), and the two footprint goals of the out slot (rng RNGH hn 8 and its shadow byte) read OSL too (the set's actx_siteA holds ac_sp F - 32 <= al_top since r4): nothing else. UNREAD. Nothing is called proved. *)
(* reloc14 678e8c1ab93f95caa65678b0aee20e94 *)
(*         (           the want_def site, WD_TAIL;           ): the proof of A_wdsiteS.want_def_siteA_stmt (r2) at
   the library representation LibRepA.librepA, the instance the arms run at. It replays pc-inflate's A_wisiteA
   (want_inf's, its twin) line for line where the two functions agree. want_def's walk is A_wdsegA, packaged at the
   stack level in A_wdwalkA. Its calls:
   - dsl_hget: A_hgetA.dsl_hget_specA (machine), against the model's hget by ArmKitM1A.hget_sim;
   - dsl_zalloc(V, 112): A_sitesA.zalloc_siteA;
   - deflateInit2_: A_d2wStmt.deflateInit2_stmtA r1 (Section hypothesis D2W, the form (i) whole call), the invariant
     re-closed at the call by        's A_pendGA.minvc_close_callA_fpk and after it by A_pendCloseA (plain_closeA on a
     failed create, pend_closeA on a good one);
   - dsl_note: A_nsiteS.note_siteA_stmt (NOTE_L,       's) at librepA on a failed create, and the OPENED
     A_nsiteSo.note_siteAo_stmt (NOTE_PO) at A_hputLS.librepPendA on a good one, so that dsl_hput runs at the arena list
     the callers' writability is stated over;
   - dsl_hput of the new stream: A_hputLS.hput_siteLA_stmt (HPUTL, pc-inflate's), the pending representation
     introduced by A_hputLS.PEND_INTRO_A; then the store of n to *hn (wd_put0A / wd_putNA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Strings.String.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_hsiteA A_hgetA A_ksiteA ArmKitM1A A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_wdsegA A_wdwalkA A_hputLS A_pendGA LibRepAP A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A ArmKitM2A ArmFrameA A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlinesD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require P_fr_note.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_wdsiteA () := KReplay.lz_vm "#%I3I;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5actxA00C9!swULibA5ExecF9footprintI!snU7DslSpec6DState6dstate!taYSpec8AsanCtrl4aptrI8!t_XZlib2zt00!sf^4zobj00!v1V3DUA6ModelA7P!v4$A00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option!ukX!xv'7VmCells3vmc00!t9<4list!sF?prod!sF/!v14Z!wbYLib5!to$4cell00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v|G1C!~;k:actx_siteA!}N_VmRepA5vm_wf00!tll;scratch_okAC<!s{a5AsanW=AMalloc_iface5AHEAP!t}l4ac_LC!~&`5psa_mC!zp;3appI!v#h5ABase6ablock00!t@,5Lists7ListDef3map!v>l9to_!t?%C!#:;m_lb!supfk!z%c2Sp7LibRepA7librepA!tpl3pws!ssc;StdioFilesA;stdout_file!zya6psa_soC56Stdlib6ZArith6BinInt1Z2le!u|l6ac_cfg!t:<3add!#>[Z6Prelim7zlengthC!#@=c5d!tz$!uropay!tfe6d_pro!tgm9vhull_ok!{TnV_A!yg>t!#@\=Z01C!#=QX4Step8rw_cellsC:!uB]5DAImg5psegsK!#@4@2K!#?Nd1!#@x15Logic2eq00!vc<6of_natC!tL_:!vG$_size!#70osp!xN@2!~]=sub!uh=modulo!vJ9or00C!#Gl?;bv_unsigned!vTZ2FP4frm0!#9^fA_minvA8MemInvAo!taZ8RunConst4ATOP!#=5po!supa!xH=3pow!#>IprC!#BKol_top!z783and!#G_m8A_V_SIZE!#HYlatraces_okA!#U``3rn!#9jc7ShadowA9s!s-$_of!sxk4nshz!#Ox=N00I!#8`T6Common3Dsl8Dsl!#<m$handle0!~eg9ArmKitM1A6hgetDAC!#W:\5K_DEFK!#S;@1K!#U6B1C!#P^c6vm_relC!#V#d6set_pc!y;[2DU2Sp4U_u85u8_pc!wyf8A_hsiteA6dkeepAC!yldBytes4nthN!#DJd3d_hC!{Ni7h_empty!#7]+N!#7]'Nat1N2lt!t9j6h_kind!#A=9x!#6_\!xo%6H_hget8hget_res!#K$Z5Stdio8to_bytes!usj3h_n!sqmp!#4Do5pword!~#f4mv_h!snf;mv_prog_len!suf5VSIZE!#ZU;6!#PYc!t7+mv_pc!sof<mv_frame_en!w_g7!vo&!#@Qlab3_addr!#S?obuf!tpqsize!#Kl?3!#H`Y3Mem7mem_inv!wff3VAT!#OKZFrame3stk!#6=g6hget_n!#M|@7Z_to_bv!#S<A1!#dX<snd!#=<mS4u8DA!#<Fd4d!}ua!sm,fe!#kw]!{&$pecA4dinv00I!vHhk!vH$3mf!#x|X!z&,5munch!siawmon!#Q0c6StackA8stk_shz!#o@mARM_STACK_AC4!#AO%!#kA$4List2In!uu`=disjoint_from!#=bg_wdwalkA9wd!#90$W!#A6V!#On+4evtFI!#up9?!s<2>Riscv!sE+=machine_!#~G&!uWb3D6A5ImplA7implMDA!#OKU8Zlib!}[$zmodel6ZIface5zstrm!#PEW!sx3<Deflate!~b$=d!s3%_!$%C\!~m+DslMonad2MD!smbPrimD3ret!#P/C2!t8_ZArmsGen4defh!#ZCh7AFpZone3fpk!|?ksiteS9wdA_postA!~1Z6M!x_$2MS!#=X`mkR!#;YhwdsegA=A_WD_RET_HGET!#__og!#ykc5RTlsA6RATP_A!#@Fmp!#\Wj3SHB!x~a6r!#W{$!skY8PropExec7seg_ro!$#[2!#S<$6eq_ind!sB88!sB%_r!#@^^!#[0$8vw_h_len!$0z;3nat!$4+-!sE72!sEA1!$$s;nth!#WD;6to_nat!#=;66nth_!#=?W!#S{%7RunDraw:atop_range!t6+9micromega;ZifyClasses;rew_iff_rev!w[3Peano2lt!#j>;4of_N!t/B5mkrel!si34Znat5Nat2Z6inj_lt!smEapp!sK+!sm/7N_nat_ZK!#ZD8q01!t&B7!uz&!zS87iff_sym!u8>7inj!sf$!sI73N!uY,!si=9is_nonneg!sk<!sI=!wV+>pow_po!sN'!#]M74True!#wf=:pow!t6'!vU59SatDivModCZ_mod!sP&!tgC7div_mo!~U93no!yy=3mul!sC=div!sC<=mod!v'$bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=!$#0Z9LiaTuning9zify_doneI!wl5:ZM!{N,!ue$!t1$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!u>N!sR76VarMap1t03!sD@2!sD@1I!sD?!w275Tauto8GFormula08I!v0C7!sQ'0C!su;5eK!#hq4!#W~,uni!t\?4kind!vD8!t|37!sJF4K!uHL1!xT>5PExpr!sI8!st13Op2!#sB=!us%!t8F2!sIE3!sIE5!t~I3!sMI5!w6F!sJG!u/F4!yt<8B!sm&!sH6!}%-CZ!sT$Checker_sou!zQ?bool!#BZ=!sF%1!t@A=!t@0!sR6!}A&4f!#qw:5Fals!#RFaKitFacts8nthN_nth!$C1m9ll_kindsA!#;}8iffK!$U@b3!#}n`INF!#W+fIn!#W+,in!#W+/!uYd4!uYaRAW!tQd1!tQ^6K_ZBUF!tRd2!y[85proj!$==,!#L606Fora!$V-$!|m&!#Ks,=!sC%_f!s,$!#Nqd4vw_!|Mshp_nzA!#c4o8wd_hit0AK!#4M?!#?j/!#8?D!#A0%5!sOK7!#7zD7!$,&n=!#cL%_retD'!#e~`9evtF_done!#GH73and01!#_ip8fpk_refl!#^-_B!$HQ&_transport!#<mE6!tB`;stk_release!$B}m>warmA_cons_stkK!~_B2!tIn:warm_bodyA!#>@A2!#U$8or!#4{3!#Z7,fst!s]<1!u=n9!v`%nil!s{n5!s{$!ttoscr_tail!s{o8scr_ivs!#z]e3d_t!sle7d_arena!spe8d_blocks!sqe9d_sched32!srh!$gL$n!sre;d_out!$88%!std=!st%written!wGhdiges!y+iterse!spe6d_liv!$VJl!$R{&c!$3QlpresF!$]~l5winV!sum8in_ablk3C!#}5X5wview!#<7Y3Mem2waK!$M<p1!#bt<eqb!#hZ9x!#9yo@minvc_close_!#9/j!#Gd,frame!s{o6ll_v!tuh!#Eo'B!$mE,_munch!$y-V!%&c06a!$+4i!tw1!$y1+!tw&!#4G]!$<4&8mv!#;A%!#C#mpresF!yg%=!s|d!$$E'A7W!s-%;wd_mfA_mono!#Pg67map!#YAi!#Nu+7wd_ret!#YA23Nat3ad!#z-9!#un$fl!#sFA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#ms+Arith8PeanoNa!ty,!#t7A!$spX!$j[+>!$j[+_app!$5gJ<MemImageType7Segment!|Qe!#O-$6ABytes<!#N?'app!zZx9wd_shz0_!#7Nf:!$&x$KitA8!s{$sub!#:bZArr4u8r!$zl<6shift!$%qV!#TI,7rng_!$nj>?!t4%_div_pow2!}Zp!#YQ%NA!#S8`munch!#TQ$!so`<!so%weaken!#U?E1!t<`7outside!sk`6sub_fp!v^awmono!v^&<!|rnCwd_u8ro_!$jB%keep!$/h:6repeat!tNp=wd_nshz_small!#cY7!tD%_!$Xl%!sH69in_or_app!#>Zhk!th$:blk_belowK!#>Re6v!$~f$!spe;v!$|7,!#;h66eq!$/B6!$'~+eqb_neq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*           speed (    ): lia without the context's top-level disjunctions (the separations and the block / window
   alternatives the theorem keeps), so it does not split cases it does not need; the goal is unchanged *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
(* the trimmed attempt alone (for dispatch lists, where a failure must be cheap) *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
(* the same, keeping the one disjunction [K] the goal needs *)
Local Ltac lia_nd10 K := repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H K then fail else clear H end; lia.
Local Ltac lia_nd1 K := first [ lia_nd10 K | lia ].
(* keeping the two disjunctions [K1] [K2] (a block's two separations), plain lia second *)
Local Ltac lia_nd20 K1 K2 := repeat match goal with H : _ \/ _ |- _ =>
  tryif first [ constr_eq H K1 | constr_eq H K2 ] then fail else clear H end; lia.
Local Ltac lia_nd2 K1 K2 := first [ lia_nd20 K1 K2 | lia ].
(* a cell list's size by vm_compute before cbn (cbn counts it in unary); the old route second *)
Local Ltac szlia :=
  first [ (lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
             let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end;
           cbn; lia)
        | (cbn; lia) ].

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** an order fact between literals, without lia's scan of a large context *)
Ltac zcst := first [ apply Z.leb_le; reflexivity | apply Z.ltb_lt; reflexivity | split; zcst ].

(** a shadow fact of application memory rides through a write to the stack (above the shadow band) *)
Lemma wd_u8ro_shadow_keep : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P < 2 ^ 47 -> Z.of_nat (length bs) <= 2 ^ 45 ->
  140735332483072 <= lo -> u8ro psegs m' (shadow_of P) bs.   (*           (audit): ATOP's floor (ATOP_lo's bound), in decimal *)
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  left. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** one dsl_u8 read moves only the program counter: mfA 1 *)
Lemma wd_mfA_u8 : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a range ending on a granule boundary that the runtime accepts has a zero shadow *)
Lemma wd_shz_al_shz0 : forall m P len, 0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz psegs m P len -> shz0 psegs m P len.
Proof.
  intros m P len H0 H1 H8 (r & LAST & U). unfold shz0.
  destruct LAST as [-> | (R1 & R2)]; [| exfalso; Z.div_mod_to_equations; lia].
  unfold shz_bytes in U. pose proof (nshz_pos P len H0 H1) as NP.
  replace (nshz P len) with (Nat.pred (nshz P len) + 1)%nat by lia.
  rewrite repeat_app. exact U.
Qed.

(** the number of shadow bytes of a range in application memory is small *)
Lemma wd_nshz_small : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> Z.of_nat (nshz P len) <= 2 ^ 45.
Proof.
  intros P len H0 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** a shadow fact rides through a write outside the shadow band (below it, or above its end) *)
Lemma wd_u8ro_shadow_keep2 : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P ->
  shadow_of P + Z.of_nat (length bs) <= SHB + 2 ^ 44 ->
  hi <= SHB \/ SHB + 2 ^ 44 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  assert (SL : SHB <= shadow_of P)
    by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  lia.
Qed.

(** the shadow of an application range ends inside the shadow band *)
Lemma wd_shadow_end_band : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  shadow_of P + Z.of_nat (nshz P len) <= SHB + 2 ^ 44.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the create path's D-state bookkeeping after the call (pc-inflate's A_wisiteA helpers, renamed): the grant, the
    call's ticks, a tick and a print joined, dsl_hput's step *)
Lemma wd_mfA_zgrant : forall (d : DS) p t, d_pc d <= d_fe d ->
  mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma wd_mfA_alloc : forall j (d : DS) bl k, 0 <= j -> d_pc d <= d_fe d -> d_alloc_n d <= k <= d_alloc_n d + j ->
  mfA j d (sd_alloc_n (sd_blocks d bl) k).
Proof. intros j d bl k J H Hk. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma wd_mfA_transW : forall k1 k2 (d d' d'' : DS), mfA k1 d d' -> mfA k2 d' d'' -> 0 <= k1 -> 0 <= k2 ->
  mfA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' MA MB H1 H2.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma wd_mfA_join : forall k (d d' d'' : DS), mfA k d d' -> mfA k d' d'' -> d_alloc_n d'' = d_alloc_n d' ->
  d_out_bytes d' = d_out_bytes d -> mfA k d d''.
Proof.
  intros k d d' d'' MA MB EA EO.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma wd_mfA_of_mf : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf k d d' -> mfA k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.

Lemma wd_vm_wf_alloc : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

Lemma wd_dinv_alloc : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
Proof.
  intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply wd_vm_wf_alloc; assumption.
Qed.

Lemma wd_NoDup_app_disj : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
  inversion N1 as [|? ? NI N1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** the grants' ids join the table's: fresh, distinct, below the new tick count *)
Lemma wd_ids_ok_grow : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
  (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
Proof.
  intros nb bl n k [FB DB] NBI NBD Hk. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
  - rewrite map_app. apply wd_NoDup_app_disj; [exact NBD| exact DB|].
    intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
    rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
Qed.

Lemma wd_mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl_hput's D-state step: its slot read, the victim's destructor (blocks only) and the new table *)
Lemma wd_mfA_hput : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mfA 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  assert (M : mfA 0 dA (snd (u8DA dA))).
  { unfold u8DA. destruct (Z.leb_spec (d_fe dA) (d_pc dA)); cbn; constructor; cbn; try reflexivity; try lia;
      exists []; reflexivity. }
  replace 0 with (0 + 0) by reflexivity. eapply wd_mfA_transW; [exact M| | lia| lia].
  destruct M. rewrite E. unfold hclr. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a store window above [B] misses every range below it *)
Lemma wd_disjoint_from_above : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B ->
  disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

(**          's cells ride through stores above the image *)
Lemma wd_aef_cells_munch : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrA.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)].
  (*           speed: the long cell list's size by vm_compute, not by cbn's unary nat (the old route kept second) *)
  first [ (lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
             let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n end;
           lia)
        | (cbn [cells_size csize Nat.add]; lia) ].
Qed.

(** want_def's note line (DU/Sp/A_wdtail.wd_line), its length and its bytes *)
Definition wd_lineW (lv wb ml st rc : Z) : list Z :=
  DslBytes.s "want_def lvl=" ++ DslBytes.sdecZ lv ++ DslBytes.s " wb=" ++ DslBytes.sdecZ wb
  ++ DslBytes.s " ml=" ++ DslBytes.sdecZ ml ++ DslBytes.s " st=" ++ DslBytes.sdecZ st
  ++ DslBytes.s " rc=" ++ DslBytes.sdecZ rc ++ nl.
Lemma wd_line_lenW : forall lv wb ml st rc, 1 <= zlength (wd_lineW lv wb ml st rc) <= 239.
Proof.
  intros a b c e f. unfold wd_lineW, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length a) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length b) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length c) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length e) as L4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.P_fr_note.sdecZ_length f) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (DslBytes.sdecZ a). generalize dependent (DslBytes.sdecZ b).
  generalize dependent (DslBytes.sdecZ c). generalize dependent (DslBytes.sdecZ e).
  generalize dependent (DslBytes.sdecZ f). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wd_line_bytesW : forall lv wb ml st rc, Forall (fun ch => 0 <= ch < 256) (wd_lineW lv wb ml st rc).
Proof.
  intros a b c e f. unfold wd_lineW, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section WdsiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the runtime contract dsl_zalloc's zeroing runs *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the library's laws at librepA (LibRepInstA proves them for the concrete representations) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst): the library before the new stream's grant is kept
      at one header map (LibRepAP's lrx_* laws), which PEND_INTRO_A needs (pc-inflate's A_wisiteA REPL) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** the image ranges and globals' shadow (A_ksiteA's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the calls' contracts *)
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  (** the library's deflate streams are ZdRepA's (A_d2wStmt's post names it; the arms' instance sets srep_defA to it,
      so an arm discharges this by the identity) *)
  Hypothesis SREP_D : forall m L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds -> srep_defA m L HA pv z ds.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** the note before dsl_hput: OPENED (      's A_nsiteSo, FIT       ), so dsl_hput runs at the arena list the
      callers' writability is stated over *)
  Hypothesis NOTE_PO : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis PFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Hypothesis PVM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  (** the zalloc hook's image cells are client ranges (A_hookStmt's premise; pc-inflate's A_wisiteA HOOK_CI) *)
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the version string "1.3.1" deflateInit2_ checks: its first byte and its shadow byte (                  from the
      asan_globals rows through GlobShzA.glob_okA; pc-inflate's A_wisiteA VERS) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** A_minvA.minvc_close_armA with the opened invariant's witnesses kept (as A_ksiteA.minvo_frameK), for a step that
      also moved V's cells and the D-state's read fields *)
  Lemma minvo_closeWD : forall F RNG (d d' : DS) s m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo LIB hp AI glob_shzA F RNG d' s m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof (ll_frameA _ _ LAWS) as LR_FRAME. pose proof (ll_vmA _ _ LAWS) as LR_VM.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_frame_armA; try eassumption.
             intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.librep_frame_armA; try eassumption.
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d)
               by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.errno_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.rauxv_ok_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.shz0_V_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.glob_shz_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.vhull_okA_mono;
            [exact VH| exact WM| fprf]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** the opened invariant at another representation of the library, the rest kept *)
  Lemma wd_minvo_swap : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> L2 m d (pws c) LA LBL ->
    MemInvAo L2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros L1 L2 F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & REST) L2'.
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj L2' REST))))))).
  Qed.

  (** a block of the list around a new block is apart from it *)
  Lemma wd_blk_apart_in2 : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b (lb ++ rest) ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app. left. rewrite <- E. apply in_map. exact Hb.
      - apply in_or_app. right. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk)).
    { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
        [left; exact Hb| right; right; exact Hb]. }
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** the library at one header map through a store that misses its blocks, dsl.c's statics and their shadow *)
  Lemma wd_libx_munch : forall W m m' (d : DS) ps LA LBL HA,
    librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA -> munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) -> outside W a) ->
    librepAx srep_defA srep_infA trepA tfpA m' d ps LA LBL HA.
  Proof.
    intros W m m' d ps LA LBL HA LX MU WM OUT.
    destruct REPL as (SDF & SIF & _ & _ & TRF & TFP & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_frame_genA
      with (Sx := fun a => A_DSLC_LO <= a < A_DSLC_HI) (m := m).
    all: first [ exact SDF | exact SIF | exact TRF | exact TFP | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.statics_rngA_dslc
               | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.ihdr_rangeA_dslc | exact LX | idtac ].
    intros a Ha HP. split; [apply MU; rewrite wa_unsigned by lia; exact (OUT a Ha HP)| apply WM].
  Qed.

  (** a block of the callers' list is apart from a block placed after it in the heap's list (NoDup) *)
  Lemma wd_blk_apart_new : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b lb ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** a munch above the image is apart from every range inside it *)
  Lemma wd_dj_img : forall (W : list (Z * Z)) A n, Forall (fun iv => AddrA.img_hi <= fst iv) W -> A + n <= AddrA.img_hi ->
    disjoint_from W A n.
  Proof.
    induction W as [|[l h] W IH]; intros A n FW H; cbn [disjoint_from]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [left; lia| apply IH; assumption].
  Qed.

  (** the runtime's image cells ride through writes above the image *)
  Lemma wd_rt_cells_keep : forall m m' W, munch W m m' -> wmono psegs m m' -> Forall (fun iv => AddrA.img_hi <= fst iv) W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
  Proof.
    intros m m' W MU WM FW.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
      shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
    intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
    refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
    all: first [ eapply rw_cells_transport; [eassumption| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]]
               | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.cell_munchA;
                   [exact MU| apply wd_dj_img; [exact FW| cbn; lia]| lia| cbn; lia| eassumption] ].
  Qed.

  (**          's statics ride through writes above the image *)
  Lemma wd_aef_keep : forall m m' W (dd : DS), munch W m m' -> wmono psegs m m' -> Forall (fun iv => AddrA.img_hi <= fst iv) W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m dd -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' dd.
  Proof.
    intros m m' W dd MU WM FW (A1 & A2 & A3 & (rest & LR0 & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
    - exists rest. split; [exact LR0|].
      eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply wd_dj_img; [exact FW| szlia]].
  Qed.

  (** the globals' shadow rides through writes outside the shadow of the image *)
  Lemma wd_glob_keep : forall m m' W, munch W m m' -> wmono psegs m m' ->
    Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv) W -> glob_shzA m -> glob_shzA m'.
  Proof.
    intros m m' W MU WM FW G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
    assert (Ha : 0 <= a < AddrA.img_hi) by lia.
    assert (SB : SHB <= shadow_of a < SHB + 2 ^ 44).
    { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split; [| intros X; apply WM; exact X]. apply MU.
    rewrite Mem.wa_unsigned by (unfold SHB in SB; lia).
    clear - FW SB. induction W as [|[l h] W IH]; cbn [outside]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| apply IH; exact H2].
  Qed.

  (** an application range's zero shadow rides through writes outside the shadow band *)
  Lemma wd_shz0_keep : forall m m' W P n, munch W m m' ->
    Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv) W -> 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
    shz0 psegs m P n -> shz0 psegs m' P n.
  Proof.
    intros m m' W P n MU FW H0 H1 H2 S. unfold shz0 in *. eapply u8ro_transport; [exact S| exact MU|].
    rewrite repeat_length.
    assert (SL : SHB <= shadow_of P)
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (wd_shadow_end_band P n H0 H1 H2) as SE.
    clear - FW SL SE. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
    inversion FW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| apply IH; exact H2].
  Qed.

  (** mfA is monotone in its bound *)
  Lemma wd_mfA_mono : forall k k' (d d' : DS), mfA k d d' -> 0 <= k <= k' -> mfA k' d d'.
  Proof. intros k k' d d' [] K. constructor; first [assumption | lia]. Qed.

  (** mfA composes, the bounds adding *)
  Lemma wd_mfA_trans : forall k1 k2 (d1 d2 d3 : DS), mfA k1 d1 d2 -> mfA k2 d2 d3 -> mfA (k1 + k2) d1 d3.
  Proof.
    intros k1 k2 d1 d2 d3
      [p1 c1 o1 f1 r1 t1 sm1 bu1 st1 ok1 le1 sk1 sw1 lr1 ch1 nf1 fl1 ab1 sc1 an1 pc1 ob1 ow1 (n1 & E1) (a1 & G1) ac1]
      [p2 c2 o2 f2 r2 t2 sm2 bu2 st2 ok2 le2 sk2 sw2 lr2 ch2 nf2 fl2 ab2 sc2 an2 pc2 ob2 ow2 (n2 & E2) (a2 & G2) ac2].
    constructor; try congruence; try lia.
    - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
    - exists (a2 ++ a1). rewrite G2, G1, app_assoc. reflexivity.
  Qed.

  (** one dsl_u8 read moves only the program counter: mfA 0 *)
  Lemma wd_mfA_u8_0 : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d (snd (u8DA d)).
  Proof.
    intros d H. unfold u8DA.
    destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  Qed.

  (** the five choices of the create path against the walk's values (U's A_wantdef.choices5_sim) *)
  Lemma wd_choices5A : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d -> dinv d ->
    vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))))) (A_wdwalkA.wdA_v5 c)
    /\ vm_wf (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ dinv (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ mfA 0 d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA d (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))))))))
    /\ -1 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)) = A_wdwalkA.wdA_lv c (to_bytes (d_prog d))
    /\ ZArmsGen.wb_of (if ((8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))) =? 8)
                            && negb (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d))))) =? 0)%N)%bool
                       then 9 else 8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))
                      (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))) = A_wdwalkA.wdA_wb c (to_bytes (d_prog d))
    /\ 1 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))) = A_wdwalkA.wdA_ml c (to_bytes (d_prog d))
    /\ Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d)))))))))) = A_wdwalkA.wdA_st c (to_bytes (d_prog d)).
  Proof.
    intros PAY CFG d c REL WF DI.
    set (P := to_bytes (d_prog d)).
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> dinv dd -> d_prog dd = d_prog d ->
              (n =? 0)%N = false ->
              fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd) = (Z.to_N (u8_val cc P) mod n)%N
              /\ vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) (A_wdwalkA.vnx cc) /\ vm_wf (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd))
              /\ dinv (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) /\ mfA 0 dd (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dkeepA dd (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd))
              /\ d_prog (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n dd)) = d_prog d).
    { intros n dd cc R W D EP Hn. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.u8_simA hp PAY CFG dd cc R W) as (A & R1 & W1 & K1).
      pose proof (vw_cur _ W) as (_ & PCFE & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA dd D) as D1. pose proof (wd_mfA_u8_0 dd PCFE) as M1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact D1|]. split; [exact M1|].
      split; [exact K1|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 11%N d c REL WF DI eq_refl eq_refl) as (F1 & R1 & W1 & D1 & M1 & K1 & E1).
    destruct (STEP 8%N _ _ R1 W1 D1 E1 eq_refl) as (F2 & R2 & W2 & D2 & M2 & K2 & E2).
    destruct (STEP 3%N _ _ R2 W2 D2 E2 eq_refl) as (F3 & R3 & W3 & D3 & M3 & K3 & E3).
    destruct (STEP 9%N _ _ R3 W3 D3 E3 eq_refl) as (F4 & R4 & W4 & D4 & M4 & K4 & E4).
    destruct (STEP 5%N _ _ R4 W4 D4 E4 eq_refl) as (F5 & R5 & W5 & D5 & M5 & K5 & E5).
    rewrite F1, F2, F3, F4, F5.
    pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (A_wdwalkA.vnx c) P) as B2.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx c)) P) as B3.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c))) P) as B4.
    pose proof (u8_val_range (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c)))) P) as B5.
    split; [exact R5|]. split; [exact W5|]. split; [exact D5|].
    split. { replace 0 with (0 + 0 + 0 + 0 + 0) by reflexivity.
             eapply wd_mfA_trans; [| exact M5]. eapply wd_mfA_trans; [| exact M4].
             eapply wd_mfA_trans; [| exact M3]. eapply wd_mfA_trans; [exact M1| exact M2]. }
    split. { destruct K1 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15).
             destruct K2 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
             destruct K3 as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15).
             destruct K4 as (J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8 & J9 & J10 & J11 & J12 & J13 & J14 & J15).
             destruct K5 as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15).
             repeat split; congruence. }
    unfold A_wdwalkA.wdA_lv, A_wdwalkA.wdA_wb, A_wdwalkA.wdA_ml, A_wdwalkA.wdA_st, A_wdsegA.wbA.
    fold P.
    set (b1 := u8_val c P) in *. set (b2 := u8_val (A_wdwalkA.vnx c) P) in *.
    set (b3 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx c)) P) in *.
    set (b4 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c))) P) in *.
    set (b5 := u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c)))) P) in *.
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N Pos.of_succ_nat].
    pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3'.
    split; [lia|].
    split.
    { unfold ZArmsGen.wb_of.
      replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by lia; reflexivity).
      assert (WR3 : b3 mod 3 = 0 \/ b3 mod 3 = 1 \/ b3 mod 3 = 2) by lia.
      destruct WR3 as [W|[W|W]]; rewrite W; reflexivity. }
    split; lia.
  Qed.

  (** a zero shadow over one byte is its shadow byte *)
  Lemma wd_shz0_1 : forall m x, shz0 psegs m x 1 -> u8ro psegs m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
  Proof.
    intros m x S. unfold shz0, nshz in S. replace (x + 1 - 1) with x in S by lia.
    rewrite Z.sub_diag in S. exact S.
  Qed.

  Lemma wd_okA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (j2 : list byte),
    forall (s2 : PStateA),
    forall (RNG2 : footprint),
    forall (m3 : mem),
    forall (p : aptrA),
    forall (A : Z),
    forall (LIVE : d_live d1 + (16 + 112) <= 4194304),
    let c2 := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) : vmc in
    let d2 := A_zallocA.zgrantA d1 p (16 + 112) : DS in
    let q := A + 16 : Z in
    forall (SOE3 : psa_so s2 = psa_so s),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (d5 : DS),
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2)),
    forall (W5 : vm_wf d5),
    forall (D5 : dinv d5),
    forall (K5p : d_prog d5 = d_prog d2),
    forall (K5c : d_cfg d5 = d_cfg d2),
    forall (K5f : d_fe d5 = d_fe d2),
    forall (K5h : d_h d5 = d_h d2),
    forall (K5t : d_t d5 = d_t d2),
    forall (K5a : d_arena d5 = d_arena d2),
    forall (K5b : d_blocks d5 = d_blocks d2),
    forall (K5s : d_sched32 d5 = d_sched32 d2),
    forall (K5n : d_alloc_n d5 = d_alloc_n d2),
    forall (K5o : d_out_bytes d5 = d_out_bytes d2),
    forall (K5w : d_out_written d5 = d_out_written d2),
    forall (K5g : d_digest d5 = d_digest d2),
    forall (K5r : d_terse d5 = d_terse d2),
    forall (K5l : d_live d5 = d_live d2),
    forall (LV : Z),
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV),
    forall (WB : Z),
    forall (ML : Z),
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML),
    forall (ST : Z),
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST),
    forall (BK : AddrA.img_hi <= A ∧ A + (16 + 112) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (VIMA3 : AddrA.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (m5 : mem),
    forall (RLV : -1 <= LV <= 9),
    forall (RWB : -16 <= WB <= 32),
    forall (RML : 1 <= ML <= 9),
    forall (RST : 0 <= ST <= 4),
    forall (AN5 : d_alloc_n d5 = d_alloc_n d),
    forall (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5)),
    forall (HAo : Z → option Z),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo),
    forall (TFP : TREP_FP_A trepA tfpA),
    forall (TRA : TREP_ARENA_A trepA tfpA),
    forall (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESP : bv_unsigned (wz (sp + -96)) = sp + -96),
    forall (ds : deflate_state),
    forall (zr : ZRet),
    forall (d6 : DS),
    forall (s3 : PStateA),
    forall (RNG3 : footprint),
    forall (FPLEI : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (u0 u1 u2 b7 u3 u4 u5 u6 : word),
    forall (FRI : bvmap 5 word),
    forall (fcI : bv 32),
    forall (mI : mem),
    forall (nb : list (N * (aptrA * Z))),
    forall (NL : list ablk3),
    forall (FRM0I : frm0 fcI),
    forall (EDI : d6 = sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) (d_alloc_n d6)),
    forall (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5),
    forall (NBI : ∀ b : N, In b (map fst nb) → d_alloc_n d5 <= Z.of_N b < d_alloc_n d6),
    forall (NBD : List.NoDup (map fst nb)),
    forall (LBRI : lbl_relA nb NL),
    forall (HPI : AHEAPa (ac_L F) RNG3 (psa_m s3) (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ NL ++ LBL) ++ ac_fk F) mI),
    forall (SOI : psa_so s3 = psa_so s2),
    forall (AEFI : aef_cells psegs PAEF_BLOCK PAEF_EXT mI d6),
    forall (MII : mem_inv psegs mI),
    forall (RTI : RtCellsA.rt_cellsA mI),
    forall (STI : stk psegs mI (ac_lo F) (sp + -96)),
    forall (KEEPI :  ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) (bv_unsigned (wz (sp + -96))) a → ¬ A_d2wStmt.d2wX q a → mI (wa a) = m5 (wa a) ∧ (wview psegs m5 (wa a) ≠ None → wview psegs mI (wa a) ≠ None)),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (RES :  zr_rc zr = Z_OK ∧ Permutation (map fst nb) (def_blksA ds) ∧ (∀ HA : Z → option Z, ZdRepA.srep_defA mI (bmapA (nb ++ d_blocks d5) (NL ++ LBL)) HA q (zr_strm zr) ds) ∧ ds_gzhead ds = 0 ∧ ∀ t : zt, ZtInvU.def_hdr_ok t (WB + WB_BIAS) ds),
    forall (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)),
    forall (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)),
    forall (PR35 : presFA AI F (winVA F) m3 m5),
    forall (PRI5 : presFA AI F (winVA F) m5 mI),
    forall (WR0I : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs mI (wa a) ≠ None),
    forall (MF05 : mfA 0 d d5),
    forall (OB5 : d_out_bytes d5 = d_out_bytes d),
    forall (AN5x : 0 <= d_alloc_n d5 ∧ d_alloc_n d5 + 5 < 2 ^ 31),
    forall (PC5 : d_pc d5 <= d_fe d5),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (λ (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), implMDA RNG' ((if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (WB + WB_BIAS);; ret (Some (slot, WB + WB_BIAS, zr_strm zr, ds)) else ret None) r.2) s' (λ (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrA.d___str__82) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrA.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE c2 d2 q SOE3 PR03 d5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HAo HL4 LXo5 TFP TRA MO5h RM1 RM2 RM3 ESP ds zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5.
    (* ======== deflateInit2_ gave a stream: the pending representation, the note, dsl_hput ======== *)
    destruct RES as (RCOK & PMB & SRD & GZ & HDR).
    assert (FI : d_arena d6 = d_arena d5 /\ d_t d6 = d_t d5 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5
                 /\ d_h d6 = d_h d5 /\ d_blocks d6 = nb ++ d_blocks d5) by (rewrite EDI; repeat split; reflexivity).
    destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
    assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
      by (rewrite EDI; generalize (nb ++ d_blocks d5) (d_alloc_n d6); revert R5;
          generalize d5 (A_wdwalkA.wdA_v5 c2); intros dd cc H bl k; exact H).
    assert (WFI : vm_wf d6) by (rewrite EDI; apply wd_vm_wf_alloc; [exact W5| clear - DAN AN5x; lia]).
    assert (IDS6 : ids_ok (nb ++ d_blocks d5) (d_alloc_n d6))
      by (apply (wd_ids_ok_grow nb _ (d_alloc_n d5)); [exact IDS5| exact NBI| exact NBD| clear - DAN; lia]).
    assert (DI6 : dinv d6) by (rewrite EDI; apply wd_dinv_alloc; [exact D5| clear - DAN AN5x; lia| exact IDS6]).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d5) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (NBI b Hb) as Hb'. destruct IDS5 as [FB _].
      rewrite Forall_forall in FB. pose proof (FB x Hx) as Hx'. cbv beta in Hx'. rewrite E in Hx'. clear - Hb' Hx'. lia. }
    set (o := ZO_def (zr_strm zr) ds) in *.
    (* the opened invariant after the call over the pending representation (A_pendCloseA.pend_closeA_fpk) *)
    assert (MOP : MemInvAo (LIBP o q (WB + WB_BIAS) nb) hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)
                    ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendCloseA.pend_closeA_fpk
        with (d0 := d1) (d := d5) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -96) (HA := HAo).
      all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                 | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                 | exact ACI_BUFH | exact ACI_RSEG | exact AOK | exact MO5h | exact LXo5 | idtac ].
      all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                 | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb | exact LBRI | exact FRS
                 | exact PMB
                 | (rewrite K5t; reflexivity) | (rewrite K5h; reflexivity) | (rewrite K5b; reflexivity)
                 | (rewrite <- app_assoc in HPI; exact HPI)
                 | lazymatch goal with
                   | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                   | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                   | |- _ <= ac_sp _ => clear - FSZ; lia
                   end
                 | idtac ].
      all: lazymatch goal with
           | |- forall a, _ -> _ -> ~ _ -> _ =>
               intros a Ha HC NX; apply KEEPI; [exact Ha| rewrite ESP, <- app_assoc; exact HC| exact NX]
           | |- lib_payload _ = true => reflexivity
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.srep_ofA _ _ _ _ _ _ _ =>
               exact (SREP_D _ _ _ _ _ _ (SRD HAo))
           | |- zt_slot_okA _ _ =>
               unfold zt_slot_okA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.hput_eA, o; cbn [h_p h_n];
               split; [left; exact GZ| apply HDR]
           end. }
    assert (OBI : d_out_bytes d6 = d_out_bytes d) by (rewrite EDI; exact OB5).
    (* ==== dsl_note at the pending representation (opened, A_nsiteOS) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE_PO o q (WB + WB_BIAS) nb F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) (NL ++ LBL)
                errv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl
                (wd_lineW LV WB ML ST (zr_rc zr))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i LV;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i WB;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ML;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ST;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                AddrA.d___str__82 (sp + -96) []);
        [ exact AOK
        | fpAk FPLEt; [ exact FP]
        | exact MOP | exact SF0 | exact SF3
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; clear - SPLO; lia
        | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
        | clear - SP16; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil;
          clear - SPLO ALS ALO AL FSZ AAB AB47; lia
        | vm_compute; reflexivity
        | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.args_staticA app];
          refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.arg_staticA];
          (split; [clear - RLV RWB RML RST RCR; lia
                  | rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply wd_mod64_mod32])
        | unfold wd_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_want_def;
          clear - RLV RWB RML RST RCR; lia
        | vm_compute; reflexivity
        | apply wd_line_lenW
        | apply wd_line_bytesW
        | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
        | exact FRM0I ]. }
    cbv beta. intros [u dN] sN RNGN msN [FPLEN NP].
    destruct NP as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                    & -> & FRM0N & EDN & MON & PRN & MUN & WMN & KPN).
    cbn [snd] in EDN, MON |- *. subst dN.
    set (lnW := wd_lineW LV WB ML ST (zr_rc zr)) in *.
    set (dN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true lnW d6) in *.
    set (cN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 (A_wdwalkA.wdA_v5 c2) lnW
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted (A_wdwalkA.wdA_v5 c2) (zlength lnW))) in *.
    fptr_as FPLEt FPLEN FPLEtN.
    assert (HLN : zlength lnW <= 239) by (unfold lnW; pose proof (wd_line_lenW LV WB ML ST (zr_rc zr)); lia).
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
    assert (DIN : dinv dN) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv true lnW d6 HLN OB6 DI6).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.vnote_d_same true lnW d6)
      as (VSa & VSh & VSt & VSb & VSp & VSc & VSs & VSn & VSpc & VSfe & VSl).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true lnW d6) with dN
      in VSa, VSh, VSt, VSb, VSp, VSc, VSs, VSn, VSpc, VSfe, VSl.
    pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKN & _).
    destruct (stk_split psegs mN (ac_lo F) (sp + -96) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [STN _].
    assert (FRWN : rw_cells psegs mN (sp + -96)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRWI|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
        [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
    assert (FRMN : rw_cells psegs mN sp (flo ++ C8 hv0 :: fhi)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRMI|]. intros x Hx.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
        [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
    (* the model: rc = Z_OK, so dsl_hput of the stream *)
    replace (zr_rc zr =? Z_OK) with true by (rewrite RCOK; reflexivity).
    cbv beta iota.
    assert (RW0 : wz (zr_rc zr) = wz 0) by (rewrite RCOK; reflexivity). rewrite RW0.
    (* ==== rc = Z_OK: s3 = wb + 64; dsl_hput(V, K_DEF, q, s3) (A_wdwalkA.wd_putA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_putA.
    all: lazymatch goal with
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia
                         | (rngkx FPLEtN FSTKk)
                         | idtac ]
         end.
    all: try (clear - ALS SPLO; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (HPUTL F RNGN dN sN mN cN ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv K_DEF o q (WB + WB_BIAS) nb (sp + -96)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
                 ++ flo ++ C8 hv0 :: fhi));
        [ exact AOK
        | fpAk FPLEtN; [ exact FP]
        | exact MON
        | exact DIN
        | rewrite VSp, FIp, K5p; exact PLP2
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app; split; [exact FRWN|];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA; cbn [cells_size csize Nat.add];
          replace (sp + -96 + Z.of_nat 96) with sp by lia; exact FRMN
        | rewrite cells_size_app, Nat2Z.inj_add, <- FSZ;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA; cbn [cells_size csize Nat.add]; lia | clear - OSL; lia
        | clear - SP16; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, KILL_STACK_A; clear - SPLO; lia
        | left; split; [reflexivity| exists (zr_strm zr), ds; reflexivity]
        | unfold WB_BIAS; clear - RWB; lia
        | vm_compute; reflexivity
        | exact FRM0N ]. }
    cbv beta. intros [slot dH] sH RNGH msH [FPLEH HQ].
    destruct HQ as (raH & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FRH & fcH & mH
                    & dk & cH & -> & FRM0H & MCH & FRMH & PRH & ESL & KF & DIK & EDH & DIH & SLT & PWH & WRH).
    cbv beta iota delta [fst snd].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    (* the facts both returns share *)
    fptr_as FPLEtN FPLEH FPLEtH.
    pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGH dH sH mH cH) MCH) as (LAh & LBLh & errvh & MOH).
    pose proof MOH as (VH & RELH & WFH & CHH & SCRH & HPH & LRH & AEFH & SOH & PAYH & CFGH & IB1H & IB2H & IB3H & ERRH
                       & SPCH & MIH & STKH & AUXH & RTCH & SZ0H & SWH & SHZVH & GLOBH & VHUH & PENH).
    destruct (stk_split psegs mH (ac_lo F) (sp + -96) (ac_sp F) STKH ltac:(clear - SPLO ALS FSZ; lia)) as [STH _].
    pose proof FRMH as FRS2. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRS2.
    destruct FRS2 as (FRWH & FRMH').
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in FRMH'. cbn [cells_size csize Nat.add] in FRMH'.
    replace (sp + -96 + Z.of_nat 96) with sp in FRMH' by lia.
    assert (PRmH : presFA AI F (winVA F) m mH).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRN| exact PRH]. }
    assert (WRmH : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                     wview psegs mH (wa a) <> None).
    { intros a Ha HB W. apply WRH; [exact Ha| | apply WMN; exact (WR0I a Ha HB W)].
      destruct HB as (b & Hb & Hr). exists b. split; [| exact Hr].
      apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb]. }
    assert (MFdH : mfA 6 d dH).
    { assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite EDI; exact PC5).
      assert (M56 : mfA 5 d5 d6) by (rewrite EDI; apply wd_mfA_alloc; [zcst| exact PC5| exact DAN]).
      assert (M6N : mfA 1 d6 dN)
        by exact (wd_mfA_of_mf 1 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf true lnW d6 HLN PC6)).
      assert (M5N : mfA 6 d5 dN).
      { eapply wd_mfA_join; [exact (wd_mfA_mono 5 6 _ _ M56 ltac:(zcst))| exact (wd_mfA_mono 1 6 _ _ M6N ltac:(zcst))| |].
        - exact VSn.
        - rewrite EDI. reflexivity. }
      assert (PCN : d_pc dN <= d_fe dN) by (rewrite VSpc, VSfe; exact PC6).
      assert (MNH : mfA 0 dN dH) by (rewrite EDH; exact (wd_mfA_hput dN dk slot _ KF PCN)).
      change 6 with (0 + (6 + 0)).
      eapply wd_mfA_transW; [exact MF05| eapply wd_mfA_transW; [exact M5N| exact MNH| zcst| zcst]| zcst| zcst]. }
    assert (NTH : nthN slot (d_h dH) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds); h_n := WB + WB_BIAS |}).
    { rewrite EDH. cbn [d_h sd_h]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
      - reflexivity.
      - pose proof (vw_h_len _ (di_wf _ DIK)) as HL. rewrite HL. clear - SLT. lia. }
    assert (QR : 0 < q < 2^64) by (unfold q; clear - BK BTOP AL AH; lia).
    destruct HNS as [HN0|HNS].
    * (* ==== hn = NULL: return q (A_wdwalkA.wd_put0A) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_put0A RNGH x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRH fcH sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
           | |- zu64 _ => first [exact ZV | exact ZH]
           | |- _ = 0 => exact HN0
           | |- stk _ _ _ _ => exact STH
           | |- mem_inv _ _ => exact MIH
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               rngkx FPLEtH FSTKk
           | |- _ => first [ (exists j2; exact FRWH) | (clear - ALS SPLO ALO AL FSZ AAB AB47; lia)
                           | (first [assumption | lia]) ]
           end.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
      split; [exact FPLEtH|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
      exists h0, h1, h2, ha1, ha2, ha3, ha4, ha5, ha6, ha7, h3, h4, h5, h6, FRH, fcH, mH, cH, q, hv0.
      split; [reflexivity|]. split; [exact FRM0H|]. split; [exact MCH|]. split; [exact FRMH'|].
      split; [exact PRmH|]. split; [exact DIH|]. split; [exact MFdH|]. split; [exact WRmH|].
      split; [exact QR|]. split; [exact SLT|]. split; [unfold WB_BIAS; clear - RWB; lia|].
      split; [exact NTH|]. split; [exact PWH|].
      rewrite HN0. reflexivity.
    * (* ==== hn = the slot in the arm's frame: *hn = n, return q (A_wdwalkA.wd_putNA) ==== *)
      set (k0 := Z.of_nat (cells_size flo)) in *.
      assert (K0R : 0 <= k0) by (unfold k0; lia).
      assert (FSZ' : sp + k0 + 8 <= ac_sp F).
      { rewrite <- FSZ. unfold k0. rewrite cells_size_app. cbn [cells_size csize]. lia. }
      pose proof FRMH' as FRSP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRSP.
      destruct FRSP as (FLOH & FHIH). fold k0 in FHIH.
      change (C8 hv0 :: fhi) with ([C8 hv0] ++ fhi) in FHIH.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FHIH. destruct FHIH as (HVH & FHRH).
      cbn [cells_size csize Nat.add] in FHRH.
      (* the arithmetic below runs on the few facts it reads: a full-context lia (and Z.div_mod_to_equations) over this
         proof's ~400 hypotheses does not finish *)
      assert (HNZ : hn <> 0) by (clear - HNS K0R SPLO ALS ALO AL; lia).
      assert (SZHH : u8ro psegs mH (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0]).
      { unfold stk_shz0, ARM_STACK_A in SZ0H. apply wd_shz0_1.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs mH (ac_sp F - 131072) 131072);
          try (clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AH AAB AB47; lia).
        exact SZ0H. }
      assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGH hn 8).
      { rngk_sub FPLEtH FSTK; [ |];
          clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AH AAB AB47 TOP OSL; lia. }
      assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGH (Z.shiftr hn 3 + SHB) 1).
      { rngk_sub FPLEtH FSTKS; [ |];
          clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AH AAB AB47 TOP OSL;
          unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_putNA RNGH x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRH fcH sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
           | |- zu64 _ => first [exact ZV | exact ZH]
           | |- _ <> 0 => exact HNZ
           | |- stk _ _ _ _ => exact STH
           | |- mem_inv _ _ => exact MIH
           | |- rw_cells _ _ _ _ => rewrite HNS; exact HVH
           | |- u8ro _ _ _ _ => exact SZHH
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               first [ exact RHN | exact RHS
                     | rngkx FPLEtH FSTKk ]
           | |- _ => first [ (exists j2; exact FRWH) | (clear - HNS K0R FSZ' FSZ ALS SPLO ALO AL AAB AB47 HNZ; lia)
                           | (first [assumption | lia]) ]
           end.
      intros m7 MU7 WM7 MI7 HC7.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
      split; [exact FPLEtH|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
      (* the arm's frame at m7, the slot holding n *)
      assert (FRM7 : rw_cells psegs m7 sp (flo ++ C8 (wz (WB + 64)) :: fhi)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
        - eapply rw_cells_transport; [exact FLOH| exact MU7| exact WM7|]. cbn [disjoint_from]. fold k0.
          split; [clear - HNS K0R; lia| exact I].
        - fold k0. change (C8 (wz (WB + 64)) :: fhi) with ([C8 (wz (WB + 64))] ++ fhi).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [rewrite <- HNS; exact HC7|].
          cbn [cells_size csize Nat.add]. eapply rw_cells_transport; [exact FHRH| exact MU7| exact WM7|].
          cbn [disjoint_from]. split; [clear - HNS K0R; lia| exact I]. }
      assert (STA7 : stk psegs m7 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m7 (ac_lo F) sp _ STF FRM7 ltac:(clear - SPLO ALS; lia)) as X.
        replace (sp + Z.of_nat (cells_size (flo ++ C8 (wz (WB + 64)) :: fhi))) with (ac_sp F) in X; [exact X|].
        rewrite <- FSZ. rewrite !cells_size_app. reflexivity. }
      assert (WA7 : warmA F [(hn, hn + 8)] [])
        by (apply warmA_cons_stk; [clear - HNS K0R FSZ' SPLO ALS ALO AL; lia| clear - HNS K0R FSZ' SPLO ALS ALO AL; lia
                                  | apply warmA_nil]).
      assert (SI7 : scr_ivsA LAh []) by (intros iv []).
      assert (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A).
      { unfold ARM_STACK_A in *. unfold stk_shz0, shz0 in *.
        eapply wd_u8ro_shadow_keep;
          [exact SZ0H| exact MU7| clear - ALS ALO AL AH AAB AB47 SPLO; lia
          | | clear - HNS K0R SPLO ALS ALO AL AH; lia].
        rewrite repeat_length. apply wd_nshz_small; clear - ALS ALO AL AH AAB AB47 SPLO; lia. }
      exists h0, h1, h2, ha1, ha2, ha3, ha4, ha5, ha6, ha7, h3, h4, h5, h6, FRH, fcH, m7, cH, q, (wz (WB + 64)).
      split; [reflexivity|]. split; [exact FRM0H|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
          [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
          | exact MOH| exact AOK| exact MU7| exact WM7| exact WA7| exact SI7| exact MI7| exact STA7| | reflexivity
          | exact SZ07| | | exact RELH| exact WFH| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SOH| exact MU7| exact WM7| |];
            cbn [disjoint_from]; repeat split; clear - HNS K0R SPLO ALS ALO AL AH; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCRH| reflexivity| exact MU7| exact WM7| | | | |];
            cbn [disjoint_from]; try (repeat split; clear - HNS K0R SPLO ALS ALO AL AH VT VIM; lia).
          intros b Hb.
          assert (INb : In b (ac_lb F ++ LAh ++ LBLh)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNGH mH sH LAh LBLh b HPH INb) as BB.
          repeat split; clear - BB HNS K0R SPLO ALS ALO AL; lia.
        - unfold VAT in *. eapply rw_cells_transport; [exact VH| exact MU7| exact WM7|]. rewrite vcells_size.
          cbn [disjoint_from]. unfold VSIZE. split; [clear - HNS K0R SPLO ALS ALO AL VT; lia| exact I]. }
      split; [exact FRM7|].
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRmH|].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HPH | exact AOK | exact MU7 | exact WM7 | exact WA7 | exact SI7 ]. }
      split; [exact DIH|]. split; [exact MFdH|].
      split; [intros a Ha HB W; apply WM7; exact (WRmH a Ha HB W)|].
      split; [exact QR|]. split; [exact SLT|]. split; [unfold WB_BIAS; clear - RWB; lia|].
      split; [exact NTH|]. split; [exact PWH|].
      replace (hn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HNZ). reflexivity.
  Qed.

  Lemma wd_failnA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA : list ablk3),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (j2 : list byte),
    forall (s2 : PStateA),
    forall (m3 : mem),
    forall (p : aptrA),
    forall (A : Z),
    forall (LIVE : d_live d1 + (16 + 112) <= 4194304),
    let c2 := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) : vmc in
    let d2 := A_zallocA.zgrantA d1 p (16 + 112) : DS in
    let q := A + 16 : Z in
    forall (SOE3 : psa_so s2 = psa_so s),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (d5 : DS),
    forall (D5 : dinv d5),
    forall (K5p : d_prog d5 = d_prog d2),
    forall (K5c : d_cfg d5 = d_cfg d2),
    forall (K5f : d_fe d5 = d_fe d2),
    forall (K5h : d_h d5 = d_h d2),
    forall (K5t : d_t d5 = d_t d2),
    forall (K5a : d_arena d5 = d_arena d2),
    forall (K5b : d_blocks d5 = d_blocks d2),
    forall (K5s : d_sched32 d5 = d_sched32 d2),
    forall (K5n : d_alloc_n d5 = d_alloc_n d2),
    forall (K5o : d_out_bytes d5 = d_out_bytes d2),
    forall (K5w : d_out_written d5 = d_out_written d2),
    forall (K5g : d_digest d5 = d_digest d2),
    forall (K5r : d_terse d5 = d_terse d2),
    forall (K5l : d_live d5 = d_live d2),
    forall (LV : Z),
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV),
    forall (WB : Z),
    forall (ML : Z),
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML),
    forall (ST : Z),
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST),
    forall (BK : AddrA.img_hi <= A ∧ A + (16 + 112) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (VIMA3 : AddrA.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (m5 : mem),
    forall (RLV : -1 <= LV <= 9),
    forall (RWB : -16 <= WB <= 32),
    forall (RML : 1 <= ML <= 9),
    forall (RST : 0 <= ST <= 4),
    forall (AN5 : d_alloc_n d5 = d_alloc_n d),
    forall (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5)),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESP : bv_unsigned (wz (sp + -96)) = sp + -96),
    forall (zr : ZRet),
    forall (d6 : DS),
    forall (s3 : PStateA),
    forall (RNG3 : footprint),
    forall (u0 u1 u2 b7 u3 u4 u5 u6 : word),
    forall (FRI : bvmap 5 word),
    forall (fcI : bv 32),
    forall (mI : mem),
    forall (FRM0I : frm0 fcI),
    forall (EDI : d6 = sd_alloc_n (sd_blocks d5 (d_blocks d5)) (d_alloc_n d6)),
    forall (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5),
    forall (SOI : psa_so s3 = psa_so s2),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (RCN : zr_rc zr ≠ Z_OK),
    forall (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3),
    forall (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)),
    forall (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)),
    forall (PR35 : presFA AI F (winVA F) m3 m5),
    forall (PRI5 : presFA AI F (winVA F) m5 mI),
    forall (WR0I : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs mI (wa a) ≠ None),
    forall (MF05 : mfA 0 d d5),
    forall (OB5 : d_out_bytes d5 = d_out_bytes d),
    forall (AN5x : 0 <= d_alloc_n d5 ∧ d_alloc_n d5 + 5 < 2 ^ 31),
    forall (PC5 : d_pc d5 <= d_fe d5),
    forall (FIa : d_arena d6 = d_arena d5),
    forall (FIt : d_t d6 = d_t d5),
    forall (FIp : d_prog d6 = d_prog d5),
    forall (FIc : d_cfg d6 = d_cfg d5),
    forall (FIh : d_h d6 = d_h d5),
    forall (FIb : d_blocks d6 = d_blocks d5),
    forall (MCI : MemInvAc LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)),
    forall (OBI : d_out_bytes d6 = d_out_bytes d),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (λ (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), implMDA RNG' (ret None r.2) s' (λ (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrA.d___str__82) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrA.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 m3 p A LIVE c2 d2 q SOE3 PR03 d5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HL4 RM1 RM2 RM3 ESP zr d6 s3 RNG3 u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI FRM0I EDI DAN SOI RCR RCN FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5 FIa FIt FIp FIc FIh FIb MCI OBI.
      (* ==== dsl_note at the library ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE_L F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl
                  (wd_lineW LV WB ML ST (zr_rc zr))
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i LV;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i WB;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ML;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i ST;
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                  AddrA.d___str__82 (sp + -96) []);
          [ exact AOK
          | fpAk FPLEt; [ exact FP]
          | exact MCI | exact SF0 | exact SF3
          | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; clear - SPLO; lia
          | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
          | clear - SP16; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil;
            clear - SPLO ALS ALO AL FSZ AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.args_staticA app];
            refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.arg_staticA];
            (split; [clear - RLV RWB RML RST RCR; lia
                    | rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply wd_mod64_mod32])
          | unfold wd_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlinesD.zline_want_def;
            clear - RLV RWB RML RST RCR; lia
          | vm_compute; reflexivity
          | apply wd_line_lenW
          | apply wd_line_bytesW
          | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
          | exact FRM0I ]. }
      cbv beta. intros [u dN] sN RNGN msN [FPLEN NP].
      destruct NP as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                      & -> & FRM0N & EDN & MCN & PRN & MUN & WMN & KPN).
      cbn [snd] in EDN, MCN |- *. subst dN.
      fptr_as FPLEt FPLEN FPLEtN.
      pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGN _ sN mN _) MCN) as (LAn & LBLn & errvn & MON).
      pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKN & _).
      destruct (stk_split psegs mN (ac_lo F) (sp + -96) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [STN _].
      assert (FRWN : rw_cells psegs mN (sp + -96)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRWI|]. intros x Hx.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
          [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
      cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
      (* ==== rc != Z_OK: return 0 (A_wdwalkA.wd_rcbadA) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_rcbadA RNGN x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRN fcN sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
           | |- bv_unsigned _ <> 0 =>
               rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); unfold Z_OK in RCN;
               intros E0; apply RCN; clear - E0 RCR; Z.div_mod_to_equations; lia
           | |- zu64 _ => first [exact ZV | exact ZH]
           | |- stk _ _ _ _ => exact STN
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               rngkx FPLEtN FSTKk
           | |- _ => first [ (exists j2; exact FRWN) | (clear - ALS SPLO ALO AL FSZ AAB AB47; lia)
                           | (first [assumption | lia]) ]
           end.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
      split; [exact FPLEtN|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
      exists n0, n1, n2, na1, na2, na3, na4, na5, na6, na7, n3, n4, n5, n6, FRN, fcN, mN. eexists. exists 0, hv0.
      split; [reflexivity|]. split; [exact FRM0N|].
      split; [exact MCN|].
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRMI|]. intros x Hx.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
          [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5| exact PRN]. }
      assert (HLN : zlength (wd_lineW LV WB ML ST (zr_rc zr)) <= 239) by (pose proof (wd_line_lenW LV WB ML ST (zr_rc zr)); lia).
      assert (DI6 : dinv d6).
      { rewrite EDI. apply wd_dinv_alloc; [exact D5| clear - DAN AN5x; lia|].
        apply (wd_ids_ok_grow [] _ (d_alloc_n d5)); [exact IDS5| intros b []| constructor| clear - DAN; lia]. }
      assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite EDI; exact PC5).
      split.
      { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv true _ d6 HLN
                 ltac:(rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia)
                 DI6). }
      split.
      { assert (M56 : mfA 5 d5 d6) by (rewrite EDI; apply wd_mfA_alloc; [zcst| exact PC5| exact DAN]).
        assert (M6N : mfA 1 d6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wd_lineW LV WB ML ST (zr_rc zr)) d6))
          by exact (wd_mfA_of_mf 1 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf true _ d6 HLN PC6)).
        assert (M5N : mfA 6 d5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wd_lineW LV WB ML ST (zr_rc zr)) d6)).
        { eapply wd_mfA_join; [exact (wd_mfA_mono 5 6 _ _ M56 ltac:(zcst))| exact (wd_mfA_mono 1 6 _ _ M6N ltac:(zcst))| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.vnote_d_same true (wd_lineW LV WB ML ST (zr_rc zr)) d6)
              as (_ & _ & _ & _ & _ & _ & _ & AN & _). exact AN.
          - rewrite EDI. reflexivity. }
        change 6 with (0 + 6). eapply wd_mfA_transW; [exact MF05| exact M5N| zcst| zcst]. }
      split; [intros a Ha HB W; apply WMN; exact (WR0I a Ha HB W)|].
      split; [reflexivity| intros _; reflexivity].
  Qed.

  Lemma wd_afterA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (WF1 : vm_wf d1),
    forall (KPg : d_prog d1 = d_prog d),
    forall (KCf : d_cfg d1 = d_cfg d),
    forall (KFe : d_fe d1 = d_fe d),
    forall (KH : d_h d1 = d_h d),
    forall (KT : d_t d1 = d_t d),
    forall (KAr : d_arena d1 = d_arena d),
    forall (KBl : d_blocks d1 = d_blocks d),
    forall (KSc : d_sched32 d1 = d_sched32 d),
    forall (KAn : d_alloc_n d1 = d_alloc_n d),
    forall (KOb : d_out_bytes d1 = d_out_bytes d),
    forall (KOw : d_out_written d1 = d_out_written d),
    forall (KDg : d_digest d1 = d_digest d),
    forall (KTe : d_terse d1 = d_terse d),
    forall (KLv : d_live d1 = d_live d),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + 648 <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + 648 <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (j2 : list byte),
    forall (s2 : PStateA),
    forall (RNG2 : footprint),
    forall (FPLE2 : ITreeAU2.fp_le RNG RNG2),
    forall (m3 : mem),
    forall (p : aptrA),
    forall (A : Z),
    forall (LIVE : d_live d1 + (16 + 112) <= 4194304),
    let c2 := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) : vmc in
    let d2 := A_zallocA.zgrantA d1 p (16 + 112) : DS in
    forall (HP3 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3),
    let q := A + 16 : Z in
    forall (SOE3 : psa_so s2 = psa_so s),
    forall (FRM3 : rw_cells psegs m3 sp (flo ++ C8 hv0 :: fhi)),
    forall (FRW3 : rw_cells psegs m3 (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)),
    forall (PR03 : presFA AI F (winVA F) m m3),
    forall (WR03 : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs m3 (wa a) ≠ None),
    forall (d5 : DS),
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2)),
    forall (W5 : vm_wf d5),
    forall (D5 : dinv d5),
    forall (MF5 : mfA 0 d2 d5),
    forall (K5p : d_prog d5 = d_prog d2),
    forall (K5c : d_cfg d5 = d_cfg d2),
    forall (K5f : d_fe d5 = d_fe d2),
    forall (K5h : d_h d5 = d_h d2),
    forall (K5t : d_t d5 = d_t d2),
    forall (K5a : d_arena d5 = d_arena d2),
    forall (K5b : d_blocks d5 = d_blocks d2),
    forall (K5s : d_sched32 d5 = d_sched32 d2),
    forall (K5n : d_alloc_n d5 = d_alloc_n d2),
    forall (K5o : d_out_bytes d5 = d_out_bytes d2),
    forall (K5w : d_out_written d5 = d_out_written d2),
    forall (K5g : d_digest d5 = d_digest d2),
    forall (K5r : d_terse d5 = d_terse d2),
    forall (K5l : d_live d5 = d_live d2),
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))),
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))),
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))),
    forall (BK : AddrA.img_hi <= A ∧ A + (16 + 112) <= 2147446784 ∨ 17594333495296 <= A ∧ A + (16 + 112) <= ATOP),
    forall (BN0 : 0 <= 16 + 112),
    forall (BTOP : A + (16 + 112) <= ATOP),
    forall (B16 : A mod 16 = 0),
    forall (INQ : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 16 + 112 |} (LBa F ((p, A, 16 + 112) :: LA) LBL)),
    forall (PLP2 : 0 < zlength (d_prog d2)),
    forall (VIMA3 : AddrA.img_hi <= V_A F),
    forall (PLP3 : 0 < mv_prog_len c2),
    forall (BUFAP : Ab + kb <= A ∨ A + (16 + 112) <= Ab),
    forall (VQ : V_A F + 648 <= A ∨ A + (16 + 112) <= V_A F),
    forall (QBAND : q + 88 <= SHB ∨ SHB + 2 ^ 44 <= q + 64),
    forall (m5 : mem),
    forall (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] m3 m5),
    forall (WM35 : wmono psegs m3 m5),
    forall (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m5),
    forall (RLV : -1 <= A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) <= 9),
    forall (RWB : -16 <= A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) <= 32),
    forall (RML : 1 <= A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) <= 9),
    forall (RST : 0 <= A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) <= 4),
    forall (AN5 : d_alloc_n d5 = d_alloc_n d),
    forall (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5)),
    forall (OB :  ∀ b : ablk3, In b (ac_lb F ++ LA ++ LBL) → (ab3_addr b + ab3_size b <= A ∨ A + (16 + 112) <= ab3_addr b) ∧ (ab3_addr b + ab3_size b <= V_A F ∨ V_A F + 648 <= ab3_addr b) ∧ ABase.AIMG_HI <= ab3_addr b ∧ ab3_addr b + ab3_size b <= ATOP),
    forall (HAo : Z → option Z),
    forall (HL4 : (4 ≤ length LA)%nat),
    forall (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo),
    forall (SDF : SREP_DEF_FRAME_A srep_defA),
    forall (SIF : SREP_INF_FRAME_A srep_infA),
    forall (TRF : TREP_FRAME_A trepA tfpA),
    forall (TFP : TREP_FP_A trepA tfpA),
    forall (TRA : TREP_ARENA_A trepA tfpA),
    forall (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESP : bv_unsigned (wz (sp + -96)) = sp + -96),
    ∀ (a : option deflate_state * ZRet * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), A_d2wStmt.d2w_postA AI (wz A_wdsegA.A_WD_RET_DI) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) (wz hn) (wz q) (wz (V_A F)) (wz (A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)))) (wz (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)))) (wz (A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)))) (wz (A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)))) x23 (wz SHB) x25 x26 x27 (ac_L F) RNG2 d5 s2 (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL (ac_fk F) (ac_lo F) q (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) m5 a s' RNG' ms' → implMDA RNG' ((let '(os, zr) := a.1 in znote psa_so set_so_psa (DslBytes.s "want_def lvl=" ++ sdecZ (A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))) ++ DslBytes.s " wb=" ++ sdecZ (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) ++ DslBytes.s " ml=" ++ sdecZ (A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))) ++ DslBytes.s " st=" ++ sdecZ (A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some ds => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) + WB_BIAS);; ret (Some (slot, A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) + WB_BIAS, zr_strm zr, ds)) else ret None | None => ret None end) a.2) s' (λ (r : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG'0 ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s'0 RNG'0 ms'0) ms'.
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 FPLE2 m3 p A LIVE c2 d2 HP3 q SOE3 FRM3 FRW3 PR03 WR03 d5 R5 W5 D5 MF5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l ELV EML EST BK BN0 BTOP B16 INQ PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 MU35 WM35 HP5 RLV RWB RML RST AN5 IDS5 OB HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP.
    (* ==== after deflateInit2_ ==== *)
    cbv beta. intros [[os zr] d6] s3 RNG3 ms6 POST6. cbv beta iota in POST6.
    destruct POST6 as (FPLEI & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FRI & fcI & mI & nb & NL
                       & -> & FRM0I & EDI & DAN & NBI & NBD & LBRI & HPI & SOI & AEFI & MII & RTI & STI & SZI & KEEPI & RCR
                       & RES).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_TICKS in DAN.
    cbv beta iota delta [fst snd].
    fptr_as FPLE2 FPLEI FPLEt.
    rewrite ESP in STI, SZI.
    (* what the call keeps for want_def: the stack at and above its sp *)
    assert (KST : forall a, sp + -96 <= a < 2^47 ->
              mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None)).
    { intros a Ha. apply KEEPI; [clear - Ha SPLO ALS ALO AL; lia| left; rewrite ESP; exact Ha|].
      intros [X|X].
      - unfold fp_strmA, q in X. clear - X Ha BK ALO AL SPLO ALS. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
        clear - X Ha SPLO ALS ALO AL. lia. }
    assert (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)).
    { assert (F5 : rw_cells psegs m5 sp (flo ++ C8 hv0 :: fhi)).
      { eapply rw_cells_transport; [exact FRM3| exact MU35| exact WM35|]. cbn [disjoint_from].
        unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
      destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (FRWI : rw_cells psegs mI (sp + -96)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
    { assert (F5 : rw_cells psegs m5 (sp + -96)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
      { eapply rw_cells_transport; [exact FRW3| exact MU35| exact WM35|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA. cbn [disjoint_from cells_size csize Nat.add].
        unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
      destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    (* ==== s7 = rc; dsl_note(V, "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n", ..) (A_wdsegA.wdA_c2) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wdA_c2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    set (LV := A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))) in *.
    set (WB := A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) in *.
    set (ML := A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))) in *.
    set (ST := A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))) in *.
    fold (wd_lineW LV WB ML ST (zr_rc zr)).
    (* ---- the arm-level preservation and the callers' writability through the hooks, the reads and the call ---- *)
    assert (NXA : forall a, (A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648
                             \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a) ->
                   ~ aclientA AI F (winVA F) a).
    { intros a XA HC. unfold aclientA in HC.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in XA.
      destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
      - clear - XA H1 BK VT ALO AL ALS. lia.
      - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & O2 & O3 & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in O3. clear - XA Hr O1 O2 O3. lia.
      - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
          as (B0 & _ & BB).
        assert (NE : bq <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
        { intros ->. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3) as ND.
          unfold LBa in ND. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA; [exact ND| | exact Hb].
          apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INQ NE)
          as [DJ|DJ]; cbn in DJ;
          unfold winVA, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in NWa, B0;
          clear - XA Hr DJ NWa B0; lia.
      - destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
        unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA. clear - XA Hr HI NA BK VIM. lia.
      - assert (A47 : 0 <= a' < 2 ^ 47).
        { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                        (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
        assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
        { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. lia. }
        unfold SHB in SB. clear - XA SB BK VBAND. lia. }
    assert (PR35 : presFA AI F (winVA F) m3 m5).
    { intros a Ha HC. split; [| apply WM35]. apply MU35. rewrite wa_unsigned by lia. cbn [outside].
      assert (N1 : ~ (A <= a < A + (16 + 112))) by (intros X; exact (NXA a (or_introl X) HC)).
      assert (N2 : ~ (V_A F <= a < V_A F + 648)) by (intros X; exact (NXA a (or_intror (or_introl X)) HC)).
      unfold q. clear - N1 N2. repeat split; lia. }
    assert (PRI5 : presFA AI F (winVA F) m5 mI).
    { intros a Ha HC.
      assert (NXa : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.d2wX q a).
      { intros [X|X].
        - unfold fp_strmA, q in X. assert (XA : A <= a < A + (16 + 112)) by (clear - X; lia).
          exact (NXA a (or_introl XA) HC).
        - exact (NXA a (or_intror (or_intror X)) HC). }
      pose proof HC as HC'. unfold aclientA in HC'.
      destruct HC' as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
      - apply KEEPI; [exact Ha| left; rewrite ESP; clear - H1 SPLO ALS FSZ; lia| exact NXa].
      - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists (to_ablock bq). split.
        + apply in_or_app; left; apply in_map. apply in_or_app; left; apply in_or_app; left; exact Hb.
        + destruct bq as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists bq. split; [apply in_or_app; right; exact Hb| exact Hr].
      - apply KEEPI; [exact Ha| right; left; exact Hi| exact NXa].
      - destruct Ha' as [X|(bq & Hb & Hr)].
        + apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
          split; [left; clear - X ALO AL ALS; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of].
        + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
          * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP5
                        (in_or_app _ _ _ (or_intror Hb)) HPI (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
            split; [exact E| intros _; exact W].
          * apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
            split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
            symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of. }
    assert (WR0I : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                     wview psegs mI (wa a) <> None).
    { intros a Ha HB W. apply (WR03 a Ha HB) in W. apply WM35 in W.
      destruct HB as (b & Hb & Hr).
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
      pose proof (OB b Hb') as (O1 & _ & O3 & _).
      refine (proj2 (KEEPI a Ha _ _) W).
      - right; right; left. exists (to_ablock b). split.
        + apply in_or_app; left; apply in_map. apply in_or_app; left.
          apply in_app_or in Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb| apply in_or_app; right; right; exact Hb].
        + destruct b as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      - intros [X|X].
        + unfold fp_strmA, q in X. clear - X Hr O1. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in O3. clear - X Hr O3. lia. }
    (* ---- the D-state: a read, the grant, five reads (grade 0), the call's ticks ---- *)
    assert (MF05 : mfA 0 d d5).
    { pose proof (vw_cur _ WF1) as (_ & PCa & _).
      assert (MFa : mfA 0 d d1) by (rewrite ED1; apply wd_mfA_u8_0; exact PCFE).
      assert (MFb : mfA 0 d1 d2) by (apply wd_mfA_zgrant; exact PCa).
      change (mfA (0 + (0 + 0)) d d5).
      eapply wd_mfA_transW; [exact MFa| eapply wd_mfA_transW; [exact MFb| exact MF5| zcst| zcst]| zcst| zcst]. }
    assert (OB5 : d_out_bytes d5 = d_out_bytes d).
    { pose proof MF05 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O _ _ _ _]. clear - O. lia. }
    assert (AN5x : 0 <= d_alloc_n d5 /\ d_alloc_n d5 + 5 < 2^31).
    { pose proof (vw_alloc_n _ W5) as AN. rewrite AN5 in AN |- *. clear - AN RM2. lia. }
    pose proof (vw_cur _ W5) as (_ & PC5 & _).
    assert (LVM : forall HA m0 (e e' : DS) ps LA0 LBL0, librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA ->
              d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e ->
              librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA).
    { intros HA0 m0 e e' ps LA0 LBL0 H Eh Et Eb _.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m0 e e' ps LA0 LBL0 HA0
               H Eh Et Eb). }
    destruct os as [ds|].
    2: {
      (* ======== deflateInit2_ failed: the note at the library, return 0 ======== *)
      destruct RES as (RCN & -> & -> & MSG).
      cbn [app] in EDI.
      assert (FI : d_arena d6 = d_arena d5 /\ d_t d6 = d_t d5 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5
                   /\ d_h d6 = d_h d5 /\ d_blocks d6 = d_blocks d5) by (rewrite EDI; repeat split; reflexivity).
      destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
      assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
        by (rewrite EDI; generalize (d_blocks d5) (d_alloc_n d6); revert R5;
            generalize d5 (A_wdwalkA.wdA_v5 c2); intros dd cc H bl k; exact H).
      assert (WFI : vm_wf d6) by (rewrite EDI; apply wd_vm_wf_alloc; [exact W5| clear - DAN AN5x; lia]).
      (* the invariant after the failed call (A_pendCloseA.plain_closeA_fpk), back at the library *)
      assert (MOI : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG3 d6 s3 mI
                      (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendCloseA.plain_closeA_fpk
          with (d0 := d1) (d := d5) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -96).
        all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                   | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                   | exact ACI_BUFH | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                   | exact MO5h | exact LXo5 | idtac ].
        all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                   | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb
                   | (rewrite K5t; reflexivity) | (rewrite K5h; reflexivity) | (rewrite K5b; reflexivity)
                   | (rewrite <- app_assoc in HPI; exact HPI)
                   | lazymatch goal with
                     | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                     | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                     | |- _ <= ac_sp _ => clear - FSZ; lia
                     end
                   | idtac ].
        intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite ESP, <- app_assoc; exact HC| exact NX]. }
      assert (MCI : MemInvAc LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)).
      { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2))).
        exists ((p, A, 16 + 112) :: LA), ([] ++ LBL), errv. eapply wd_minvo_swap; [exact MOI|].
        pose proof MOI as (_ & _ & _ & _ & _ & _ & LRI & _). exists HAo. exact LRI. }
      assert (OBI : d_out_bytes d6 = d_out_bytes d) by (rewrite EDI; exact OB5).
      exact (wd_failnA F RNG d s m c LA hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 m3 p A LIVE SOE3 PR03 d5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HL4 RM1 RM2 RM3 ESP zr d6 s3 RNG3 u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI FRM0I EDI DAN SOI RCR RCN FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5 FIa FIt FIp FIc FIh FIb MCI OBI).
    }
    exact (wd_okA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE SOE3 PR03 d5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 RLV RWB RML RST AN5 IDS5 HAo HL4 LXo5 TFP TRA MO5h RM1 RM2 RM3 ESP ds zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt FRMI FRWI PR35 PRI5 WR0I MF05 OB5 AN5x PC5).
  Qed.

  Lemma wd_missA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (AOK : actx_siteA F),
    forall (FP : fpA F RNG),
    forall (V : VAT psegs m (V_A F) c),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (SO : stdout_file m (psa_so s)),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (HTR : In [ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 0x5c] (ABase.al_U (ac_L F))),
    forall (FTR : Forall (λ r : Z, In [ABase.AFREE_PC; r] (ABase.al_U (ac_L F))) A_d2wStmt.D2W_FREE_RAS),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (ROOM : arm_room d),
    forall (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : rw_cells psegs m sp (flo ++ C8 hv0 :: fhi)),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1)),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
    forall (WF1 : vm_wf d1),
    forall (KP1 : A_hsiteA.dkeepA d d1),
    forall (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None),
    forall (VT : V_A F + 648 <= ATOP),
    forall (RVA : amem_rng (V_A F) 648),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (ZV : zu64 (V_A F)),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ZH : zu64 hn),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + VSIZE <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + VSIZE <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (RSS : ExecF.rng RNG (shadow_of (sp + -88)) 1),
    forall (y11 y12 y13 y14 y15 y16 y17 : word),
    forall (m2 : mem),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c))),
    forall (ST2 : stk psegs m2 (ac_lo F) (sp + -96)),
    forall (NC2 : rw_cells psegs m2 (sp + -88) [C8 (H_hget.hget_n (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF) (wz 0))]),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (DI1 : dinv d1),
    forall (MF1 : mfA 1 d d1),
    forall (MU02 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m2),
    forall (WM02 : wmono psegs m m2),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (SZ0K : ∀ m' : mem, munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m' → stk_shz0 psegs m' (ac_sp F) ARM_STACK_A),
    forall (LAD : ∀ b : ablk3, In b LA → disjoint_from [(sp - 112, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)),
    forall (FR2 : ∀ nw : word, rw_cells psegs m2 (sp + -88) [C8 nw] → A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw),
    ExecF.evtF psegs RNG (λ ms' : machine_state, implMDA RNG ((ok <- dsl_zalloc (amallocD RESV) Lz SIZEOF_z_stream;; (if negb ok then ret None else lv <- dsl_choice 11;; bs <- dsl_choice 8;; wrap <- dsl_choice 3;; mlc <- dsl_choice 9;; stc <- dsl_choice 5;; ' (os, zr) <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, Deflate.deflateInit2_m hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} (-1 + Z.of_N lv) Z_DEFLATED (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap) (1 + Z.of_N mlc) (Z.of_N stc));; znote psa_so set_so_psa (DslBytes.s "want_def lvl=" ++ sdecZ (-1 + Z.of_N lv) ++ DslBytes.s " wb=" ++ sdecZ (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap) ++ DslBytes.s " ml=" ++ sdecZ (1 + Z.of_N mlc) ++ DslBytes.s " st=" ++ sdecZ (Z.of_N stc) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some ds => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap + WB_BIAS);; ret (Some (slot, ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap + WB_BIAS, zr_strm zr, ds)) else ret None | None => ret None end)) d1) s (λ (r : option ZArmsGen.defh * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG' ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_HGET) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz hn) x9 (wz (H_hget.hget_p (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF))) y11 y12 y13 y14 y15 y16 y17 (wz (V_A F)) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31) FR (ret_pc (wz A_wdsegA.A_WD_RET_HGET)) fc None m2 (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU SF0 SF3 HTR FTR PLP ROOM RSV FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP VFK UZ1 VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk d1 EG REL1 WF1 KP1 HG VT RVA VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2.
  rewrite HG in NC2. cbn [H_hget.hget_p H_hget.hget_n] in NC2 |- *. rewrite HG. cbn [H_hget.hget_p].
  destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
  (* the opened invariant at dsl_zalloc's call: memory m2, the D-state d1, V's cells after the read *)
  assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
  { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
    repeat split; lia. }
  pose proof (FR2 _ NC2) as FRW2. destruct FRW2 as [j2 FRW2].
  assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
  { pose proof (stk_release psegs m2 (ac_lo F) (sp + -96) _ ST2 FRW2 ltac:(lia)) as X.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in X.
    cbn [cells_size csize Nat.add] in X. replace (sp + -96 + Z.of_nat 96) with sp in X by lia.
    pose proof (stk_release psegs m2 (ac_lo F) sp _ X FRM2 ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
  assert (WA : warmA F [(sp - 112, sp); (V_A F + 16, V_A F + 24)] []).
  { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
    right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
  assert (SI : scr_ivsA LA []) by (intros iv []).
  assert (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv).
  { eapply minvo_closeWD; [exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| |
                           exact (SZ0K m2 MU02)| | exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KAr
                         | exact KH| exact KT| exact KBl| exact KPg| exact KCf| exact KSc| exact KAn].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
        cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
        [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
        cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
  (* ==== not found: dsl_zalloc(V, 112) (A_wdwalkA.wd_missA, then A_sitesA.zalloc_siteA) ==== *)
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_missA RNG x1 (wz (ac_gp F)) (wz RATP_A)
            x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
  all: lazymatch goal with
       | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
       | |- _ => first [ assumption | (unfold zu64; lia) | lia | (exists j2; exact FRW2) ]
       end.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
  { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zalloc_siteA RESV LIB hp AI glob_shzA) with (n := 112).
    all: first [ exact MSETF | exact (ll_frameA _ _ LAWS) | exact (ll_arenaA _ _ LAWS) | exact GS_FRAME
               | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE
               | exact ACI_BUF | exact AOK | exact FP | exact MO2 | exact RSV | exact ST2 | idtac ].
    all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *.
    all: first [ lia | idtac ].
    pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in *.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
    exact S2. }
  cbv beta. intros [ok d2] s2 RNG2 ms3 [FPLE2 PO2].
  destruct PO2 as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
  pose proof ZC as (MI3 & STA3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                    & FRK3 & PR23 & ZP3).
  pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & (PEN2m & PEN2r)).
  (* the frames ride through the allocator (they lie at or above its call's sp) *)
  assert (FRM3 : rw_cells psegs m3 sp (flo ++ C8 hv0 :: fhi)) by (apply (FRK3 _ _ FRM2); lia).
  assert (FRW3 : rw_cells psegs m3 (sp + -96)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
  { apply (FRK3 _ _ FRW2).
    - lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA. cbn [cells_size csize Nat.add]. lia. }
  destruct (stk_split psegs m3 (ac_lo F) (sp + -96) (ac_sp F) STA3 ltac:(lia)) as [ST3 _].
  (* the arm-level preservation and the callers' writability up to here *)
  assert (PR03 : presFA AI F (winVA F) m m3).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR23].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
      first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
  assert (WR03 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                   wview psegs m3 (wa a) <> None).
  { intros a Ha (b & Hb & Hr) W. apply WM02 in W.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -96) m2 m3
                    AOK HP2 ZP3 b a ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb) Hr)).
    exact W. }
  destruct ok; cbn [negb].
  + (* ======== granted: the create path ======== *)
    destruct CASE as (p & A & -> & -> & BR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BLK3 & RA3 & RSA3).
    set (c2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
    set (d2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d1 p (16 + 112)) in *.
    assert (DI2 : dinv d2)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LIVE]).
    (* the model's five choices: dsl_u8 reads (wd_choices5A) *)
    cbv beta iota delta [negb].
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 11)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 8)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 3)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta zeta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 9)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 5)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
    cbv beta zeta.
    destruct (wd_choices5A (ac_pay F) (ac_cfg F) d2 c2 REL3 WF3 DI2)
      as (R5 & W5 & D5 & MF5 & K5 & ELV & EWB & EML & EST).
    (* the fresh z_stream q = A + 16 in the granted block *)
    set (q := A + 16) in *.
    pose proof BR as (BK & BN0 & BTOP & B16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (INQ : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
      apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG2 (psa_m s2)
                (LBa F ((p, A, 16 + 112) :: LA) LBL) m3 p A (16 + 112) q 112 HP3 INQ ltac:(unfold q; lia)
                ltac:(unfold q; lia) ltac:(lia)) as (SHQ & _ & RQ & _).
    assert (SZQ : shz0 psegs m3 q 112)
      by (apply wd_shz_al_shz0; [unfold q; lia| lia| unfold q; Z.div_mod_to_equations; lia| exact SHQ]).
    assert (RQS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) 14).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB, q;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    change (Z.to_nat 112) with 112%nat in BLK3.
    assert (BLK3' : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); CB 8 (repeat (Z_to_bv 8 0) 8);
                                           CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8);
                                           CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { pose proof (rw_cells_split_CB psegs m3 q [] 112 (repeat (Z_to_bv 8 0) 112) [] [64; 8; 8; 8; 24]%nat) as X.
      cbn [app] in X. specialize (X BLK3 eq_refl). exact X. }
    pose proof (ll_fa_readyA _ _ LAWS m3 d1 (pws (set_pc c (u8_pc c))) LA LBL LR3) as FAR3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* ==== the hooks (A_wdwalkA.wd_hooksA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_hooksA with (q := q) (lo := ac_lo F).
    (*           speed: footprint goals to rngkx first; arithmetic ones by the trimmed lia (the block's band keeps BK),
       one plain lia last *)
    all: lazymatch goal with
         | |- forall m' : word -> option byte, _ => idtac
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
             first [ assumption | (rngkx FPLE2 FSTKk) | (rngkx FPLE2 FIMG) | idtac ]
         | |- _ => first [ assumption | exact SZQ | exact FAR3 | exact MI3 | exact BLK3'
                         | (unfold zu64; lia_nd0) | (unfold q; lia_nd0) | (unfold q; lia_nd10 BK)
                         | (unfold q; Z.div_mod_to_equations; lia_nd0) | (unfold q; lia)
                         | idtac ]
         end.
    intros m4 z10 z11 z12 MU4 WM4 MI4 BLK4.
    (* the opened invariant after the grant (m3, d2, c2, the grown arena) *)
    assert (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
    { apply (ll_arenaA _ _ LAWS m3 d2 (pws c2) LA LBL d1 p A (16 + 112)); try reflexivity. exact LR3. }
    assert (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
    { split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact CH3|]. split; [exact SCR3|].
      split; [exact HP3|]. split; [exact LR3g|]. split; [exact AEF3|]. split; [exact SO3|].
      split; [exact PAY3|]. split; [exact CFG3|].
      assert (EP2 : d_prog d2 = d_prog d) by exact KPg. assert (EC2 : d_cfg d2 = d_cfg d) by exact KCf.
      rewrite EBUF, EP2, EC2. unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
      split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
      split; [exact VH3|].
      split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
        all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                   | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                   | exact ACI_DSLC | exact ACI_ERRNO ].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
    (* the reads' premises at m3 (ArmReadA.rd_pre_ofA), then through the hooks' stores *)
    assert (PLP2 : 0 < zlength (d_prog d2)) by (change (d_prog d2) with (d_prog d1); rewrite KPg; exact PLP).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 AOK
                (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ MO3))) PLP2)
      as (WFC3 & PRE3 & PB3 & SHB3 & SZV3' & SZP3 & RVA3 & RPA3 & VIMA3 & PLP3).
    assert (BUFAP : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= A \/ A + (16 + 112) <= ab3_addr (ac_buf F)).
    { pose proof (wd_blk_apart_new (ac_L F) RNG2 (psa_m s2) m3 (ac_lb F) (LA ++ LBL) (ac_fk F) (ac_buf F) (p, A, 16 + 112)
                    HP3 INB) as X. exact X. }
    rewrite EBUF in BUFAP. unfold ab3_addr, ab3_size in BUFAP. cbn [fst snd] in BUFAP.
    assert (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F).
    { destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
        by (apply in_or_app; right; exact INF).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INQ INF'
                  ltac:(discriminate)) as [DJ|DJ]; cbn in DJ; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
    assert (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64) by (unfold q, SHB; lia).
    unfold VSIZE in *.
    assert (V4 : VAT psegs m4 (V_A F) c2).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold VSIZE. split; [unfold q; lia| exact I]. }
    assert (PB4 : u8ro psegs m4 (mv_prog c2) (to_bytes (d_prog d2))).
    { eapply u8ro_transport; [exact PB3| exact MU4|]. cbn [disjoint_from]. split; [| exact I].
      unfold to_bytes. rewrite length_map. change (d_prog d2) with (d_prog d1). change (mv_prog c2) with (mv_prog c).
      rewrite KPg, E1. unfold zlength in *. unfold q. lia_nd1 BUFAP. }
    assert (SZV4 : shz0 psegs m4 (V_A F) 648).
    { unfold shz0 in *. eapply wd_u8ro_shadow_keep2; [exact SZV3'| exact MU4| lia| | exact QBAND].
      rewrite repeat_length. apply wd_shadow_end_band; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP4 : shz psegs m4 (mv_prog c2) (mv_prog_len c2)).
    { destruct SZP3 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply wd_u8ro_shadow_keep2; [exact SZU0| exact MU4| unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia| | exact QBAND].
      unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
      pose proof (nshz_pos (mv_prog c2) (mv_prog_len c2) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia) ltac:(first [exact PLP3| lia])) as NP.
      pose proof (wd_shadow_end_band (mv_prog c2) (mv_prog_len c2) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia) ltac:(first [exact PLP3| lia])
                    ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia)) as SE. lia_nd. }
    (* ==== the five inlined choices and deflateInit2_'s call (A_wdwalkA.wd_choiceA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_choiceA with (v := c2) (q := q).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, _ => idtac
         | |- _ => first [ exact V4 | exact PB4 | exact MI4 | exact PRE3 | exact PLP3 | exact SZV4 | exact SZP4
                         | exact RVA | exact RPA3 | exact VIMA
                         | (rngk FPLE2; [ assumption])
                         | assumption | (unfold zu64; lia) | lia | idtac ]
         end.
    intros m5 MU5 WM5 MI5 V5 PB5 SZV5 SZP5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    cbn [fst snd].
    (* the model's five values = the machine's (wd_choices5A) *)
    rewrite ELV, EML, EST.
    match goal with |- context [ZArmsGen.wb_of ?b ?w] =>
      replace (ZArmsGen.wb_of b w) with (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) by (rewrite <- EWB; reflexivity)
    end.
    set (d5 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5
                 (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 9
                    (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 3
                       (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8
                          (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 11 d2)))))))))) in *.
    (* ==== deflateInit2_(q, level, 8, wb, ml, st, "1.3.1", 112) (A_d2wStmt.deflateInit2_stmtA) ==== *)
    assert (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] m3 m5).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU4]| eapply munch_weaken; [| exact MU5]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
    assert (FW35 : Forall (fun iv => AddrA.img_hi <= fst iv) [(q + 64, q + 88); (V_A F + 16, V_A F + 24)]).
    { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst]; unfold q in *; lia. }
    assert (FS35 : Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv)
                     [(q + 64, q + 88); (V_A F + 16, V_A F + 24)]).
    { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; unfold q, SHB in *; lia. }
    assert (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m5).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP3| exact MU35| exact WM35|].
      destruct VFK as (cf & INF & VSZ).
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range; right; left.
      - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
        split; [exact INQ|]. cbn. unfold q. lia.
      - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)).
        split; [apply in_or_app; right; exact INF|]. cbn. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (GS5 : glob_shzA m5) by (eapply wd_glob_keep; [exact MU35| exact WM35| exact FS35| exact GS3]).
    destruct (VERS m5 MI5 GS5) as (VB5 & VS5).
    assert (RT5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m5)
      by (eapply wd_rt_cells_keep; [exact MU35| exact WM35| exact FW35| exact RT3]).
    destruct K5 as (K5p & K5c & K5f & K5h & K5t & K5a & K5b & K5s & K5n & K5o & K5w & K5g & K5r & K5l & _).
    assert (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5).
    { pose proof (wd_aef_keep m3 m5 _ d1 MU35 WM35 FW35 AEF3) as X.
      unfold aef_cells in *. rewrite K5c, K5s, K5n. exact X. }
    assert (ST5 : stk psegs m5 (ac_lo F) (sp + -96)).
    { eapply stk_transport_disjoint; [exact ST3| exact MU35| exact WM35|]. cbn [disjoint_from].
      unfold q in *. repeat split; lia_nd. }
    assert (SZ5 : stk_shz0 psegs m5 (sp + -96) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_STACK_A).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_STACK_A in *. unfold ARM_STACK_A in SZ3.
      assert (S5 : shz0 psegs m5 (ac_sp F - 131072) 131072)
        by (eapply wd_shz0_keep; [exact MU35| exact FS35| lia_nd| lia_nd| lia_nd| exact SZ3]).
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072);
        first [exact S5 | lia_nd]. }
    assert (ZS5 : rw_cells psegs m5 q OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.fresh_zstreamA).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.fresh_zstreamA.
      eapply rw_cells_transport; [exact BLK4| exact MU5| exact WM5|].
      cbn [cells_size csize Nat.add disjoint_from]. unfold q in *. split; [lia| exact I]. }
    assert (SZQ5 : shz0 psegs m5 q 112)
      by (eapply wd_shz0_keep; [exact MU35| exact FS35| unfold q; lia_nd| lia_nd| unfold q; lia_nd| exact SZQ]).
    assert (RQS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) (Z.of_nat (nshz q 112))).
    { replace (Z.of_nat (nshz q 112)) with 14; [exact RQS|].
      unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold q; lia). change (2 ^ 3) with 8. unfold q in *.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia_nd). Z.div_mod_to_equations; lia_nd. }
    assert (RLV : -1 <= A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) <= 9).
    { unfold A_wdwalkA.wdA_lv. pose proof (Z.mod_pos_bound (u8_val c2 (to_bytes (d_prog d2))) 11 ltac:(lia)). lia. }
    assert (RWB : -16 <= A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) <= 32).
    { unfold A_wdwalkA.wdA_wb, A_wdsegA.wbA. cbv zeta.
      pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx c2) (to_bytes (d_prog d2))) 8 ltac:(lia)).
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
    assert (RML : 1 <= A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) <= 9).
    { unfold A_wdwalkA.wdA_ml.
      pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c2))) (to_bytes (d_prog d2))) 9
                    ltac:(lia)). lia. }
    assert (RST : 0 <= A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) <= 4).
    { unfold A_wdwalkA.wdA_st.
      pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c2))))
                                    (to_bytes (d_prog d2))) 5 ltac:(lia)). lia. }
    assert (LBR5 : lbl_relA (d_blocks d5) LBL).
    { rewrite K5b. change (d_blocks d2) with (d_blocks d1). rewrite KBl.
      pose proof LR as (HA0 & _ & _ & LBR0 & _). exact LBR0. }
    assert (AN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite K5n; exact KAn).
    pose proof (di_wf _ D5) as WF5'. pose proof (di_ids _ D5) as IDS5.
    (* ==== the invariant at deflateInit2_'s call (pc-inflate's A_wisiteA, replayed) ==== *)
    assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt LIB hp AI glob_shzA).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk.
      all: first [ exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                 | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG ]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
    (* the blocks before the grant: apart from the new block and from V's frame, inside the heap's bounds *)
    assert (OB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
              (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b)
              /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b)
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb.
      pose proof (wd_blk_apart_in2 _ _ _ _ (ac_lb F) (LA ++ LBL) (ac_fk F) b (p, A, 16 + 112) HP3 Hb) as D1.
      destruct VFK as (cf & INF & VSZ).
      assert (INb : In (to_ablock b) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
      { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
          [left; exact Hb| right; right; exact Hb]. }
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
        by (apply in_or_app; right; exact INF).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb) as (B0 & _ & BB).
      destruct b as [[pb0 Ab0] kb0].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ, B0, BB; unfold ab3_addr, ab3_size in D1 |- *; cbn [fst snd] in D1 |- *;
        unfold V_A, A_V_OFF, A_V_SIZE in VSZ |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0 |- *;
        clear - D1 DJ B0 BB VSZ; repeat split; lia. }
    assert (OUT35 : forall a, 0 <= a < 2^64 ->
              (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
               \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
              outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] a).
    { assert (OBL : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
      intros a Ha HA.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
        clear - O1 O2 Hr. repeat split; lia.
      - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
        clear - O1 O2 Hr. repeat split; lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. unfold q. clear - Hd BK VIM. repeat split; lia.
      - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
            [pose proof (OB b (OBL b (or_introl Hb))) as (_ & _ & O3 & O4)
            | pose proof (OB b (OBL b (or_intror Hb))) as (_ & _ & O3 & O4)]; clear - O3 O4 Hr; lia. }
        assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
        { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        cbn [outside]. unfold SHB in SB, QBAND. clear - SB QBAND VBAND. repeat split; lia. }
    (* the library before the grant, at its header map, carried to m5 *)
    pose proof LR3 as (HAo & LXo3).
    pose proof LXo3 as (_ & _ & LBRo & _ & _ & HL4 & _).
    assert (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
      by (eapply wd_libx_munch; [exact LXo3| exact MU35| exact WM35| exact OUT35]).
    (* the library at the grown list at m4 *)
    assert (LR4 : LIB m4 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
    { exists HAo. pose proof REPL as (_ & _ & _ & _ & _ & _ & TRA & _).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m4 d1 d2);
        [| reflexivity| reflexivity| reflexivity].
      eapply wd_libx_munch; [exact LXo3| exact MU4| exact WM4|].
      intros a Ha HA. pose proof (OUT35 a Ha HA) as (O1 & _ & _). split; [exact O1| exact I]. }
    assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m4).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP3| exact MU4| exact WM4|].
      constructor; [| constructor]. cbn [fst snd]. right; left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
      split; [exact INQ| cbn; unfold q; lia]. }
    (* m4: the hooks' stores lie in the new stream's payload (A_pendGA.minvc_close_callA_fpk) *)
    assert (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m4 c2 ((p, A, 16 + 112) :: LA) LBL errv).
    { eapply (MCC LIB F RNG2 RNG2 d2 d2 s2 s2 m3 m4 c2 ((p, A, 16 + 112) :: LA) LBL [] errv (sp + -96)
                (fun a => q + 64 <= a < q + 88)).
      - exact AOK.
      - exact MO3.
      - clear - SPLO ALS. lia.
      - clear - FSZ. lia.
      - fprf.
      - intros a Ha _ NX. split; [apply MU4; rewrite wa_unsigned by lia; cbn [outside]; split; [exact NX| exact I]| apply WM4].
      - intros a Xa. left. exists (p, A, 16 + 112). split.
        + unfold lib_arenaA. cbn [length]. replace (S (length LA) - 3)%nat with (S (length LA - 3)) by (clear - HL4; lia).
          cbn [firstn]. left. reflexivity.
        + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. unfold q in Xa. clear - Xa. lia.
      - exact HP4.
      - reflexivity.
      - eapply wd_aef_cells_munch; [exact AEF3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst]. unfold q.
        clear - BK. lia.
      - exact MI4.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP3| exact HP4| exact RT3].
      - eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4|]. cbn [disjoint_from]. unfold q.
        split; [clear - BK ALO AL; lia| exact I].
      - exact REL3.
      - exact WF3.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact LR4. }
    (* m5: the choices' store is V's pc word (minvo_closeWD) *)
    assert (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv).
    { pose proof MO4 as (_ & _ & _ & _ & SCR4 & _ & _ & _ & SO4 & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & _ & SZ04 & _).
      eapply (minvo_closeWD F RNG2 d2 d5 s2 m4 m5 [(V_A F + 16, V_A F + 24)] [] c2 (A_wdwalkA.wdA_v5 c2));
        [exact MO4| exact AOK| exact MU5| exact WM5| | intros iv []| exact MI5| | | | | exact V5| exact R5| exact W5
        | reflexivity| reflexivity| exact K5a| exact K5h| exact K5t| exact K5b| exact K5p| exact K5c| exact K5s
        | exact K5n].
      - constructor; [| apply warmA_nil]. right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
      - eapply stk_transport_disjoint; [exact STK4| exact MU5| exact WM5|]. cbn [disjoint_from].
        split; [clear - VT ALO; lia| exact I].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO4| exact MU5| exact WM5| |];
          cbn [disjoint_from]; repeat split; clear - VIM; lia.
      - unfold stk_shz0, shz0 in SZ04 |- *. unfold ARM_STACK_A in SZ04 |- *.
        eapply wd_u8ro_shadow_keep2; [exact SZ04| exact MU5| clear - ALS ALO AL; lia| | unfold SHB; clear - VBAND; lia].
        rewrite repeat_length. apply wd_shadow_end_band; clear - ALS ALO AL AAB AB47; lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
          [exact SCR4| exact K5t| exact MU5| exact WM5| | | | | ];
          try (cbn [disjoint_from]; split; [clear - VIM; lia| exact I]).
        intros b [<-|Hb]; cbn [disjoint_from]; split; try exact I.
        + unfold ab3_addr, ab3_size. cbn [fst snd]. clear - VQ. lia.
        + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & O2 & _). clear - O2. lia. }
    (* the same invariant at the library's header map before the grant (A_pendCloseA's input) *)
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
    assert (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d5 (pws (A_wdwalkA.wdA_v5 c2)) ((p, A, 16 + 112) :: LA) LBL HAo).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m5 d1 d5);
        [exact LXo5| rewrite K5h; reflexivity| rewrite K5t; reflexivity| rewrite K5b; reflexivity]. }
    assert (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5
                     (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv)
      by (eapply wd_minvo_swap; [exact MO5| exact LX5]).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_TICKS_MAX in RM2.
    assert (ESP : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; clear - SPLO ALS ALO AL FSZ AAB AB47; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply D2W with (L := ac_L F) (RNG := RNG2) (d := d5) (s := s2) (LB := ac_lb F ++ (p, A, 16 + 112) :: LA)
                      (LBL := LBL) (FK := ac_fk F) (m := m5) (lo := ac_lo F) (pv := q);
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_TICKS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A; rewrite ?ESP.
      (* the heap, the hooks' statics, the D-state *)
      - rewrite <- app_assoc. exact HP5.
      - exact RSV.
      - exact HOOK_CI.
      - exact LBR5.
      - exact AEF5.
      - exact (vw_sched32 _ WF5').
      - exact (proj1 (vw_alloc_n _ WF5')).
      - rewrite AN5. clear - RM2. lia.
      - exact (vw_cfg _ WF5').
      - exact IDS5.
      (* the machine, the stack *)
      - exact MI5.
      - exact RT5.
      - exact ST5.
      - exact ALO.
      - unfold HIGHMEM_LO. clear - AL ALO. lia.
      - clear - SPLO ALS. lia.
      - clear - TOP FSZ. lia.
      - clear - SP16. lia.
      - exact SZ5.
      - reflexivity.
      - vm_compute. reflexivity.
      - exact FRM0.
      (* the unwinder's traces *)
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.A_HOOK_MRA. exact HTR.
      - exact UZ1.
      - exact FTR.
      (* the version string *)
      - exact VB5.
      - exact VS5.
      (* the z_stream *)
      - exact ZS5.
      - unfold q. clear - B16. lia.
      - unfold q. clear - BK. lia.
      - exact SZQ5.
      - unfold amem_rng, q, SHB, HIGHMEM_LO. clear - BK BTOP AH. lia.
      - unfold q. clear - BK. lia.
      - left. unfold q. clear - BTOP ALO. lia.
      - exists (p, A, 16 + 112). split; [apply in_or_app; right; left; reflexivity| unfold ab3_addr, ab3_size, q; cbn; lia].
      (* the footprint *)
      - rngkx FPLE2 FSTK.
      - rngkx FPLE2 FSTKS.
      - rngkx FPLE2 FIMG.
      - rngkx FPLE2 FIMGS.
      - exact RQ.
      - exact RQS5.
      (* the four ints *)
      - clear - RLV. lia.
      - clear - RWB. lia.
      - clear - RML. lia.
      - clear - RST. lia. }
    exact (wd_afterA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP V pb Ab kb IB1 IB2 IB3 SF0 SF3 PLP ROOM FSZ OSL SP16 SPLO HNS RA2 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS AL AH FRB FSTKk d1 EG WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF ED1 PCFE VBAND j2 s2 RNG2 FPLE2 m3 p A LIVE HP3 SOE3 FRM3 FRW3 PR03 WR03 d5 R5 W5 D5 MF5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l ELV EML EST BK BN0 BTOP B16 INQ PLP2 VIMA3 PLP3 BUFAP VQ QBAND m5 MU35 WM35 HP5 RLV RWB RML RST AN5 IDS5 OB HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP).
  + (* ======== refused: return 0 (A_wdwalkA.wd_nullA) ======== *)
    destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
    cbv beta iota delta [negb].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_nullA RNG2 x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST3 | (exists j2; exact FRW3) | exact MI3
                         | (rngkx FPLE2 FSTKk)
                         | idtac ]
         end.
    all: try (clear - ALS SPLO; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta. cbn [snd].
    split; [exact FPLE2|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.wdA_postA.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m3, (set_pc c (u8_pc c)), 0, hv0.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    { exists LA, LBL, errv.
      split; [exact V3|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH3|]. split; [exact SCR3|].
      split; [exact HP3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
      split; [exact PAY3|]. split; [exact CFG3|].
      rewrite KPg, KCf, EBUF. unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
      split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
      split; [exact VH3|].
      split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
        all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                   | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                   | exact ACI_DSLC | exact ACI_ERRNO ].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
    split; [exact FRM3|]. split; [exact PR03|].
    split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|]. split; [exact WR03|].
    split; [reflexivity| intros _; reflexivity].
  Qed.

  Lemma wd_hitA :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (m : mem),
    forall (c : vmc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (hn sp : Z),
    forall (flo fhi : list cell),
    forall (hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (AOK : actx_siteA F),
    forall (WF : vm_wf d),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (SO : stdout_file m (psa_so s)),
    forall (pb : aptrA),
    forall (Ab kb : Z),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (FRM : rw_cells psegs m sp (flo ++ C8 hv0 :: fhi)),
    forall (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F),
    forall (OSL : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32),
    forall (SP16 : sp mod 16 = 0),
    forall (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp),
    forall (HNS : hn = 0 ∨ hn = sp + Z.of_nat (cells_size flo)),
    forall (RA2 : bv_unsigned x1 mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + 131072 <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (VIM : AddrA.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
    forall (FIMGS : ExecF.rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (FRB : 0 <= sp ∧ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64),
    forall (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F)),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d1 : DS),
    forall (EG : ArmKitM1A.hgetDA K_DEF d = (Some (slot, e), d1)),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c))),
    forall (WF1 : vm_wf d1),
    forall (KP1 : A_hsiteA.dkeepA d d1),
    forall (HG : e = nthN slot (d_h d) h_empty ∧ (slot < 16)%N ∧ h_kind e = K_DEF ∧ ∃ p : Z, H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = Some (K_DEF, p, h_n e) ∧ hp (h_p e) p ∧ 0 <= p < 2 ^ 64 ∧ p = ArmKitM1A.pword slot (mv_h c)),
    forall (VT : V_A F + 648 <= ATOP),
    forall (VIMA : AddrA.img_hi <= V_A F),
    forall (PLP' : 0 < mv_prog_len c),
    forall (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi))),
    forall (ALv : V_A F mod 8 = 0),
    forall (VPv : 0 < V_A F),
    forall (VBv : V_A F + VSIZE <= 2 ^ 64),
    forall (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c),
    forall (PCFEv : mv_pc c <= mv_frame_end c),
    forall (FEPLv : mv_frame_end c <= mv_prog_len c),
    forall (PPv : 0 < mv_prog c),
    forall (SEPv : mv_prog c + mv_prog_len c <= V_A F ∨ V_A F + VSIZE <= mv_prog c),
    forall (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = zlength (d_prog d)),
    forall (PBLO : mv_prog c + mv_prog_len c <= ATOP),
    forall (LOA : 140735332483072 <= sp + -96),
    forall (EBUF : ac_buf F = (pb, Ab, kb)),
    forall (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c)),
    forall (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))),
    forall (RSS : ExecF.rng RNG (shadow_of (sp + -88)) 1),
    forall (y11 y12 y13 y14 y15 y16 y17 : word),
    forall (m2 : mem),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c))),
    forall (ST2 : stk psegs m2 (ac_lo F) (sp + -96)),
    forall (NC2 : rw_cells psegs m2 (sp + -88) [C8 (H_hget.hget_n (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF) (wz 0))]),
    forall (ED1 : d1 = (u8DA d).2),
    forall (PCFE : d_pc d <= d_fe d),
    forall (DI1 : dinv d1),
    forall (MF1 : mfA 1 d d1),
    forall (MU02 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m2),
    forall (WM02 : wmono psegs m m2),
    forall (VBAND : V_A F + 648 <= 2147446784 ∨ 17594333495296 <= V_A F),
    forall (SZ0K : ∀ m' : mem, munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m' → stk_shz0 psegs m' (ac_sp F) ARM_STACK_A),
    forall (LAD : ∀ b : ablk3, In b LA → disjoint_from [(sp - 112, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)),
    forall (FR2 : ∀ nw : word, rw_cells psegs m2 (sp + -88) [C8 nw] → A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw),
    ExecF.evtF psegs RNG (λ ms' : machine_state, implMDA RNG (match h_p e with | Some (ZO_def z ds) => ret (Some (slot, h_n e, z, ds)) | _ => ret None end d1) s (λ (r : option ZArmsGen.defh * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), AFpZone.fpk (ac_L F) RNG RNG' ∧ A_wdsiteS.wdA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_HGET) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz hn) x9 (wz (H_hget.hget_p (H_hget.hget_res c (to_bytes (d_prog d)) K_DEF))) y11 y12 y13 y14 y15 y16 y17 (wz (V_A F)) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 x28 x29 x30 x31) FR (ret_pc (wz A_wdsegA.A_WD_RET_HGET)) fc None m2 (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_wdsiteA ()) [] "#PIEp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p'2p'3p'4p'5p'6g0000g001AS10g002Ig003TS11g004ZS12g005ZS13O3S14g006\S15g007dS16g008GS17g008eS18Q!s%1g009JS19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@g009oS1AQ16Q17Q!sP%BO1S1CO1S1DpB1000S1Eg00:QS1Fg00;ZS1Gg00<:S1HQ1HQ!u-$<ZS1IO2S1JQ!s-%KO1S1LQ1LQ1@Q1I!s%$Gg00=8S1MO1Q1GQ!s-%@!s%_g00><Q!v'$>hS1N!uz$!ur&O!t+$O2S1P!uV'=!s@%Qg00?Mp,2rcfSO2g00@aS1RQ12Q13fRO3g00AkfQfSfO!s3$C@!sS$p,2AIg00DZS1SfVO1fUg00EhS1TfSO1g00FlS1Ug00GIS1Vg00H^S1WQ1KQ!s4$I:Q1UQ1Kg00JMS1XfVO1!s8%fPfOO3O3O4g00K\fVO1O3fRO7g00LkS1Yp,9srep_defA!s2'infAp,5trepAp,4tfpAfS!ta$N>S1ZfRO1fQfPO9g00OKfTg00PcS1[fUO1O2Q11!w^%g00QhS1\f1g00RDS1]f\!sG%\g00STS1^Q1]f]!uW$T1S1_!s[%U8S1`!sl$!vU$[O4O2!vk$V@S1af]!sj&Q1^Q1af^O1Q!s`'WPS1b!s`,\!s`%Q1^f3f2!sk&XYf^f[g00YlS1cf_O1!wP$[9S1dg00[US1e!sw%Q!sr/^!tT+\3S1fg00]8S1gf]fW!w0$MfVg00^@S1hQ1Mg00^`S1ifTO1fU!wG+_dS1j!t$$^fXg00`>S1kg00`^S1l!sm&WQ!sh$Q1ifUO1fV!sc$1O1!tJ$afS1mfbO1O3!ux'^fYQ1kQ1lfX!sM+c5S1n!}+&o!s8%SS1pQ1mfcO1Q1n!zp$S1q!v=%j!v\%d0S1rfZ!sE$!~4$sO2Q1e!t9,!sg$e!sg&8!s%C>!{z%t!s,%uO1S1vO1S1wO1S1x!s<%yO1S1z!s2%{!wp$!s%$!t,5N!}4+|O1S1}O1S1~O1S20O1S21O1S22!s^$>O1S23O!s3%yO1S24O2S25O2f[!v$$dPS26!uj%f]!uU&!s3'^f\!vj&[!vj%O3!v>'Q1rg00djS27Q1?fY!t0&!~t+28!vK&g00eTS29fE!{>$fS!~@$Q!|xLO4S2:p,2hp!~t$p,9glob_shzAfifhfgfffefdfcfbfaO>!tl+Q1mfjO1Q1q!w|0g00ggS2;!tT$!x%&wO1S2<!v+$hlS2=fk!|a-2=flO1Q!wU%mfl!sA+mfm!uH$j;S2>fm!s>'2>fn!s>$kJS2?Q28!t1$N!s%'OO1S2@O1S2AO1S2BO1S2CO2S2D!vx1kgS2Efo!u74!z2$p!s=&g00m6S2FQ1Sfp!wh%!sK$!zMG!y^+8!tl-!yY$G!sp$1S2H!s/%!s$;S2IQ1cfq!|s&nIS2J!|%'cfr!u{$ndS2KO2Q2>fr!sN%106Q1S!s4$!s6%1KS2LfrQ2=fsO1Q1pQ!uG%sO1O1!s<&O2O3Q2Lfsg012MS2MQ2=f!|X%2N!sY$M!s\&!s;$O1Q2N!sZ't!v-$zO1S2O!sQ$IQ2O!sC'u!s`$!w[$P!sn'IO1Q2P!sH'vQ1cfwO1Q2K!s7%wQ2MQ1cf!}i$Q1kg013_S2Q!s:&Q2KO2O1!sR%xQ2Efy!y}&v!s<'y!t5$Ef!~G$!sA$t!#4p'!x%M!s%AN!s%:!sA>!s%5!~%&RO1S2SO1S2TO!xv8U!s1,V!sH7!s$IS2WQ!}O+O2S2X!|^$!}a08!s%g!uh=2UO1S2Y!tzE!s$B2S2ZQ!{t&efs!#3S&fs!#6M$!#:y%r!#:y+pO1fq!#:y+Q!#3@$23O2S2[O2O2Q2Lf}Q2=f~!|2$ft!s2&O2O3g014lS2\g015JS2]Q13O1Q14Q1jQ1HQ1AQ1HQ2\Q!s@&O2S2^O1S2_Q14O2S2`g016ZS2ag017nS2bp+01A!}S$8oS2cQ!sP$g019OS2dQ2^Q2c!sv-f2f1O4O2f0O4!t[$:!#>c%p,2hpQ1ap+01DO1Q1]!s0&f1g01;:S2ef~g01<DS2f!uC&7Q!#DN'!uP%=M!s[$f3O2!vp$j!tE+5g01>`S2g!s8+6g01?lS2h!#@6'p+01EO4g01A2S2i!uv%4O3Q2Jg01BAS2jf!#F1$<O1S2k!t3+1Ig01B]S2lQ13f5O2Q2b!t^$CkS2m!#H7%!sQ&!v~$1H!s;%O2S2n!s-&oO1S2pg01DES2qp+01Cg01ESS2r!#B'-p+01FO4O1!t2$Q2dQ2o!w%$n!t3$c!t<'bf0O4S2sg01FZS2tQ13f6O2O4!#4Z$J!w6$g01GeS2u!sC&f0!uI%!zK+0O2S2vQ1df0Q!yq%S2w!#>1%0g01I0S2xf7g01JCS2y!u'$!#>9&O2O2i201ppB0120!s7%!#;p'1cp+01H!}`3N!s2-OO1S2zO1S2{O1S2|!|A,S2}O2!~]/!~Z$I!s{&I!s8%dQ1eg01KKS2~!xH%!#Fy,kQ1lp+01@O1O1Q1oO2!|{/!s@$!|~,}O1f~!|~-!#>t+!t>$L!sh+eO3!tF%!s@&M!tA/!s8$NO1g01LZS3!w1$[!st,kg01McS31Q1CQ!xa5MO4!vw$1Q!uD%J!#8S%g01NCp+01K!t$$OLS32!s5&!tI%!s5%L!s_+L!v<0P\S33!ty,26!t|&!s;%N!s\+N!s\%!u:$S!uL4SO1Q!uG$!s]+!xX,g01QgS34g01S9S35p+01TO1!t|$TIS36Q!s:-!xD3!v9$!s{%PO1!~|&U!uq%!sB$!tl%QO1!#K<4!s{%!{U%!uK/R!uK+R!t?5\Q2WQ1^!u<$g01U[S37Q21O1S38!#If'K!u%&YO1!}#$J!}0'1Q1IfnfmO4fl!#3?$L!sN$!tH&U!tH+!u9%!sD%ZQ2M!sG&V!zL%kQ2Q!s8,!sY&V!xm%!s]+[Q2M!tx&RQ37!|F,2@O1S39O1S3:!|;$3;!yN$1n!#=:$3!#Te9Eg01V9S3<Q1gf0O2g01W<S3=Q1gf1!xW&fO1Q2ep+01aQ2f!s-$!te$4g01XCS3>Q1gf2Q2=p+01gO1!to&]Q!v\$4Q1fQ1gf3!s=&^Q3;O2!|v+g01YDS3?Q!#5T$c!{l6f!#5O'g01ZPS3@Q1?Q1eO2S3AO2!yk$[6S3BQ!{7$3O!#:u$4fVg01[VS3C!y;$4g01\3!tr&O3!|W']D!t;0h!uM$^KS3!s>4!v<$_RS3EfX!tC$`]S3F!w%'p+01jfY!ts$aoS3GQ1hQ2n!#7C+1p!uW%!#@312RO1S3!#Go'S3IO!}s$cO4!sh4!}1'mO1Q!#Pz$!s80n!#Hm$3J!w=$3BQ2nO1S3KO3O!u:$if8!tm$c2S3LQ1g!u%%9O3!~a,!st%oO1Q2}O2!#B/J!#CZ?2!#F4WN!s%Rx!tP>!s$H!uq,!~Q%EQ!x1;gQ!wj'g!wj=21!wj3!s8$!wb'!wZ+mf0!wZ$d5S3M!}+&mp+02!{>%eES3NO4!#a4$i212m'pB1121Q1Kg01fZS3OQ1Kf0p+01l!sp$g1S3P!u09i!u0+i!u0>3!u043!u03Q34f!uE$6f1O1O3!tn'21b!tm$2Q1@!~V&>!~V&i!~V1f0O1Q!}i-g01h<p+01fp+01bp+0!#8F$`p+01_p+0!#3[%p+01\p+01[p+01Zp!{%$?f1O=!tR'32nw!tS$3!#D<1aQ!#D7,bQ!#D2021O4Q!#D,0Q2jfbQ!#Cx/Q!#Cs$a!#Cs%Q!#Cn12p!#4u%o!#4u422!#4u'S3Q!#CI3sQ!#C4$b!#C42Q!#C/$b!#C/,!#Bk'Q2xfcQ!#Ba$!zw%!#Ba%!#B\-g01iSS3R!~O%23g01jVS3Sg01k]S3T!#Iw+!s%%2\!#Er$3Ug01loS3VO2S3Wg01nAS3XO2S3YO1S3Z!#J:$3[p+024!si$3g01oaQ15!uo+Q3ZO5S3\!u<&cO!s;%\f0g020hS3]!sT2g0220S3^Q3YO1O6S3_Q3_Q!sM4Q2dQ3YQ2cQ3WQ3X!s/$UQ3V!#K>%1Ifg!vo&fO2S3`O4f1O4f0!vz$6Q3_i242z0i252bsi261zi272dsi282stn01124000410125!s'$20126127!s-&8!sj$91xn10112900021!s\%fbO1!x_$!vx%g022RO1!vL&!v<%0Q3SQ2Jg023[S3b!#^/%Sp+02!#9A$28f1O4g024mS3c!sF%!#]{:!s\$p+027p+025!xS$!y$$p+02!~w$np+01mp+0!#F~$kp+0!#8L$!|{$ep+01dp+0!#5X$!}2Bf3f2f1f0OOO2i2:4ms'0!z,$:i2;4RNG'!s4$;i2<2s!s2%<i2=1r!s1$=f0O6i2>3m!sB&>g026DS3dg027ES3eQ3@Q1?g028FO2S3f!s6%!#3K%j!#?:$2!sK+9`S3!{=$4O1!s=-:oO2S3h!uT2!sE%p+01kO2S3i!u_$!sZ+<<S3jQ3QO1O2fFfEfDfCfBfAf@!tQ'c!t7+p!#4C:!st+=HS3!t4$!w8$Yp+01Xp+01Wp+01Vp+01Up+01Tp+01SOOp+01Rg02>TS3mQ3fO1S3!w|$QQ3^Q1@O1S3of?g02?YS3pQ1gO1O7O4f[!#58-c!#58-d!#5823!#587e!#587d!#58A22!#5855!#QX<!#55&e!#559e!#55:f!#55$22!#55:!u=&f!u=8e!u=C3!u=66!#7O,q!u@63`!u98f!u9;g!u9&3!u99Q!#7A'7Q3SQ3TQ!#6Q$8!#6Q$Q!#6;'g!#6;+Q!#5m[k!wO&jO2S3r!#5m3!#5PI!#5K5f!#4f$6Q!#590Q!#540=!sL%<f1O4Q!#5/F=p+02;p!#59/!wl$4!y+$p+02!sx$0p!#5H%!#54$jp+01!~?$!~c$!#5CF!#5/-!#5#$!#4w$!#4q$!#4l+!#4e$Q3dQ3eQ!#4N1n!#4N/Q!#4I$8!#4I$h!ta2!#4<+o!#3W$!#5Q%Q3jQ3qO1O2fJfIfHfG!#4<$!#44/8!#44&!#7Y7Q!#3|$!#Ac6!#48,!#3|$VQ!#3o$UQ3ofCQ!#3b-0Q2jfh!|g8h!|gC6!|g69!~~Ei!~~:i!|k;j!|k&6!|k:!u-2i!u-C7!u-6:!~o-s!~o7r!u&8j!u&;k!u&&7!u&7!~m,;!~m0<!~m3k!~mgo!w>&nO2S3t!~mnj!~G%:!~mAA!sL%@!~mL!s'$?p!~w0!~r$8!xs$p!#A7&!~|$!#A<'!#A77!#3%A!~mf22!~m7<!~m-!ta-!~m+23!#Na%!~m-s!~m$NfMfLfK!~u%!~m0<!~m'!#5?7!~m&!#MfA!~m%Z!~m&YQ3ofG!~m2!|X/k!|XC:!|X6=!~`Em!~`:m!|\;n!|\&:!|\8!tl;;!tl6>O4S3u!~I+v!~I7t!tk8n!tk;o!tk&;!tk5!~G,?!~G0@!~G3o!~Gg!v}'rO2!~Dnn!}v%>!~DAE!sL%D!~DLEp+02Cp!~N0!~I$<!xW$p!#>L&!~S$!#>Q+!#>L6!~XB!~Dg6!~D7@!~D,!ta/!~D,7O2S3w!tl$!~G-v!~G$RfQfPfO!~O%!~G0@!~G'!#4q7!~G&!#O7A!~G%^!~G&]Q3ofK!~G3!|>4=!|>6@!~+Ep!~+:p!|?;q!|?&=!|?/!t[3>!t[6A!#uuG1O4!th&q!th:qO2f1O!#uh01O2S3xQ1df1Q2[O2S3yO2S3z!u/&1Q2xfr!u/&>!u/,!~@,C!~@0D!~@3s!~@gw!uO&v!~@pr!}r%B!~@AI!sL%H!~@LIp+02Gp!~J0!{}$@!vb$p!#=w&!~O$!#=|+!#=w5!~TC!~@g:!~@7D!~@-!ta-!~@,;O2S3{!tl$!~@,!{#%?!{#6B!{#+!~b$VfUfTfS!~j%!~b0D!~b'!#577!~b&!#LjA!~b%b!~b&aQ3ofO!#>'4!}#+@!t~6C!}#H3!}#+s!}#:tO2f4!}#24O2S3|Q1df4!$#i%!|y&4Q2xfu!|y&A!|y-!sz1uO2!$&p$!sz-5O2S3}Q1df5!sz15Q2xfv!sz&B!sz'!}s,G!}s0H!}s3wO2S3~!}ve{!vF&z!}vpv!}P%F!}vAM!sL%L!}vLMp+02Kp!~$0!}{$D!vc$p!#=Q&!~,$!#=V+!#=Q6!~2B!}vg>!}v7H!}v-!ta-!}v,?O2S40!tl$!}v3!$'352F!}v1ZfYfXfW!}~%!}v0H!}v&!#4m8!}v&!#KsA!}v%f!}v&eQ3ofS!}v1!{u%3~f7!{n28O2S41Q1df8!{n18Q2xfy!{n&E!{n+!sb/9O2S42Q1df9!sb19Q2xfz!sb&F!sb%!|P,K!|P0L!|P3{!#;Eep+01@!|P&~O2S43!|Snz!|,%J!|SAQ!sL%P!|SLQp+02Op!|]0!|X$H!vd$p!#;d&!|b$!#;i+!#;d6!|gB!|SgB!|S7L!|S-!ta-!|S,CO2S4!~7$9!|S3G!|S6J!|S1^f]f\f[!|[%!|S0L!|S'!#3J7!|S%!#J&B!|S%j!|S&iQ3ofW!#^?2!{`';O2S45Q1df;!{`1<Q2xf}!{`&I!{`%g02@aS46!#</+J!ub6M!#</,p!#{t%[!w3&F!#{t0Q3?f0Q!$-l$!#{|-i2?1o!w{$?fV!#<u>=!#<u'}!#<u$S47f9O6!tE&Z!tE&E!tE4Q47!tF6g02A=S48!uW$!tD=>O4Q43!t=%9Q2p!~p,P!~p0Q!~p2p!$DL$!~shE!un%p+01D!#<Hnp!$>G$p+02O!~vAV!sL%U!~vLVp+02Tp+02R!vJ$p+02Lp!#3,/Jp!#<i&Hp!#3$/!#<i6!#37<!~vgG!~v7Q!~v-!ta-!~v,HO2S4!tS$>!~v+f0!~S$cfbfaf`f_f^f]!~S0Q!~S'!#5O7!~S&!#?6A!~S%o!~S&nQ3of\!~S/!|\%g02A[!}a,N!#36$4Q1jg02BfS4;Q31!#vi&!#vg2NO4O2g02CES4<Q!s%Og02CdS4!$iS$4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO3Q48!tz,!#xp'!|t$!u23OO4S4M!#xv+S4N!sa+3O!#yS'0!s^3PO4S4OO3S4Pi2@1e!ve$@!tG-g02DCS4Q!s6/_S4R!~J%1Q!tC/!t@+4Pi2A1h!ss$Ag02E?!sA,!s`6g02EZS4!$a7$O1Q2JQ2XQ2ZO2S4Tg02FgS4Ug02GRS4V!sh&BO1!x9/4OO2S4WO2Q1dg02GjS4X!sM'1kQ4WO1S4Y!xM$HHS4ZQ4;Q1IQ4VQ1k!sY%Hm!t$-!sc+g02IOS4[Q2\!sY&1IQ4RQ4X!s_$If!$%{$9g02J4!sZ$!sb0JQS4\!sY$!s;'O2O<Q4WQ4YQ!s@&YO2S4]O<g02JkS4^Q1jQ4;!sJ$L!$Fz'4YQ1sO3S4_Q!u3+!sN$!uV%!sK$O1!s^$;g02KR!s^&1kf!$E=$!}[$!st$4;f1!$9t$2Ko!s1$2O3i2B1y!uA$B!uG%S4`!tu']Q4LQ1s!t~&1sO2S4aO!#xZ$4_Q4^Q2jp+01C!#sy$1d!ud&C!$9G%S4bQ4Z!#8%$Q2j!vZ$dg02LRS4c!s_%!sW,!vM/CO1O2Q2k!tK$aO<fIO4Q4bg02M2S4dQ!$MV92R!$MV$S4eO1!#>F$!xr$eO1!xo$MWS4fp!$P4$!sE&!t>%!$PD$!t#%!#3&9TO4S4gO2S4h!t&0h!sa'1lp!#@u%!sE-!s;-!sL'!$Q3'2M!#=N'p+02K!#O9%!$Q9$S4i!t50i!u9&N:S4jQ28Q!#C/$k!$Q@%28O2S4l!sW&2C!wT%1eQ2DO2!$;o$!$yG%4m!sK'!sY$ng02NbS4og02O>S4p!t&%f1O3pB0000i2C2Ha!y1$CS4qQ4nQ4o!si'!t'/!sF$rg02ObS4s!$@c%[O!$h|&!u@%!s;'!s8,qO2S4t!s4'r!sI&]!s^&!u31Q4s!xT$!$@<%\Q1e!xd%!st+!z3$u!st+!x#$!s<$!so3j!$_3'4vQ!vW,3!vW,[!vW3w!ur&!vB&3!vB,!v<'x!v<1[!v<3yQ4sQ!#JA$_!v71!s;+O2Q!v+/!s>%a!v+;Q27!#=5%RO2S4z!xC$!sd&4zO2Q4n!sr-!sR'TO2!sO$!su5!#=L$!t=$o!vs,!s;'!s8,oO2S4{!w{-!sI$c!s^&S4|!t%1g02PSS4}!sN&b!sN&g02Q4S4~!#4`&oQ1eO3S50O1S51!s<'!t%,^g02QMS52Q1og02QjS53!tI2O2Q4|O2!$Ew&g02RGS54!sL2!$Z]&oO2S55!#JR'!u@,d!u@'56!sT%56!t,&!s~,nS57!sU2!s~$!u<$2S58!s~$!s7%!s~'e!s~+9!vk%59!sT$!s~-SUS5:!sU2Q5!#wq&!ug+fO!$\},!sc+T;S5;!sH3!sc+!tU+g!sc+!s5'!sj/aS5<g02U=S5=!sW2S5>eQ5>Q4}!yd,Z!yd&Q!x7+28!x7&?O1S5@!s<'!sW'[O2S5AQ1^Q52Q28Q53Q5A!zO&Q1r!s3,!tc'Q54!s;'Q4l!wu0!s{+\O2S5B!#5'$5!#5U%5C!{M0Q57Q!sI&Q1d!tt&2S5D!wo&28!sx0]O2S5E!sx&F!wu&F!wu0Q5:Q!sI&Q5?!wi,!sj+^O2S5GQ!${@'!s]';Q!s<'!s]+!tI/_O2S5H!sG&H!s],<Q5=Q!s?&S5IeQ5I!wQ$Ep+02n!#3X&!|_,q!wN&JO1S5K!wN'!sT$o!|_$Q52Q1q!u%$!s<,!%%%%r!s:4!wV/!sB1!|_'qO2S5L!wh1Ep+030!sO&S5M!wb&M!#5$/Q57!sP2!sy$q!wi&N!|Z'q!sy,1!sy+O!wc&O!wc4!sP1Q5J!wj-!sA$2O!$|<,!wd,!sC2!s^+!tK+3!sA'!s5+!wl2!sM1S5PeQ5PQ4}p+02j!#:^$!wn,s!wn&QO1S5!#CG%p+02k!wi'sQ53!s7&s!wd&!s5/!w_-!s=,!wZ'sO2S5S!wZ/p+02l!s?&T!wU&!#;l0Q57!sK,!so$s!wP&U!wP's!so&m!so&V!wK&V!wK3!sK,Q5Q!wF+!zp$!t,&!wA/!s>-!sT+!t7%o!t7&W!z7%!w50!sF/XeQ5XQ4}!#?0$3:!x3+!{g'!s>%;!{g2!s<-!{g+!s:1S5Y!{j1!sE1Q!{_2!sD%<!sc+ZO2S5[!w3$Z!{b4!sS1Q!{W2!sD%=!sq+\!w2&\!{W4!sP1!{W0!sA%>!{W9!sC2!{W/!sA%?!s^+!s5'!{W2!sM1S5]eQ5]p-0!sl$!s%8hg02VHS5^g02W4S5_g02W`S5`Q1Ig02XIS5aQ1IQ4CO2S5bQ!s?'Y2S5c!s1&[Q1IQ37!$ij$2S5dQ!sZ&BO2S5!|c$f!s9'=O2S5gO3O3g02Z<S5hO2Q3BQ5^!#M7$G!s0$g02ZhS5i!vT$!s+3g02[FS5jQ1If6O2S5kf8g02[dS5lQ1IO1O4S5mf8Q!sI%5O2S5nO4f2!sk'!sL%f8!s6'!sM$7O2S5of8Q!sk-pO4S5qO4f1!tT1!sW$3O2S5r!sl,!s|88O2S5s!s|1tO4S5uO4!sQ24O2S5v!sQ1wO4O4g02\BS5x!s<$g02\`S5yg02]DS5z!s;']oS5{g02^NS5|Q5|g02^nS5}Q5yQ!sL&Q5{Q!sB$Q5}g02_NS5~!sB:`2S60!sB;VS61!wM%aAS62!y]$qO2S63g02adS64Q!s<&eO2S65!u8$bKS66O7O6S67Q3^Q5|O1Q!t29Q!t,'bkS68Q1IQ2@O2S69Q64g02cNS6:!sG%d1S6;Q1IQ63Q!sP%1NQ39O1S6<O2S6=O3S6>!sA'!s9$?O3O4Q!tY$8!tV+!vB9!tm@Q65g02dTS6@!t-'}O2S6A!t+&!t&a!sw%9O2S6Bg02e;S6C!vs'sO2S6D!t5n!%=r%2S6EQ64Q!t&j!t{$2WO2S6FQ6@Q!wz$!wl,1:O1S6GO2S6H!sS&38O2S6I!wg+S6J!tQBg02ebS6K!x+W!tb$H!t9+Lg02fFS6M!s[7f:O6S6NO7S6O!v4gIO2S6PQ!yQ+3!xX$Q!t[+R!t3a?!x5$5!su+S!sua:!s+-HQ6AO3S6T!zL'oO2S6UO3Q6@g02fjS6V!sO$9Q63O3S6W!tT+X!~UHQ6BQ6CQ6E!}\+!s$3g02g!wl-!}+$Yg02gof0f2Q4\g02haS6Zg02iAS6!%+#%!s6%af0f2O2Q6[O3dg02jM!u<$ef1O3O4S6\i2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x1pB012Gi2H4__x!#m'$Hi2I4__x3!s4$Ii2J4__x!#jH$Ji2K4__x5!s4$Ki2L4__x!#mG$Li2M4__x7!s4$Mi2N4__x8!s4$Ni2O4__p!t>%O!#=p>5Jg02jlS6]!#>`$S6^!#?5$f4!#BQ'f!}$$_f6!#B1,!$1c$2!#DD%!sW's!%'`$2WQ1^f!$BY&S6`!#x9+7O2S6af=O2S6b!sR$If<O2S6c!sl&<!#H-$6d!sW$^Q1^f:!sH%!#U[$Q1pf;!#9@%fO2S6gQ1df9f:!#Wm0!s+P12G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Of0!tn%p+037!%3p136!#ac-34O1p+035!%=v-[O2!#Cn+A!#C6'c!s5+r!sB4!#c#%36!#c<$!sD'!tO+!#d=;3?O4S6hO2S6iO1S6j!#dw$21O1f6fYf]f^p!$\k%!#r/$?p!$%X&MOBi2P7__arith!{2$PQ!#ga&20O1!tGA>O4S6kO2O1O2ei2Q3H29!sk$Qi2R3H28!s3$Ri2S3H27!s3$Si2T3H26!s3$Ti2U3H25!s3$Ui2V3H24!s3$Vi2W3H23!s3$Wi2X3H22!s3$Xi2Y3H21!s3$Yi2Z3H20!s3$Zi2[3H1!tP%[i2\3H1!tP%\i2]3H1!tP%]i2^3H1!tP%^i2_3H1!tP%_i2`3H1!tP%`i2a3H1!tP%ai2b3H1!tP%bi2c3H1!tP%ci2d3H1!tP%di2e2H!tO%ei2f2H!tN%fi2g2H!tM%gi2h2H!tL%hi2i2H!tK%ii2j2H!tJ%ji2k2H!tI%ki2l2H!tH%li2m2H!tG%mi2n2H!tF%ni2o7__sat4!t?%oi2p!s7&!t\%pi2q!s7%5!sY%qi2r!s7&!sv%ri2s!s7&!t;%si2t!s7&!tX%ti2u!s7&!tu%ui2v!s7&!u:%vi2w!s7&!uW%wi2x5cstr!sh%xi2y!s5$!t0%yi2z!s5$!tP%zi2{!s5$!tp%{i2|4cstr!s4$|i2}4SLT!sB%}i2~3HL!s3%~O4i301HpB2130O5Q4Ng02kIS6l!#wT0!#u|-O6p+01@fKO6!#wA,!s:$Q4MO3g02lV!$#O+4LAWSp!#zk%2PQ1Zp!$=P,p!$#@%1Ap+01jf0O;!$yW$mkS6m!#[2&l!$&{+S6n!$Z^'3VQ3V!s/$XQ3X!sS$A!||&!$'U&CO2S6oQ2dQ13g02nDS6p!#s:%2S6qO!#9R$7O!#9h$6O!$Br$Q!tI+6ng02oFS6r!tA1g030GS6sQ6s!tF/!t9,31g!t6,t!t6&8!t63!t3'Q!%\M'!u73BO2S6uQ3^!wD%!#9[&2J!$[i-!$;{$6u!$QR$wO2i312pvpB0131!uH632iS6v!$^C%G!#>F$!s-+!uD-u!uD+!$%\&S6w!uB&5!u:$!s}14lS6x!s}O5n!s}'y!s}/!s$,!u10!xv+!v3$z!xvODO2S6{Q!x`GzQ!x[3Q!xV5{Q!xCDz!xC46o!x6Io!x6+!x09zQ!x'GoQ!wr<zQ!wmGoQ!w\9!$5e+S!$5e/T!$5e+6{!$5[gH!$5[+G!$5[rC!#40$R!$5[@Y!sL%X!$5[KYp+02Wp+02U!v@$p!$Ab&P!#5Z'M!#5P/!$Aq$!$Al6!$5jA!$5[fJ!$5[6TO!$5[+!ta-!$5[+K!$4|$A!s8%fBO2!%h9-f`!$5S/!st$p!$7z:!$5S%!$MrAO!v`$2!$5S$21Q3of_!$A$1!#3'4DO2!#3$NFO2!~}>!t&2E!t&QHO2S6|!t,8!~f'!snHGO2S6}!sn8!tp3FO2S6~!ts$!#3q+!~`,~!#5;F|!#5;D~!#5;4}!#5;H}!#5;A~!#5;G}!#5;<~!#5;G}!#5;CW!#5;/X!#5;,|!#5;gL!#5;+K!#5;rG!#4m$V!#5;@]!sL%\!#5;K]p+02!v,$!#5E+!sp$!$D++Qp!#5J&!}r$!$D+6!#5OF!#5;fN!#5;6X!#5;,!ta-!#5;+O!#4d$E!#5;%FO2fj!%vV-!#5;/X!#5;&!#7_7!#5;%!$RZA!#5;$6!#5;%5Q3ofc!$Ch01000!$zm0!~s&!#4:NJO2S70!#3J7S71!}h&71!t43IO2S72!#3V:72!#3VE!tQ+KO2!#3`C72!#3`370!#3`G70!#3`@72!#3`F70!#3`;72!#3`F70!#3`9f2fMO1!wtJL!#:49!seJMO2S73!sh6!#55+\!#55/]!#55+73!#55gQ!#55+P!#55rL!#4g$[!#55@!%K^%a!#55Kbp+02`p+02^!v@$p+02Xp!#5D/Vp!#Ch&Tp!#5?/!#Ch6!#5N<!#55fS!#556]!#55,!ta-!#55+T!#4^$J!#55%KO2fofnfmflfkfjfi!#55/]!#55&!#7^7!#55%!#F,A!#55$;!#55%:Q3ofh!#CJ1!{4CO!{s2!sTAPO2!#Pv$Q6pf2!#T9$!sb'!{e,`!{e0a!{e,!sn+QO!$ZphU!{o,TO2S74!{rqP!{L%_!{rA!%F,%e!{rLfp+02dp!{|0!{w$!#>B+Zp!|%'!|3$!{w$!t;$!#>G6!|-=!{rgW!{r7a!{r-!ta-!{r,X!{C%N!{r&OO2fsfrfqfp!{z%!{r0a!{r'!~>8!{r&!#@dA!{r%?!{r&>Q3ofl!{r3!{;9R!{;/4!{;'g0370g037KS75!#hA+!s-'!$op+!%:c%0O2S76!$0M$76Q2!$z&&!sK't!sK+7!$5O$77!$gd%!wa&@S78!$P%2bO4S79O3!$YnGdO4S7:O3Q78f1O1S7;!#n1,9!#=t&!soFcO4S7<O3Q!sh1Q!u~-78Q7<!#>q&g037l!sA09!v^$8N!u@-!wd$O4p+01SfBO6Q78p!%xI%!vk4!~-+=!vn&=!vn474!vd&!$~T'!#4,'e!#4,/f!#4,5V!#4,iZ!#4,+Y!#<vrU!#3\$d!#4&@k!sL%j!#4&Kkp+02ip+02!vJ%p+02ap!#49/_p!#=<&]p!#44/!#=<6!#4C<!#4&f\!#4&6f!#4&,!ta-!#4&+]!#3S$S!#4&%TO2fxfwfvfuftfsfr!#4&/f!#4&&!#6S7!#4&%!#?YA!#4&$D!#4&%CQ3ofq!$sD9!{G,VO2S7>!{G&>!#378p+01WO2S7?!{T&?!{T'46!#4w4XO2!s;'!xo$f0fX!wB&?fO!#5:+:f6O2O2S7@f5O6!#IX%@fWO2g039U!#m~1Q6pf;f7O2fXf0O6i323HPPpB213!$D8%fWO!&+%$j!$E4%a!#K-+!s6'!x=$`!$]O+_!#z:$!$~Y-j!}n0k!}n6[!}nj_!v|,^!}nsZ!}H%i!}n@30!sL%o!}nK30p+02!yu$!v]$jp!#?-&!}},dp+02!{:$!~&$!}x,\p!#?=9!~/8!}nga!}n7k!}n-!ta-!}n,b!}?%!$}t%fYO2f}f|f{fzfyfxfw!}n0k!}n'!#4?7!}n&!#AZA!}n%I!}n&HQ3ofv!#Uu/+02!{,-b!{=$g03:j!ww$p!#6N&^!u^0lO1O2S7A!ua&!w:Gp!#6C9!#3y+b!um&l!yO%c!&/J$2lO1Q!$oK+4TQ!$lZ'!$h><kO4S7BO2S7C!$l}-1kQ7CO1S7DQ1sO3S7E!$m,@`Q7CQ7D!$j|%7DO2!$lB&aO<fLO4S7FQ7E!$l:+^!$l:1^O!$l:%7G!$l:4Q!$l5$^!sR-!$l5-^!yb$!$l5,dO4S7HQ7GQ!$l3=m!$l3%7IO1S7!$Mh'kQ7I!s>%KQ!$l4$`O!$l40`!sE%L!$kT+fO1O1S7M!sj,!s>-O2S7N!$kZ2g!$kZ/e!x6%fO3S7OO3O1S7PO1S7Q!tc-P!sp%R!$mU?31O4S7SO2S7TO1S7U!sg-T!sg%VQ4kQ4mQ4qQ4rQ!$j`&36O!$Mh%7W!sZ'!s>'!$gR1!s>%8!sV&O!$4i/S7X!$j[%!$T^%7Y!s_%!w7%2Q!$jS'5W!s`3ZQ4vQ4wQ4xQ!$i8,!$S_'S7[!#;S&!s>'!$i;6!$R;'!t,3\!$i>/mO2S7]!$]x$7^!#Du&]!$iA:oO2S7_!$iD5S7`!$iG'!tI%!sQ$a!sj'!s>'O2Q!$i?3!$Rf$!sV$b!s|3cQ!$i=&!$Sl$!sL$dQ!$h}0!sg%!$;0$o!$f2'!s}+O2Q7b!$;>+S7eQ!$hq&!tI-fQ!$hi6!$Sh$!sG$gO2S7hQ1dQ7g!$hl/S7iQ!$hj&!sV-jQ!$hb63@!sG+k!#@u%k!$VU/S7lQ!$h`&!sS-m!$hc4!$9O$!sD$n!$V^,S7oQ!$hd&!sI-p!$hg43B!sD+q!s8,!sn,r!$Vj&!sS2seS7tQ7s!$hf-35O!$hf$S7uQ!$hS336O2S7v!$hS/7v!$hS,!s3+!tL,wQ54!s>'S7x!$hY:37O2S7y!sM&z!#DA%z!zb0S7{Q57Q!sL+|Q!$hT93!sE$}!sM&~!wg&~!wg180Q5:Q!sL'81!$hZ739O2S8!v1&83!wf/84Q5;Q!sB+5!$hc73:O2S86!sJ&7Q86!sf,8!w^&!sE+9eS8:Q89!$hl'3I!#34&8;Q!$hY03JO!$hY5!s<%!$hY0!s:-!tJ,<!$h\'!sE+S8=Q!$hT7K!sG+>!w]%8>!#4A/S8?!$hW+!sS,@Q!$hO7L!sG+A!w^%8A!w^2B!$hR+!sS,C!$hU5M!sD+D!w_0E!$h[+!sI,F!$h^5N!sD+G!s8,!sn,H!$hd/!sS,IeS8JQ8I!$hg$3E!#8j$8KQ!$hT,3F!$hT13F!$gR%!$eo$!s5+!t=,L!$hW$!s@&S8MQ!$hO33G!sB&N!wP&N!sl&!sj'O!$hR$!sN+PQ!$hJ33H!sB&Q!wF&Q!wF2R!$hM$!sN+S!$hP13!$Wz%8T!w<0U!$hV$!sD+V!$hY13J!s?&W!s3$!s_,X!$h\'!sI+YeS8ZQ8Y!$h_+U!wD+[!$hb2VO!$hb6V!{p0!s:1S8\!w?/]!$he+!sH,^!$hh8W!sG+_O2S8`!wL$_!{v2a!$hk+!sV,b!$hn8X!sG+c!wV&c!wV2d!$hq+!sS,e!$ht5Y!sD+f!w`0g!$hz+!sI,h!$h}5Z!sD+i!s8,!sn,j!$i'/!sS,keS8lQ8k!$R<<hQ5^Q5_!$h[$!$h$&@O2S8m!s:1>O2S8nQ5gO3S8oO3Q!$h=0S8pQ!$h@%!$h54!$fP'7!s6'kf7!$es+!$gw-r!sJ,!sZ3o!sZ1!s^$1!sS;vf7Q5n!sL%S8qQ!$fr%!$ZU:!$Zl:!$e7H!$\j%2zO2S8rQ64!$[&&!$e$18Q!%a%$S8sO3S8t!s^'SO2S8u!$d},S8v!$e$aQ6@Q69!$[x&8w!sua!$bU-EQ!$b7-8x!t$D!$b2\!$]P&S8yQ!$b,99O!sF$z!uVa!$aw,2{O2!tE+{!$`}fB!$`o&{O2S8|O3S8}Q6@Q8r!t6+~!t6`8u!$c+090!u,gV!t%$rQ8|O3!$c@0!$eP$2O2S91!s4'3O2O3!s3'4O2O3S9!s'$3!x8194!$dplEQ69O3S95Q!$de%!u',63O3S96!tD+!}~K!wx'91O!u/1O8O8S9!$dn1Q6YQ6\pB212D!s+$E!s+$FpB012G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!$b[<!$bG'3!$bG+7!%m1$!#8K'99Q3|Q!$b0'3!$b0&9:Q2JQ3|f:O2S9;!sH$If9O2S9<Q1\Q1^f5!zR$f7O2S9=!t8&:Q1eO3S9>!sJ%Q1pf9!''a$25O2S9?f8O2S9@!sE'^f9f;O2S9A!$bY':!#9t$9BO2S9C!t:&9!yH$!$ba~!$ba/!$b[/R!$b[2Q!$b[/OO1p+03P!$b[+S9D!$b^1\!#<B&9E!#Nm%!s8$r!sE4F!$bd+QO1O1S9G!sJ,!t[%2=!s5&f6fZp!$FZ&Np!#`E&_p!#p,&fp+02hOA!ym$P!w9&!se%[O1!vp$!t7%2e!sI$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!{4%]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!tL%!$lX$g!s+$!$d7$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$m&$q!s+$!$]D$s!s+$!$m3$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB2130!vU/2l!vU,2bO2e!#cN0!#ar$!#``$7JQ!#`$/7LQ7MQ7NQ7QQ7RQ7UQ!#]y17WQ7XQ7YQ!#\P17[Q7\Q7^Q7`Q7aQ7cQ7dQ7eQ7fQ7iQ7jQ7lQ7mQ7oQ7pQ7rQ!#UQ$7uQ7wQ7xQ7{Q7|Q80Q81Q84Q85Q88Q!#QD$8;Q8<Q8=Q8?Q8@Q8BQ8CQ8EQ8FQ8HQ!#Lx$8KQ8LQ8MQ8OQ8PQ8RQ8SQ8UQ8VQ8XQ!#IB$8[Q8]Q8^Q8aQ8bQ8dQ8eQ8gQ8hQ8jQ8lQ8k!#4?%!#Cv%!#Cq2jQ1If2O2S9Hf1!%&T,9I!#BWB!#</N2<O2S9JO3S9K!#9L1L!$uhL!s^0M!#7kHS9N!#7;&\Q1^f0!tZ$f!%Ix$f1!uq%O!#4W4S9Pf0!~N,!&vt+p+02`O!$fP$!~6$!'1:+!~=+!~3~!~3~!~3~!~33!vR2!#oi$!~0~!~0~!~0~!~0B1!#O};g03<@S9Q!#On0EO2S9RQ!#Oi$!#PF%g03<lS9S!s1%=US9T!sl$sO2!#P?$9U!sk'c!s+$!%:5'FO2S9VO3S9W!sH&9R!sQ'e!tG1AO2S9X!sn:?O2S9YO3S9ZQ8nO3S9[O3S9\O3!s$%Q5hO2O!%:}5!#Qc=9!#Q/+9!#Q/-S9]!sB,r!s1,!s]&5!#5k/9O2S9^!sg/S9_!#Qs2!s+/kf2!sR,!t'4!s6+s!sy1`!sw$!sD+v!u$1O4!#R^~1!%-K$!#RS&!#R5'3HO2S9aO3S9b!#Gl'!#ItB!s=;~!#94UD!#M,/O6S9c!#8uL!#Tr1DQ6=O3S9dQ69!#TW-9e!#TWe!#Op+9f!#TWlB!#TW/9g!t$C!#RLb!%9F';!#Gi$hQ6@g03>>S9!zT$!#=[%8O2S9jQ17Q2BO1O3S9k!tr+l!tPaHQ6@Q9h!su+m!su`9a!#S]1n!tla9!su2o!#RhlBQ8rO3S9pQ6UO3S9q!#Rk+6HQ63!xu+!#A]N!w^+!#RZ$rO!#R\xNi334__x9pB0133Q!#:5=!#Rm'2!#Rm+9O2S9sf5O2S9t!#Rs&Q5QQ!%6l'9u!s\3sf9!#SK0Q3|Q9:!#S%%:O2S9vQ1\f:Q2DO2S9wQ1\f7f;O!%7,&;!#S'%xQ9xQ9CQ9w!#R3[!#R9TNpB1133f0Q9E!#lf%!%lp&!#QO'2>!s0'9F!#lS%!sJ%S9yQ!#QH3f6f<!#Q@,!s0$]p!$74&ap!$7W&hOC!xQ$PQ1\p+03Q!v>$!#E|~!#E|~!#E|~!#E|+p+02b!vF&!&Vl$!$>m,l!$>m5\O2S9z!$>pg`!$>p+_!$>pr[O1S9{p!$A8$!$>s>1!y{%0!$>sK!$?J$p+02mp!$:J&!z=%p!#Xa&!$>x1!$Ir1!$>xK!$>sFS9|!$>v+S9}fwf!$>;%!v{,!'OJ$9~Q3f!tS2f~!$>K-p!$=i5f0!#Kw~!#Kw~!#Kw~!#Kw6!#dT%!#W%3jQ1If1O2S:0!#Vl`5Q6CQ6B!#=7&:1!#=7C!#oA9!#ni83O6S:2!#<hDCQ!#Af$9jQ1!%Xr+S:3!#=U-!tH9:1Q:3!#=G$!#=4EOS:4!#hI&d!'W_%Q2Jf2Q3y!$O;%!s=$2O2!%KO$!$O+$!#:Y9OS:5!#eK%ep!$r:$!s,$fbf~O!%@;$P!sz+p!$t-$Q!&Z+$J!t$&!#9@~!#9@~!#9@~!#9@&!wT+Z!wT%Z!vR'ftfiQ9~fLO2fvQ!'P[$w!#X`+p!$_w$Q48!$T%+!$SY&>f:!$&e$!s?&!#:6'm!#:6'f0!#:$ga!#6'+`!#:$r!#@T$2k!#9}@2!#9}$1!#9}K2p!$Qw4hp!$\v/!#:&1!$\v6!#:&F!#9}F!$Qh$!t4$!$Q1+d!$Qb1nO!$Qb+!tV8!$QZ%\!}Q%Ap+01@!#:A+p!$O^a!#:y$!$QU$LQ3mp+02`!wc%KQ3ofy!$Q\,!#<?$?g03>aS:6Q3!tG$l!ycH]!yc,\!yc$>O4f:O4O2S:7p!'1d%2jQ9|!vT,_!vT,c!vT2m!vT-!x#8!vT&[!vT%!vO-fyp!vLcp+02L!vQ%K!vQ&_!vQ%JQ3ofx!vQ,S:8g03@;S:9!$\i%l!$e37!&z1%!sq$m!$e6I!$ZA1!v%$!{9$!vZ$cp!$Z<&ap!$rX/!$Z<Kp!uz+!x@$ZQ14!xXH^!xX,]!xX$?O4f;O4!wP%\!$X:$kp+02m!|M/Q!vI$ACS::!v;2m!v;%!ua$l!v;J!#E\+!~X,!v1$!$uc+!v6,!},$!v6Vp+02P!v;,!{-&!uW%!wZ$lQ:8OOS:;g03A^S:<!uM7O3g03C5S:=Q1g!'Wi72cQ3IO2S:>!s3$!'Wl=!'^b&S:?!s;13JO2S:@O!'Wr&S:!vE$i!#F^$c!$V:+b!$V:/!~h&a!sY%Bp+02;fofnQ::!'^}'!sg&kQ1lQ:BO1O1S:CO2S:DQ:!$hC$p!wC'cO2O2S:EQ2J!se&:DQ:?!$<X$:@!sI-FQ4oO2S:G!$\bSl!#3Z$H!$\_1:HO1S:IQ1sO3S:J!$\_B:HQ:I!$[N%:I!$\_0MO4S:KQ:J!$\_+_!$\_1_!wN+L!$\_;_!sR-!$\_-!&A7$!$\_,eO4S:MQ:L!$\_>n!$\_%:NO1S:O!#CY$!uo$N!s>%P!#KZ%aO!$\_0a!sE%Q!$[A@0!vt%RO1S:S!t'-R!sd%T!$]E+h!xp%!$[c,!s>0VO2S:W!$]H2i!z40g!z4%h!&I|%:XO1S:Y!tD-X!tD%Z!$\\87!$'^&:!$Zs&!s>+!$\\79!sV&!$Xu1:\!$\\%!&1A$S:]!#GN'2n!$\\-!#ZI$0!$Ir/!sj'^!$\f8!&0]':_!sk&!s>+!$\f7=!tq:`!$\f/nO2S:a!#f+$:b!sj&:a!$\f930O2S:c!$\f6:d!$\f+!$[h':e!sj'!s>'!$\f$7h!sb1f!$\L+!$[O':g!$\L2?O!$\L6!$[/&O2Q7g!$5F,:h!$\L+!$[S':i!$\L/7kO2S:jQ1dQ7k!$\:0:k!$\:+!$[D':l!$\:8!$Z|':m!#4G%m!$Iy0:n!$\:+!sS,o!$\:5!$Z|':p!$Iy-:q!$\:+!sI,r!$\:5C!sD+s!s8,!sn,t!$\:/!sS,ueS:vQ:uQ4}!$[3':w!$\0+7y!$[{0y!$[{&7z!w;/xQ54!$Z~':y!$[s/!$Zf$dQ7~!$[[0:zQ57!$Zf':{!$[[2!$Z@&:|!v{&|!v{2}Q5:!sL,~!$[N/!$Z:&;0!vm/;1Q5;!sB,!&D~83;O2S;3!sJ&4Q;3!sf,5!ve&!sE+6eS;7Q;6!$[A+!$Z5';8!$[A2KO!$[A6!$Yp&O2Q8>!vs-;9!$[2+!$Z<';:!$R=/!$Z&$dQ8A!~S0S;;!$Zx+!$Z&';<!$Zx8!$Yb';!%-Y%;=!w01;>!$Zx+!sS,?!$Zx5!$Yb';@!w>0A!$Zx+!sI,B!$Zx5O!sD+C!s8,!sn,D!$Zx/!sS,EeS;FQ;E!$Zx%!$Z$%;G!$Zx/G!$Zx2!$Yc$O2Q8N!w>/H!$Zn%!$Z&%;I!$Zn/!$Yu$dQ8Q!#7m/S;J!$Za%!$Yu%;K!$Za5!$YZ%;L!w/&L!w/2M!$Za%!sN'N!$Za2!$Y_%;O!v}0P!$Za%!sD'Q!$Za2K!s?&R!s3$!s_,S!$Za+!sI'TeS;UQ;T!$Za+!$YR';V!$Za2WO!$Za6W!{8-_!vx/W!$ZO+!$YV';X!{81cO2S;Y!w$$c!{;2Z!$Z=+!$YG';[!$Z=8!$Y#';!&D,%;\!w22]!$Z=+!sS,^!$Z=5!$Y#';_!w<0`!$Z=+!sI,a!$Z=5!&`e&S;b!s8,!sn,c!$Z=/!sS,deS;eQ;d!#dH9!#d>+g03DES;f!#ak82!$;;G!#dF&O7!#b9G;g!td&26f1Q1\f0!%?J$!#ah/;h!$H5-S!$H52R!$H5/!%En$3Q!$H5,;i!#LD$3SQ3I!t+$+03SO!%zy$P!#J6%9D!sK&R!sK&!#tl%!{Q$RO!#bV~!#bV~!#bV~!#bV,::Q:FQ4o!#MS0!#Kz$!#Jh$:OQ!#J0/:QQ:SQ:TQ:UQ:WQ:YQ!#H+1:[Q:\Q:]Q!#FQ1:_Q:`Q:bQ:dQ:eQ:fQ:gQ:hQ:iQ:kQ:lQ:nQ:oQ:qQ:rQ:tQ!#?~$:wQ:xQ:yQ:zQ:{Q:}Q:~Q;1Q;2Q;5Q!#<j$;8Q;9Q;:Q;;Q;<Q;>Q;?Q;AQ;BQ;DQ!#8g$;GQ;HQ;IQ;JQ;KQ;MQ;NQ;PQ;QQ;SQ!#5H$;VQ;WQ;XQ;ZQ;[Q;]Q;^Q;`Q;aQ;cQ!}B'!&Nd?!s%5hQ5^Q!$;m+!$:81LO2S;jO3S;k!$:n0KO2!s71GO2S;l!sm38nO3S;m!$<6$;!s3$o!$:p$!$f3&9S!s+$!$<a$o!$<a&;p!t+1<Q4LO1S;qO2S;r!sB&!tb,!u+2HO2S;sO3S;t!t4'V!sQ'b!$=728mQ9Y!$<X&O3S;u!$<cU!$<Y&>!$;D,>!$<I?=O2S;v!sW/O4!s[/!sa03Q9^!sC%!sS,!$<o8s!sh,!t5$<O2S;w!s`2!th3!sY1>O2S;x!th42!th84!s[&:O2S;yO4S;z!t,46!sJ&;O2S;{O4S;|!$=n~!$=n'!$iC/>Q!$hr/!$=`Y!$<r`!$??$:!$bK$A!t\e!$?>WU!$?>2;}!uJJ!$;i'!&OL$;~!uZ4U!sK,2{!sK$<0O!&SY,1NQ1|O1S<!#</$<2!uzN!$ltD!$>cD!$:2F!$jf$TO2!$o^+<1O1S<3O2S<4!$e0%?!#{_&<5!tC`<2!$<F0<6!u:a5Q6CQ<4!su+7!v1f;~!$A4&}O2S<8!uy49!$$9Z!uAC!#D#,S<:!$$i:@O!&VccPQ6@Q;~!t:+;!vUf9hQ8|O3S<<!$GL0<=!zeg?Q9J!wO%!$Da+<>!|1D!$pk`!$ov%!wZ,?!uAaA!{c2@!v8g!$J^'9O3S<A!$pm'!$p_+<B!t6+!#K\9!z$:AO6S<C!|BP3JO2S<DO3S<E!v[2F!&W<6O!$E~ypB0133i345__x10!s5$4i35!s5$1!s5$5i36!s5$!%yg$6i37!s5$3!s5$7i38!s5$4!s5$!&VF$Oi394__p!sX%9!#EUS!$s%6>O2!&VG/!$G$6!sJ350!$GX+<G!sV&!&WF'o!sV$<!sV-1\Q1ef6O2S<HQ!$t+'4!$t+&<!$dY&?f=O2!$Ga,?!$Ga$<!$/5&!#rP%!$s$$}O2f>!$4%$42fG!sA%2!#A-$<K!sN&B!$td$=!s_+B!$ed$C!t2+B!t2$!sD%Q1pf@!$to,<L!t0$!sO%C!t[&M!sR'^f@!sn%!$ty%B!#X5&26fP!t=+3JO2fAO!#jI1!s+~!$J?W!s+$4!s+$5!s+$6!s+$7!s+$8!#Tp$!s2$9!#Ts$;i!#xv'3]O1!#^y&!s@%!$ud0!'9E&S<N!#]M%S!sU$!#ie+!sH$oO2S<O!+_{$!#Zo$r!sE4P!+`8$!sE$!$iq$]!$jG-!#YZ+!tB,Q!#^2%!tB&!$vn'RO1O1S<R!sW/!t<'!sV$f6f<fNfYp!&>S&6p!%q@&Cp!%q^&Op!#~@&`p!%h5/!$EZ+iO!#Vj$!#WH-!vX'\!vX0!s=03J!#X/$!#WZ~!#WZ~!#WZ~!#WZ/5<O4O4Q2JQ:EQ:GO2eQ3PQ!$$5$cQ:CO3eO:!'ZX%!$$C%:BO4g03DiS<SQ1gfy!$;H%!$/t%d!#yV+c!#yV/a!$;h&3S<TO3S<Uf1!$Ha2!$#PEmO4S<VO2S<W!$#S1<WO1S<XQ1sO3S<Y!$#SB<WQ<X!#~B%<X!$#S0NO4S<ZQ<Y!$#S+`!$#S1`!z<&S<[!$#S;`!sR-!$#S-`!$#S2fO4S<\Q<[!$#S>oO4S<]!#KS$^O1S<!#zd&1kQ<^!s>%`!#\L%bO!$#V0b!sE%a!#\X0!$#b>3O4S<bO2S<cO1S<d!t:-!,$`$<e!#~G8!%[M&S<f!sZ'!s>'!#~G7!%Zl&!#{T1<g!#~G%!'0+%<h!s_%!v$%!#~G31!#mX/!sj'i!#~G8!'/A'<j!sk&!s>+!#~G7>!tq:kQ4sQ!%[K%S<!'HY&7_!#~::!vU$m!#~:6<n!#~:+!#}V'<!'H^&!s>+!#~:$:j!sb1p!#~:+!#}='<q!#~:2@O!#~:6!#}/&O2Q7k!#mv,<r!#~:+!#}S'<s!#~:/:mO2S<tQ1dQ:m!#~:0<u!#~:+!#}D'<v!#~:/7q!#7`$7q!#md0<w!#~$+!#}?'<x!#~$5!#|j&!#ma-<y!#}}+!#}2'<z!#}}5D!sD+{!s8,!sn,|!#}}/!sS,}eS<~Q<}Q4}!#}='=0!#}},}!#}}0}!#}}'~!v~-=1Q54!#}H'=!'DM0!#}=$dQ:|!#}}0=3Q57!#}='=4!#}}/87!vm%87!vm1=5Q5:!#}?'=6!#}r/!#|k%!v_/=7Q5;!#}+'=8!#}o8<O2S=9!sJ&:Q=9!sf,;!vW&!sE+<eS==Q=<!#}o+!#|r'=>!#}o2LO!#}o6!#|g&O2Q8A!ve/?!#}o+!#}3'=@!#u]/!#|y$dQ;=!}{0S=A!#}o+!#|y'=B!#uZ/8!#G@%8G!vs2C!#}]+!#|t'=D!#}]5!#|G&!w%0!%YT,!#|g'=!%YT6P!sD+G!s8,!sn,!%YT0!sS,IeS=JQ=!%YT&!#|l%=!%YT0H!#}Z2H!#B,&8Q!w%/!%YJ&!#|{%=!%YJ0!#|n$dQ;L!#7$/S=N!#}Z%!#|n%=O!#}Z/8W!vw&W!vw2P!#}M%!#|n%=Q!#}M2!#|K$!vm0R!#}J%!#|f%=S!#}J2!tj%S=T!s3$!s_,U!#}J+!sI'VeS=WQ=V!#}J+!#|M'=X!#}J2XO!#}J6X!zk-c!vh/Y!#}J+!#|c'=Z!zk1\O2S=[!vp$\!zn2\!#}J+!#|T'=]!zn1i!vu&i!vu2^!#}8+!#|O'=_!#}85[!zn7!#}5,!#|B'=!#}5,9F!sD&\!z\/b!#|{/!%BW'=ceS=dQ=c!#T,;!%WH,!%UgD!%T/D!#edD!%RzD!%QnD!$}kD!%PKD!#^1D!%NTD!%MX,9MO8O8S=e!#ZEw!%L{<!%LW$9:Q9;Q9<Q9=Q9>Q9@Q9CQ1\!'-\$S=f!y=%!s+V!%J|[T!$%m2S!$%m/!+/|$3R!'-Y;^!|&+c!s5+r!sB2S=g!#S-+SO1O1S=h!sJ,!tU%!#T,$^!%Jv+6p!$WX&\p!#Ri&cp!#Rd&j!%Jv-!#Ti'!t/%!#R=~!#R=~!#R=~!#R=&O8!$e|%!#QZ,!$RZ%d!xy&<UO1S=iO1O2S=jO4Q46!{'$!sK$e!yF22d!#R0/!&WK%cO3O3S=k!xZ%lO2S=mQ1I!tI&{!ww&0O1f0!'~2%6f0!y$%2o!si%<O6!sU&z!tx&oO1!sI,O4f0i3:1!x%$3:!s+%!uQ7m!s0&O4g03F2S=n!sh$!$W7%e!$W7$=o!uR&!$W59!tI$sO2S=p!s;13JO2S=qO4S=rQ3KO3S=sQ3K!#TqSnO4O2S=t!#Tn1=tO1S=u!#Tn$=v!#TnB=tQ=u!#S]%=u!#Tn0OO4S=wQ=v!#Tn+a!#Tn1a!u\+x!#Tn;a!sR-!#Tn-a!#Tn2gO4S=yQ=x!#Tn=30!$UC%=zO1S=!&+%'kQ=z!s>%|!#Tk%cO!#Tk0!#Sv$=}!$T]+i!z&%~!sj,!s>-O2S>0!$TZ2j!zx0h!z5%i!$TZ%>1O1S>2!st,>!sm&3!#Uz@4O4S>4O2S>5O1S>6!sg-5!sg%7!#Uz8!$Tk&S>8!sZ'!s>'!#T/-5Y!#S,1>9!#Uk$!$Tf%S>:!sP%!v}%!#Uk32!#Uk6>;!#Uk8!'];'>!%_[$e!s>,!#Uk7!'[w&!t,3=Q4sQ!$TP%S>!%`'$eQ:c!#Uk:2O!'u&6S>?!#Uh+!#U+'>@!sg'!s>'!#Uh$<t!sb1A!#Uh+!#Tk'>B!#Uh2AO!#Uh,7nO2Q:m!#F,,>C!#UY+!#Tr'>D!$Tm0!vO$EQ1dQ7q!#UY0>F!#UY+!#Tu'>G!#UY/:!'{T%:s!#F,0>H!#UY+!#Ts'>I!#UY5!#TF&!#F,->J!#UY+!#Tf'>K!#UY5E!sd+!s5'!sk,L!#UV/!sP'S>MeS>NQ>MQ4}!#Tn'>O!#UV+82!#UV+83O2Q:!'w},S>PQ54!#Tq'>Q!#UN/!#Tq$dQ87!#UN0>RQ57!#Tq'>S!#UN/;4!vb%;4!vb2TQ5:!#Tv'>U!#UN/!#TJ%!vT0VQ5;!#Tc'>W!#UN8=O2S>X!sc%>X!sc,Y!vL&!sB&S>ZeS>[Q>Z!#UK+!#TN'>\!#UK2M!zH,qQ8DO2Q;=!vS/]!#U<+!#TX'>!&#D08GO2S>_!v]$G!#MO0>`!#U?+!#T['>a!#MO/;C!vd&C!vd2b!#U?+!#TY'>c!#U?5!#T+&!vr0d!#U?+!#TL'>e!#U?5Q!sd'!s5+!sk,f!#U</!sP'S>geS>hQ>g!#U<%!#TN%>i!#U</I!#U<+8TO2Q;L!vw/j!#U2%!#TS%>k!$Sf0!+9S$Q8W!#U20>l!#U2%!#TS%>m!#U2/;!+-U%;R!vj2n!#U2%!#TV%>o!#U22L!#U23>p!#U2%!#TN%>q!#U22M!s?&!s3%!s_,s!#U2+!sI'teS>uQ>t!#U2+!#T5'>v!#U22Y!zR0fO2Q;!&-p->w!#T{+!#T<'>x!zR1i!v^&i!zO2y!#Tx+!#T<'>z!zO1b!vc&b!vc2{!#Tx+!#T:'>|!#T:,E!v^0}!#Ti+!#T0'>~!sU,<Q!sD&]!z1-?!'p&0!#x_'?1eS?2Q?1!#Ti~!#Ti~!#Ti~!#Tio!$4I@K!%PD,E!$13&IO2S?!%PO+O8O8S?4!#UQ~!#UQR!$,R%<O!%ys%!$VH%!z2$!s+V!#U^[U!#U^2T!#U^/R!#Sb&!$XM+?!+kO$S?6!#Ud+!+:g&S?!#@u&!s8$r!sE48!#Ug+TO1O1S?9!sJ,!t^%!#P2$_!#Ug+7p!%$:&]p!$%M&dp!%%P&k!%y_7^O1!v{'!uK%!v~%!$%6~!$%6~!$%6~!$%6&!#Qq/!#P@$!#O-$={Q!#NN/=}Q=~Q>0Q>2Q>3Q>6Q!#LJ1>8Q>9Q>:Q!#J~1><Q>=Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ>FQ>GQ>HQ>IQ>JQ>KQ>LQ!#E2$>OQ>PQ>QQ>RQ>SQ>TQ>UQ>VQ>WQ>YQ!#B7$>\Q>]Q>^Q>`Q>aQ>bQ>cQ>dQ>eQ>fQ!#>X$>iQ>jQ>kQ>lQ>mQ>nQ>oQ>pQ>qQ>sQ!#;S$>vQ>wQ>xQ>yQ>zQ>{Q>|Q>}Q>~Q?0Q!#8=@1!$YL<9RO3S?:!$X&0DO2S?;!$WO&ZQ8oO3S?<!$Xu1U!$Wp2!sm+!sb+8mQ9[!$Wp+!%mLV8Q5mO4S?=!&?z-!+$$25Q5t!%ls8!sl,q!+#}$w!%l,~!%l,&EQ64Q!%klM!%ilD!%i?D!$PzE!$Lb8<:Q6NO7S?>!#<pd!%fRD!%e}a!%ea/E!&9N$?!$O^&!t$+!#jq%?@O!$F8{!'tQ@!%e006_f5O2S?A!#CA+B!$Ds78!%du7!&9,$<O2Q9vQ9>Q!&8Z+^f8f:O2S?C!#S#%pf9!#:m%DO2Q!#l+~!#l+,!'se+?6Q?7!#JD%U!#JD%!#<b'?8!#J&%!s@&!#<N3!%de+!#<F1dp!%=L&kOB!wy$!%d`&T!si&^O!&'e~!&'e~!&'e~!&'e+g03GLS?EQ2ng03GmS?Fg03ICS?Gp+02oQ3KO3Q=rQ3Kg03IcS?H!#M7&^!#ib,2<O2S?Ig03J=S?J!{S&=rO3S?K!#Lx$!,z{%!s<'L!#ie%!,tu&26!s~&2MQ?IO1Q!s^'?LQ2M!sS-!sU$S?M!sX,!#iY+!sZ-!#iq/2KO2S?N!s`%O!s`'jQ1IQ?K!,xA6!,wf=8Q<3O1S?PO1!s$?S?Q!#j<'!t]%?Q!-2k2!,|;+O1S?RO2S?S!,%@$!toJ!s/2!sA$!-F%C?T!tg3T!t0$uO1S?UO2S?V!,3]$OQ2n!xi%!,4i$S?WO2S?XO2Q?HQ?MQ?Xg03JZS?YQ?OQ?W!#Bn~!#Bn~!#Bn~!#Bn6Q!%#j?!$baXB!&#w0DO3S?Z!#;E&!$\zFBQ<D!$d]%!s7+8O3S?[!#@<&!%$^AS?!#q;$JQ1\f0!&<l$1!$N_,f0Q3JO2!&=,%}O!'@&%1!sa$]f0!#8`+O!'{j$P!~>/!#}8$^!s3/!$Oc4^!#u=%!s81!t:'!%c|~!%c|~!%c|~!%c|-!#6H-=p!vy%=qQ!#66$eQ?Oe!#H|$g03K4S?^!#8o'2O6O8g03LIS?_!s<%!#z<1!#zS%O4Q=sO3S?`!#9N$2n!#3l$f0!#z/$?aQ6]Q2mQ1KQ1KQ2JQ!-+c%g03MZS?bp!#{g%3!#9{+34f0!x|&Q!#9p&f3O3S?c!%jz%\Q?c!#9u'!sA%d!#8v%d!sh-36!'zx$!s$%S?eO!%X4$2O2f0n01000010!$bm$0i3;2i!'}E$;g03NoS?fp!%wJ$KO2S?geQ?g!#7k&!'\Y&!#yG/1_O4Q<]!uA&!sL-`!sL4!s912o!,uk&!#7k$!-7f1_O4!s92!sW1G!#x]&O1S?h!#xb1!sd$!#~-1oO4S?i!sg,2g03PCS?j!s_4!s91!tE31JO1S?kg03QIS?l!sd5l!sd@!-'v$JO2O1S?mg03RSS?n!sl5n!u35oO3S?p!vP+g03S^S?q!sb5q!w->g03TjS?r!s\5r!s\AV6S?s!s\5s!s\AWDS?t!s\5t!s\AXTS?u!s\5u!s\<6Zg03Y_S?v!s\5v!t:AZiS?w!s\5w!wF5xO3Q?pO2!s$;!~P$@Q1@!s/~!s/BPQ1P!s/$QQ1Q!s/$EQ1E!s/$FQ1F!s/$IQ1I!s\-!v$$3S!%iq'38!%iq'3<O2S?y!%it-3F!#bh$z!%iw$37p+036p+035p+034p+03!,TA%ft!%eM$!,uX,p!-&j5p!%pJ&1p!%pO&op!%h2&mp!%eT&kp!#M:&!$+j$p!%pc0!%j1$d!%j1$38!$5&%Q3op!-HI$!%j4&!u]/?yQ!u>$!-,M$!u54!u^${f@f?f>f=f<f;f:!t{Uf9f8f7f6OOf5!tl,f4Q3of3!%oG,!zR$29f4O1Q2Jg03\2S?|!%s}DFp+03Ep!&6J%3Cf3f2O;!xE$!-I=$p+03<!#h3+;Q!-=h-p+03:O!#ku$!tD$]DS?}!tD$!t<%+03Fg03^TS?~!s3$!sZ%Bf3O6Q2JQ!tI&!u'$Q!-H'%|O1S@0p+03D!sC%!|~%IQ2wg03_cS@!-wa%Q!y,$3H!sz&O3f1O!+k^'Dg03a5S@2!%n|$3Eg03b2S@3f!-Mw$3^Q1CO1S@4O3O1!s\+Q!sW$f7Q@3f3!sO$!sG%S@5!#U_4i3<1apB113<Q!'YV%d!,b^%Q3yO2S@!u[$!x9%6!,}/'2!#vY&!%n+&25O2S@!$%n%@!']I&!|j&!$3}'!,8W-26!#:>24!-2L-g03c0S@8Q13Q2b!%|p+WfS!t$$@7!#<'02g!'HL%6Q1Zf2O1Q1eO4f!-T1&@f0Q6ZQ1@g03d@S@9p+03!%TB$p+03!,JH&@7O2!#>`%0020000!,g7&!s$7i3=3hv'pB013=O!'uI'i3>2c!s<%>!#?a%!s<$?3f!s=&?O2i3@3FR!s5%@O2i3A2t6!s4$AO2i3B2t5!s4$BO2i3C2t!${H$CO2i3D2t!${e$DO2i3E2a7!s4$EO2i3F2a!sl%FO2i3G2a!sl%GO2i3H2a!sl%HO2i3I2a!sl%IO2i3J2a!u6%JO2i3K2a!$}5$KO2i3L2t!sB%LO2i3M2t!sB%MO2i3N2t!#B#$N!#5A$[Q1!#A^;aO4!$<:21O4S@:!#AqBb!#Aq332!#Aq?b!#Aq3!sW0!#Ad4b!#Ad3!t012!#AI1!sW$!s91!t01k!#A<1!sW%l!sW=m!#A#1!sW%n!sW5S@;!un,!#A21b!#A23!vG3!#A,1b!#A,3!sW4s!sW5s!sW@t!sW5t!sW@u!sW5u!sW<6Z!#@^1!sW%v!t0@w!sW5w!sW3S@<O3Q@;!~M=!zcAc!zc53!zc@c!zc53!zc@cO4Q<b!zS>c!zS53!zS@c!zS53!zS@c!zS53O4S@=O3S@>!zV<c!zV53!zV@c!zV53!zV@c!zV53!zV@c!zV53!zV@c!zV53!zV@c!zV53!zV@c!zV5!sW%@>!zQ=!#H?~!#H?~!#H?/<!#H?+@O2S@?!#H?/JO1O2S@@!#H?%;p+03:p+039p+038p+03!,jb%fx!#9|$!-?,Ap!#I$5p!#FVS!#H?$h!#FQ%<!#@c$g!#H?%V!#H?6<Q@?Q!u>$!#H?+!u5&!#H56!tqQ!#H55<!#H5DQ!#H0FJp+03Ip!+;5%3G!#H07@!#H0+?!#H03>!#H0'Q!#H'2JQ!#G~$J!sP%F!#G~08!#G~'!#Gv$H!s;%!|S%IQ2wQ!#Gq1!+3^$3F!#Gq1Q!#Gl'IQ!#Gg'!#G_%!#G>6!#G9+!#G#-:!#G#=9O2S@!%sB%@A!#G#F:!#G#28!#G#-Q!#Fz4[fW!s{$@A!#3N0!#Fz':!#Fz@Q!#Fu$A!#Fu'=!#Fu&AO2S@B!#FxLpB!#Fq0!s-$!#Fk,!s6$?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&NO2!+BI%!#=@8e!#=@45!#=@?f!#=@46!#=@?f!#D}46O4S@C!#=S=f!#=S46!#=S?f!#=S46!#=S?f!#=S4!sW$S@D!uq,!#=P1f!#=P46!#=P?f!#=P46!#=P?f!#=P46!#=P?f!#=P46!#=P?f!#=P46!#=P?f!#=P46!#=P?f!#=P4!sW%@D!|P;!z'<g!z'57!z'@g!z'57O4S@E!z'>g!z'57!z'@g!z'57!z'@g!z'5!sW$S@F!z'<g!z'57!z'@g!z'57!z'@g!z'57!z'@g!z'57!z'@g!z'57!z'@g!z'57!z'@g!z'5!sW%@F!z%;!#DS~!#DS~!#DS/!,r%+3DO2S@G!#DS/!&A_$@H!#DS%!sM$>p+03=p+03<p+03!,~b%f|!#DS$!-wSD!#E<3p!#BtS!#DS$l!#Bo%!,wd%k!#DS%Z!#DS6@Q@GQ!u>$!#DS+!u5&!#DS6!tqQ!#DS5@!#DSiNp+03Mp!+Xv%3K!#DS7D!#DS+C!#DS3B!#DS<N!#DS%N!sP%J!#DS0<!#DS1L!s;%!|Q%!#DS6!&%O%J!#DS;M!#DS]>Q2kO2S@IQ!#DV7=O2S@!&e`$Q@J!#DVF>!#DV2<O4S@K!#DY?_f!s~%@J!#3R0!#DY'>!#DYGE!#DY'!+mH%Q@J!#dPNpB!#DV~!#DVk!#<s3i!#<s49!#<s?j!#<s4:O4S@L!#<s=j!#<s4:!#<s?j!#<s4:!#<s?j!#<s4!sW$S@M!y%,!#<s1j!#<s4:!#<s?j!#<s4:!#<s?j!#<s4:!#<s?j!#<s4:!#<s?j!#<s4:!#<s?j!#<s4:!#<s?j!#<s4!sW%@M!{p9!yP<k!yP5;O4S@N!yP>k!yP5;!yP@k!yP5;!yP@k!yP5!sW$S@O!yP<k!yP5;!yP@k!yP5;!yP@k!yP5;!yP@k!yP5;!yP@k!yP5;!yP@k!yP5;!yP@k!yP5!sW%@O!yN9!#CC~!#CC~!#CC/D!#CC+HO2S@P!#CC/!&\w$@Q!#CC%Cp+03Bp+03Ap+03@p+03?!sg+1A!#CF$ep!/1{B!#D/3p!#AgSOOp+030!#Ab%D!#=#$o!#CF%^!#CF6DQ@PQ!uA$!#CF+!u8&!#CF6!tqQ!#CF5D!#CFiRp+03Qp!+g&%3O!#CF7H!#CF+G!#CF3F!#CF<R!#CF%!$kY%N!#CF0@!#CF1P!s;%!|R%!#CF6T!sm&!#CF;Q!#CF]B!#`s=AO2S@R!#CC%R!#CCFB!#CC2@O4S@S!#CC?cf_!s~$@R!#3P0!#CC'B!#CCGI!#CC'!+{P%Q@R!#CC~!#CC~!#CC<!#<@4m!#<@4=O4S@T!#<@=n!#<@4>!#<@?n!#<@4>!#<@?n!#<@4!sW$S@UQ!#<@:n!#<@4>!#<@?n!#<@4>!#<@?n!#<@4>!#<@?n!#<@4>!#<@?n!#<@4>!#<@?n!#<@4>!#<@?n!#<@4!sW%@U!{=7!xr<o!xr5?!xr@o!xr5?!xr@o!xr5!sW$S@V!xr<o!xr5?!xr@o!xr5?!xr@o!xr5?!xr@o!xr5?!xr@o!xr5?!xr@o!xr5?!xr@o!xr5!sW%@V!xp7!#B2~!#B2~!#B2/H!#B2+LO2S@W!#B2/V!#B2$X!#B2%Gp!$@y-3Dp+03!,C^+1E!#B2$ip!/>~B!#Bv3p!#@SS!#B2$4!#@N%!$@J%3!#B2%b!#B26HQ@WQ!uA$!#B2+!u8&!#B26!tqQ!#B25H!#B2iVp+03Up!+yB%3S!#B27L!#B2+K!#B23J!#B2<V!#B2%!-ZK$3R!#B20D!#B21T!s;%!|P%!#B26X!sm&!#B2;U!#B2]F!#B2=EO2S@Y!#B2%Y!#B2FF!#B22DO4S@Z!#B2?gfc!s~$@Y!#3N0!#B2'F!#B2GM!#B2'I!#B2&Y!#^O~!#^O~!#^O=!#;b221!#;b4A!#;b>22!#;b4B!#;b>!sW%n!sW5S@[Q!#;b9!sZ%q!t3<!#;b3!sW%r!sW@s!sW5s!sW@t!sW5t!sW@u!sW5u!sW<!#;b3!sW%v!t0@w!sW5w!sW6@[!z_5!x?<3!x?5C!x?@3!x?5!sW$S@\!x?<3!x?5C!x?@3!x?5C!x?@3!x?5C!x?@3!x?5C!x?@3!x?5C!x?@3!x?5C!x?@3!x?5!sW%@\!x=5!#@y~!#@y~!#@y/!,@L+3PO2S@]!#@y/Z!#@y$^!#@y%Kp!$9j-3Hp+03!,OD+1!/rn%mp!/M2B!#Ae3p!#?BS!#@y$8!#?=%!$9R%7!#@y%f!#@y6LQ@]Q!uA$!#@y+!u8&!#@y6!tqQ!#@y5L!#@yiZp+03Yp!,-4%3W!#@y7P!#@y+O!#@y3N!#@y<Z!#@y%!,%'$3V!#@y0H!#@y1X!s;%!|N%!#@y6!'pT%V!#@y;Y!#@y]J!#@y=IO2S@_!#@y%_!#@yFJ!#@y2HO4S@`!#@y?kfg!s~$@_!#3L0!#@y'J!#@yGQ!#@y'M!#@y&_!#\,~!#\,~!#\,=!#;/35!#;/4E!#;/?6!#;/4F!#;/$aQ!#;/:6!#;/4F!#;/?6!#;/4F!#;/?6!#;/4F!#;/?6!#;/4F!#;/?6!#;/4F!#;/?6!#;/4F!#;/?6!#;/4!sW%@a!z+3!wd<7!wd5G!wd%b!wd<7!wd5G!wd@7!wd5G!wd@7!wd5G!wd@7!wd5G!wd@7!wd5G!wd@7!wd5G!wd@7!wd5!sW%@b!wb3!#?k~!#?k~!#?k/!,PE+3TO2S@c!#?k/!&S@$@d!#?k%Op!$5&-3Lp+03K!#?k+MO2p!/ZYG!#@W3p!#>4S!#?k$<!#>/%!$4j%;!#?k%j!#?k6PQ@cQ!uA$!#?k+!u8&!#?k6!tqQ!#?k5P!#?ki^p+03]p!'}A%3[!#?k7T!&7^6!#?k&R!#?k<^!#?k%!&6|%Z!#?k0L!#?k1\!s;%!#?k<!'_D$3Z!#?k;]!#?k]N!#?k=MO2S@e!#?k%e!#?kFN!#?k2L!$VgAofk!s{$@eO!#?h8N!#?hGU!#?h'Q!#?h&e!#?h~!#?h~!#?h=!#:Q39!#:Q4I!#701!#:N0:!#:N4J!#:N?:!#:N4J!#:N?:!#:N4J!#:N?:!#:N4J!#:N?:!#:N4J!#:N?:!#:N4J!#:N?:!#:N4!sW%!wK8:!wK5!sT$!yy1!wY<;!wY5K!wY@;!wY5K!wY@;!wY5K!wY@;!wY5K!wY@;!wY5K!wY@;!wY5K!wY@;!wY5K!wY=;!wY5K!wY3!#?-~!#?R~!#?R1T!#?R+XO2S@f!#?R/!&kM$@g!#?R%Sp!$16-3Pp+03O!#?R+Q!#?R$!/gkD!#@>3p!#=sS!#?R$@!#=n%!$0v%?!#?R%n!#?R6TQ@fQ!uA$!#?R+!u8&!#?R6!tqQ!#?R5T!#?Ribp+03ap!&N-%3_!#?R7X!#?R+W!#?R3V!#?R<b!#?R%!&J9$3^!#?R0P!#?R1`!s;%!#?R<d!sm&!#?R;a!#?R]R!#?R=QO2S@h!#?R%h!#?RFRQ4O!#?B?sf!&m}$@hO!#?B8R!#?BGY!#?B'!,eh%Q@h!$QP~!$QP~!$QP?!#:61=!#:64M!#:6?>!#:64N!#:6?>!#:64N!#:6?>!#:64N!#:6?>!#:64N!#:6?>!#:64N!#:6?>!#:64N!#:6<>!#:64N!#:64!v~:?!v~5OO4O3S@i!w%<?!w%5O!w%@?!w%5O!w%@?!w%5O!w%@?!w%5O!w%@?!w%5O!w%=?!w%5!vD&j!w&,S@k!#=q~!#>=~!#>=1X!#>=+\O2S@l!#>=/f!#>=$m!#>=%Wp!$,A-3Tp!'e5$!#>=&U!#>=$!-M>Ap!#?%5p!#<^S!#>=$D!#<Y%!$,%%C!#>=$22!#>=6XQ@lQ!uA$!#>=+!u8&!#>=6!tqQ!#>=5X!#>=ifp+0!u8$2!t|$c!#>=7\!#>=+[!#>=3Z!#>=<f!#>=%!-1%$3b!#>=0T!#>=1d!s;%!#>=<!&ZE$3b!#>=;e!#>=]V!#>==UO2S@n!#>=%n!#>=FVQ4g!#>=?wf!%kt$@n!#>=9V!#>=G]!#>='Y!#>=&n!#>=~!#>=~!#>=@!#9d0A!#9d4Q!#=d?B!#9a4R!#9a?B!#9a4R!#9a?B!#9a4R!#9a?B!#9a4R!#9a?B!#9a4R!#9a<B!#9a4R!#=d0!vK<C!vK5S!#:D$o!vN<C!vN5S!vN@C!vN5S!vN@C!vN5S!vN@C!vN5S!vN=C!vN5!uk&!%f$'S@q!#<c~!#=/~!#=/1\!#=/+`O2S@r!#=//j!#=/$s!#=/%[p!$%O-3Xp+03W!#=/+Y!#=/$=p!0$fB!#=s3p!#;PS!#=/$H!#;K%!$%7%G!#=/%6!#;Q+S@t!uc/@rQ!uD$!#=2+!u;&!#=26!ttQ!#=25\!#=2ijp+03ip!+NG%3g!#=27`!#=2+_!#=23^O3O3S@u!#=58j!#=5%!0ZP$3f!#=50X!#=51h!s;%3S@vQ!#=8:!+`E$3f!#=8$S@w!#=;5i!#=;2S@x!#=>MZ!%#=%yQ!#=A7YO2S@!,qb%@z!#=A%S@{Q!#=D>Z!#m/2X!#m/A{fwO2O2Q@zO4S@|O3S@}Q!#=Z4Z!#=ZGa!#=Z'!$7u&@zO2S@~!#=]2SA0O!#=`~!#=`~!#=`,!#9b0E!#9b4U!#=/?F!#9_4V!#9_?F!#9_4V!#9_?F!#9_4V!#9_?F!#9_4V!#9_<F!#9_4V!#=/-!up<G!up5WO4O3SA1!us<G!us5W!us@G!us5W!us@G!us5W!us=G!us5!u:&!#<R&A3!#<-~!#<R~!#<R1!+if+3dO2SA4!#<R/nO1O2SA5!#<R%_p!#~6-3\p+03[!#<R+!-GJ%Ap!02=B!#=>3p!#:pS!#<R$!+i~%!#}v&K!#<R%:!#<R,A6!uc/A4Q!uD$!#<R+!u;&!#<R6!ttQ!#<R5`!#<Rinp+0!sx$2!t|$k!#<R7!'_k+3c!#<R3b!#R^<n!#<O%!'`Z$3j!#<O0\!#<O1l!s;%!|x%!#<L54!t?&j!#R^;m!#R^]^!#R^=]O2SA!%z3%A!%z3G^!#<@2\!#<@@p+01@f{!s~$A!%z1:^!#<=Ge!#<='!11X%QA!%z+MSA!-qD%!#<:~!#<:l!#8o0I!#8o4Y!#;a?J!#8l4Z!#8l?J!#8l4Z!#8l?J!#8l4Z!#8l<J!#8l4Z!#;a+!u=<K!u=5[!#9K$9!u@<K!u@5[!u@@K!u@5[!u@=K!u@5!ta&:!y}%;!#:`~!#;+~!#;+1d!#;++hO2SA<!#;+-42!#;+$=!#;+%cp!#yh-3`p+03!+{#+1a!#;+$!$l#$p!/7k=!#;p3p!#9JS!#;+$P!#9E%!#yP%O!#;+%>!#;+->!uc/A<Q!uD$!#;++!u;&!#;+6!ttQ!#;+5d!#;+h42p+041p!'xi%3o!#;+7h!#;++g!#;+3f!#;+;42!#;+$4!,-#%n!#;+0`!#;+0!0_=$`!#;+=!/Wx%n!#;+:41!#;+]b!#;+=aO2SA!-`H%A?!#;+F!1Oq3`!#;+DDp+01@!#;/$?!#;/9b!#;/Gi!#;/'!18N&A?!#;/N!#:W&!#;/~!#;/k!#8?0M!#8?4]!#:V?N!#8<4^!#8<?N!#8<4^!#8<<N!#8<4^!#:V&!tb<O!tb5_!#8q$A!te<O!te5_!te=O!te5!t0&BO2SAC!#9U~!#9y~!#9y1h!#9y+lO2SAD!#9y/6!#9y$E!#9y%!#yp$p!#uL%3dp+03!1OF,!|`%!/<QE!#:e3p!#8?S!#9y$T!#8:%!#u4%S!#9y%B!#9y-F!uc/ADQ!uD$!#9y+!u;&!#9y6!ttQ!#9y5h!#9yi6p+045p!&sk%43!#9y7!'3J,k!#9y3j!#9y<6!#9y%6!sP$42!#9y0d!#9y14!s;%!#9y<!&Nt$42!#9y;5!#9y]f!#9y=eO2SAG!#9y%G!#9yFfQ7:!#9iBHp!0d1%2QAG!#9i9f!#9iGm!#9i'!/54&AG!#9iN!#8Q&!#9i~!#9ig!#7T4Q!#7T4a!#98?R!#7Q4b!#7Q<R!#7Q4!sT$!#Ld/!t/1S!t/5c!#8+$I!t29S!t25!sW&J!#84~!#8X~!#8X1l!#7o'40O2SAK!#8X/:!#8X$L!#8X%kp!#pr-!#8l%!#8X+i!#8X$Mp!/?oB!#9D3p!#6vS!#8X$X!#6q%!#pT%W!#8X%F!#8X-M!uc/AKQ!uD$!#8X+!u;&!#8X6!ttQ!#8X5l!#8Xi:p+049p!&^z%47!#8X640!#8X+o!#8X3n!#8X<:!#8X%:!#7i$6!#8X0h!#8X18!s;%!#8X<!&?5$46!#8X;9!#8X]j!#8X=iO2SA!-^Q%AN!#8XFj!#KS2h!#KSDLp!/_A$O2QAN!#8h9j!#8hF41!#8h'!/>&&AN!#8hN!,L1%!#KS~!#KSl!#7-0U!#7-4e!#87<V!#7'4f!#7'$Pg03d]SAQQ!#70~!#70~!#70,!1Kv+43O2SAR!#70/=!#70$S!#70%!#kK'3lp!#7?'!#70+l!#70$!/+LAp!#7o0p!#7?X!#70$[!#5I%!'yF$3Z!#70%I!$C@6oQARQ!uA$!#7,+!u8&!#7,6!tqQ!#7,5o!#7,i=p+04<p!&Mc%4:!#7,73!#7,'42!#7,241!#7,<=!#7,%!1k|$49!#7,0k!#7,1;!s;%!#7,<?!sm&!#7,;<!#7,]m!#7,=lO2SA!0X%%AT!#7,FmQ7B!#6uBOp!/hx%2QAT!#6u9m!#6uG4!#6u&40!#6u&T!$CF~!$CF~!$CF4!}2%!#5g~!#5g?!#5^fn!#5^+2O2SAU!#5^/<!#5^$V!#5^%!#5Y2p!#N#$ip!/^YG!#5O`p+03!1fH$3Z!#3p%!#zU%Y!#5T%H!#5T6nQAUQ!u7,!#5W&!u1&!#5W6!ttQ!#5W5n!#5Wi<!#4%'j!#4R%!#5W52!#5W+1!#5W30!#5W<<!#5W%!#Do%8!#5W0j!#5W1:!s;%!#5W<>!sm&!#5W;;!#5W]l!#5W=kO2SA!'tf%AW!#5WFl!#E^2j!#E^DNp!,{]$O2QAW!#5g9l!#5gG3!#E^'!#?h%QAW!#5g~!#5g~!#5g+p!}=$!#5_~!#5_6!#5Vfm!#5V+1O2SAX!#5V/!-Fo$AY!#3E%!#5Q2p!#f[/1j!#D6$!#5[?!%MM$!#5[_p+03ZOOSA!#TJ$!#3|%!,n$$3X!#5c%G!#5c6mQAXQ!uD2!#5f$!uA&!#5f6!tzQ!#5f5m!#5fi;!#48'i!#4a%!#5f51!#5f+0!#TF3o!#5f<;!#5f%;!#4w$7!#5f0i!#5f19!s;%!#5f<!#E-%7!#5f;:!#5f]k!$JA$A[!#5i8jO2SA\!#5i%\!#5iFk!#5i2i!#5iDMp!%YZ$O2QA\!#5i9k!#5iG2!#5i'!#?s%QA\!#TIN]!#44%!#5l~!#5lOp!}>$!#5d~!#5d,!#5[]!#`;8p!#bY;!#`D~!#`D2!#Yg~!#YgPp+02<!x<~2!#:hi!206+3oO2SA!/[L/4!,En$A_!xO&!xJ3p+0!/^r&p+01h!#:h$!#g}?2Fp!#g}bp+03X!#IJ$W!x}&!/mX$3V!#:e%E!#:e6kQA^Q!uAB?{!u7$!zm3!t}Q!zm6k!#:ki9p!#f]&!we$6!#ye7o!#h3+n!#:k3m!#:k<9!#:k%!2S8$45!#:k0g!#:k17!s;%!#:k<!#;Z%5!#:k;8!#:k]i!#IS=hO2SA`!#:h%`!#:hFi!#:h2g!#:hDKp!0PK%2QA`!#:h9i!#:hG0!#:h'!$~G&A`!#IS~!#ISpp+02;!#5?x!#56f!#eG+3nO2SAa!#56/8!#56$b!~s&!#cL7!#56+g!#56$!/vFAp!#51bp+03!2Jk$3V!#3F%!$hZ%U!#56%D!#566jQAaQ!uAB!#56$!u7%!#590!u$Q!#595j!#59i8!#3c'f!#44%!#595n!#59+m!#593l!#59<8!#59%!$/1%4!#590f!#5916!s;%!#59<!#w5%4!#59;7!#59]h!#59=gO2SAc!#59%c!#59F!&L622f!#59DJp!0UF$O2QAc!#599h!$00Go!#59'!#?V%QAc!#59~!#59hp+02:!#51o!#5$fi!#5$+mO2SAd!#5$/7!#5$$e!~e&!#bu7!#5$+f!#5$$!#4{?!&?D$!#4{_p+03VOOSA!tS$U!#38%i!}e%T!#5'%C!#5'6iQAdQ!uDB!#5'$!u:-!#5--!u-Q!#5-5i!#5-i7!#3X'e!#4%%!#5-5m!#5-+l!#5-3k!#5-<7!#5-%7!#4?$3!#5-0e!#5-15!s;%!#5-<!#D0%3!#5-;6!#5-]g!#5-=fO2SAg!#5-%g!#5-Fg!#5-2e!#5-DIp!&KZ$O2QAg!#5-9g!#5-Gn!#5-'!#?N%QAg!#W'Nh!#51~!#516p+029!#5%f!#V?^!$I-7p!$KL;!~>%!#4M2!$IC~!$IC$!$Bv~!$Bv0p+028!w\^!#9Mf!$=z+3kO2SAi!#9M/!+vh$Aj!wo&!#Z^7!#9M+d!#9M$!$P8?2Bp!#9C]p!$cG'!#GO$S!x9&!-OF$3R!#9J%A!#9J6gQAiQ!uAB!z2%!u78!z5'!u1Q!z56g!#9Pi5p!$N|&cp!$OM$!#9P5k!#9P+j!#9P3i!#9P<5!#9P%5!#8a$1!#9P0c!#9P13!s;%!#9P<!#:?%1!#9P;4!#9P]e!#9P=dO2SAk!#9P%k!#9PFeQ7<!#9@BGp!12%$O2QAk!#9@9e!#9@Gl!#9@'!#ry%QAk!#GH~!#GHPp+027!#4OT!#4Ff!#b>+3jO2SA!%X;/4!,-k$A!%X;&!#`77!#4F+c!#4F$!#4A?2!$n},p!#4AXp+03!3,Z$3R!~J&!%TZ%Q!#4F%@!#4F6fQAlQ!uAB!#4F$!u7=!#4I$!u4Q!#4I5f!#4Ii4!~s+b!#3D%!#4I5j!#4I+i!#4I3h!#4I<4!#4I%!$p%$40!#4I0b!#4I1!xh$b!#4I=!$^d%0!#4I;3!#4I]d!#v{%n!#4L8cO2SA!1{$%Ao!#4LFdQ79!#4LBFp!1:1$O2QAo!#4L9d!#4LGk!#4L'!#>e%QAo!#4L~!#4LHp+026!#4DK!#4;f!#aC+3iO2SAp!#4;/3!#4;$q!}x&!#_97!#4;+!0OO%!#46?!'/T$!#46_p+03ROOSArp!#4/$!~?$!0HH$3P!#4>%?!#4>6eQApQ!uDB!#4>$!u:t!#4A5e!#4Ai3!~k+a!#3<%!#4A5i!#4A+h!#4A3g!#4A<3!#4A%!}[%3o!#4A0a!#4A1!~#$a!#4A=!#BS$3o!#4A;2!#4A]c!#Ad=bO2SA!1z:%As!#4>Fc!#T62a!#T6DEp!';v$O2SAtQAs!#4Q9c!#4QGj!#4Q'!&/4&As!#T9Nu!#4Trp+03K!#4LB!#SM^!%0P7p!#^2:!}a&!}\@!%2d[!%0qJ!%&<lp+03J!v|:!#88f!${C+3gO2SAv!#88/1!#88$w!w7&!#W$7!#88+`!#88$!w<@!/Sh$!#8-Zp!%K<'!#EM$O!wM&!/ry$3N!#85%=!#856cQAvQ!uAB!yR%!u7~!yU2c!#8;i!#CX$p!/0W%3n!#8;7g!#8;+f!#8;3e!#8;<1!#8;%!/QH%m!#8;0_!#8;0!wG%_!#8;=!#9&%m!#8;;0!#8;]a!#8;=`O2SAx!#8;%x!#8;Fa!#8;2_!#8;DCf~!#6g$yQAx!#889a!#88Gh!#88'!#oa&Ax!#Ec~!#Ec0p+03I!#4#0!#3vf!#^|+3fO2SAz!#3v/!1\z$A{!}[&!#\i7!#3v+_!#3v$!}`@!,73$!#3q_p+03O!#3v$N!}n&!&?8%M!#3v%<!#3v6bQAzQ!uAB!#3v$!u7~!u7$!#3y/b!#3yi!~K,!uB$m!#3y7f!#3y+e!#3y3d!#3y<0!#3y%!$$x&!#3y0^!#3y1n!s;%!#3y<!%E2%l!%XI;o!#3y]`!#3y=_O2SA!-+n%A|!#3yF`!#3y2^!#3yDBf}!#3y$}QA|!#3y9`!#3yGg!#3y'!&em&A|!#3y~!#3y$p+03HQAQ!#3hh!#^F+3eO2SA~!#3h-3oO1O2SB0!}M&!#\07!#3h+^!#3h$!}R@!'vh$!#3c_p+03NOOSB!#3\&!}`$!-BB$3L!#3k%;!#3k6aQA~Q!uDB!#3k$!u:~!u:/!#3n'a!#3nh!ur$!~@%!uE$l!#3n7e!#3n+d!#3n3c!%e9<o!%e9%!$x8%k!#3n0]!#3n1m!s;%!#3n<!#AX%k!#3n;n!#3n]_!#3n=^O2SB2!#3n$B2!#3nF_!#3n2]!#3nDAf|!s~$B2!#3k9_!#3kGf!#3k'!#>K%QB2!#QxMB3!#3nRp+03GQAQ!#Q4W!%nd7p!#[0:!|{&!|v@!%px{!#Q@7!%h_Kp+03F!vD$!#6rT!%_l+3cO2SB!%t[0m!#6r$!vW'!#S~7!#6r+!/_L$!v\A2:p!v\cp+03!/\0$3!/\0%!,@/&J!#6o%9!#6o6_QB4Q!uAB!xr%!u7~!u7F!#6u6!sB$!#6xL!sy$lp!-Zu%3j!#6x7!/W^+3b!#6x3a!#6x<m!#6x%!$jw%i!#6x0[!#6x1k!s;%!#6x;!#7g&i!#6x;l!#6x]]!#6x=\O2SB!2kd%B6!#6xF]!#6x2[!#6x@f~fz!#6u$6!#6u9]!#6uGd!#6u'!1xn&B6!#Cblp+025QAQ!#3;M!#\$+3bO2SB7!#3;/!1;_$B8!|x&!#Yg7!#3;+!/h3$!|}A!{g%!|}`p+03K!}&%J!}&&!'$W%I!#3;%8!#3;6^QB7Q!uAB!#3;$!u7~!u7U!#3>-I!#3>L!$wn'2!uQ$i!s|$!#3A/p!+\s&b!#3D+a!#3D3`!#3D<l!#3D%!%LZ%h!sw$!#3G-Z!#3G1!}~$Z!#3G=!%-l%h!#3G;k!#3G3!sJ42<Q!+}D1!#3hJ\!#3h=[O2SB9!#3h%9!#3hF\!#3h2Z!#3hA}fy!#3h$9!#3h9\!#3hGc!#3h'!#>N%QB9!#3hd!4O&$3d!4O&$3d!~v%!$P~$!#3iB!#[s+3aO2SB;!#3i/k!sq%<!}N&!#YZ7!#3i+Z!#3i$!}S@!{<%!}S`p+03JOOSB=p!}L%!}[$!-DP%H!}[&7!#3l6]QB;Q!uDB!#3l$!u:~!u:/p!u7H!#3l-H!#3lL!$vC'2!uQ$!~a$7!yB&f!yB&!&fa$B>!#4%17p!#3v$!#4%&`!#4%3_O3O3SB?!#4+8k!#4+%!$p\%!sz%!#4+-Y!#4+1i!s;%3SB@!#4/;!#A?%g!#4/$SBA!#425j!#422SBB!#455;!#45Z[!$14$BC!#488ZO2SBD!#48%!0q`$O2SBE!#4;?[!#4;2Y!#4;A|fx!#4;$DO4O3SBF!#4>5[Q1ZQB>!#4?Bb!#4?'!$wU&BD!#4?4SBG!#4BJp+01!%#b-!#3w&@tQ@t!{//G!{/M!$v`'!&Sn%p!,5l$!{/$e!{/&e!{/%H!{/26p!z|$!&ShJ!sY$!zf/!&Sk%!&SY/wQ@x!yj6:!yjO2!,97%p!&Z>$!09e%!'s\-!&SG$!&Rw$!&Qs;QBH!xP&!so%3Q!&Q9Dp+03\Q::!#8X2!&FL+3_!0-G03iO1!0-G&!#TD8!#8R+!1tW%!&\V?!w\%!#64Zp!&rs'!#6>$G!#6>%[!x2%F!#6>%5!#6>+SBIQBI!z;/F!z;M!$oe'2!ua$!y9$5QB:O;SBJ!z&05p+03_!#63+^!#63'p+!&^J']!#C9$SBK!zN7i!zN&!$cW%e!s}$O6SBL!zQ,W!#691!tJ$WO3SBMQ!#69:!#7-%e!#69&N!#695h!#694O!{M69!{MKSBP!{P3X!{P+X!#5r'QQ!#6['Y!#6[%RQ!#6[7XO2SBS!#6[%S!sg+TQ!#6[>Y!#6[2WO4SBU!#6^?zfv!}<$B!&h-$BV!}46Y!}4$:O1SBW!}7$SBX!uY%3SBY!#6j$!xe$!#6m/`!#6m'!#ja%QBSO2SBZ!#6p4[O2SB\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBfO2Q4\Q3SQBIO2Q::!{X-Bfp+0!/_`$BJQBeg03e7SBg!{kAg03fS!sD,4LAWSO3SBhg03gh!s?6ip,8GS_FRAMEp,8ACI_FILEp,7ACI_BUFp+!$yL2!|j,!$Y<+25Q!03-63_!-8I$Bj!s3$!03-<3iO!-XA%Bk!s;13JO2SBl!03-+BmQ!#3c$dQB!$lZ52op!'?-%!'X>%fif!~p$4fjg03i:SBnQBm!u//[p!$Ni+@!s_,!03Y+?SQBjO2!,wd%_Q?Q!{4%o!{b$!sI+k!sI$QBl!sG+p!03;$Bq!-\vR3hO4SBrO2SBs!-\y1BsO1SBtQ1sO3SBu!-\yBBsQBt!-[h%BtO!-\y-p+01JO4SBvQBuQ4^QBCQ!2mI'[!wW+w!-\r:2[!sR-!-\r,!3PY%!-\r+p!,@/$SBxQBw!-\u>jO4O1SByO2SBzO1SB!-\x,B!-\x$B!,q`%!3QC$!sC$!tC%!/3D$B}!-[]@lO4SB~O2SC0O1SC!3T{,C!$'4$C!3V5+3dO1O1SC3!sK,!s>-O2SC4!-]a1!#~U,p!$7-+!#~X$1SC5O1SC!-\x,!s7%7O2SC8!-\{743O!-=?%C9!s]'!s>'O!/3w545!sV+:O2SC;!#88-SC<!-]8%!3@y$SC=!se%!w@%!-]83!3?s%C>O!-[D0C?!-];74!05<'C!-[P&!s>+O!-];54!05<9CA!03I-3jO2SC!3Ja%C!-C/$eQCBO!-]H9lO!-]H7CD!-]H'!tF%oO2SCE!sg'!s>'O!1i-5!|b%!sV$F!s|3G!-]b'4:!sL+H!-]b14!3@c,!/4L+!s}+O2QCF!-N{,CI!-]q'!tI-J!1i-74!1kJ'CK!#<Z$CK!-^$0CL!-^$'!sS-M!03o74!06X'CN!#4y$CNQ1!-OG-CO!-^:'!sS-P!-^:44!/87&Q!-OV,CQ!-^:'!sF+SCR!-^:44!-b3&!s5,!sk,S!-^:-!sP+SCTeSCUQCT!1h}-42!x}&SCV!1h}443O2SCWQ!/5%-CW!yU&Q1r!s3,!tL,XQ54!s>'SCY!1h}:44O2SCZ!sM&[!wb&[!-^y0C\Q57Q!sL+]!1h}:45O2SC^!sM&_!wa&_!wa2`Q5:Q!sL+a!1h}746O2SCb!-_F3CcQ5;Q!s?&SCd!-_F747O2SC!3c%$QC!sc-!-[J&!sB&SCgeSChQCg!-_F'4F!~z+i!-_F14GO!/5k5!s<%q!wO'!s:3!tJ,j!-_d'!sE+SCk!1hw74H!sG+l!wW&l!#4//SCm!-_s'!sS-n!04}74I!sG+o!wX&o!wX2p!-`,'!sS-q!-`,44!07r&!wY0r!-`,'!sF+SCs!-`,44!/9g&!s5,!sk,t!-`,-!sP+SCueSCvQCu!-`,$4B!#89%w!-`,-4CQ!/6C04C!-$e'r!s5/!t=,x!-`A$!s@&SCy!1hq44D!sB&!'#>%Cz!sl&!sj'{!-`N$!sN+|!05644!1jq%C}!w@&}!w@2~!-`[$!sN'D0!-`[14!07`$!w6/D1!-`[$!sA&SD!3RI24!/9`$!s0$!s\,3!-`X'!sF&SD4eSD5QD4!-`X'4R!w>'D6!-`X14SO!/6d5!s<%!{d+!s:1SD7!w9-D8!-`y'!sH-9!1hk74T!sG+:!wC%D:!{g1D;!-a3'!sS-<!05Q74!1k9'D!/_'%D!0=f1D>!-aE'!sS-?!/7?44V!{g6D@!-aT'!sF+SDA!05N44!/:c&!s5,!sk,B!-ac-!sP+SDCeSDDQDC!05KC!-K?E!/i2:!-4FE2Q1IQ?QO2SD!-^j&?RO2O3SDF!-Ii,BQ?3O3SDG!-5J&:2O7!0qTIDH!-I%&!/e5&0!/e5&DI!#L++1pf1!#Nk$DJO2f!#Aw-!06h+DKf!1#t%4O!u,$!s0$p+03!w9$!/]c,!sx$p+04N!s{&!0?q$!s8%!#M5$!06-~!06-~!06-~!06-,Bp!06-3!#Ng$!#M\$B{Q!#Ly/B}QC1QC2QC3QC4QC6Q!#Jr1C9QC<QC=Q!#I61C@QCAQCCQCDQCEQCGQCHQCIQCJQCLQCMQCOQCPQCQQCRQCSQ!#BC$CVQCXQCYQC\QC]QC`QCaQCcQCdQCfQ!#><$CiQCjQCkQCmQCnQCpQCqQCrQCsQCtQ!#9v$CwQCxQCyQC{QC|QC~QD0QD1QD2QD3Q!#6F$D6QD8QD9QD;QD<QD>QD?QD@QDAQDBQ!}}a!/z,E!/s0+DM!~R`!~1%!-@G+!}{ON!}{-If0O2SDO!|y-^f!#T\%DP!}s=Qf!1\t&!#Gb$Y!#YU&DR!}I$!s=,p+03W!~06!s`'XO!t='SO!-@3/!s@$!sz%T!~E~!~E~!~E~!~E5!/hq+BoQBq!/hq%BmQ?QQ?RO3e!#\r,V!#\r1T!#7i$U!#\r,V!#\r/!sG&V!#\r$DW!#3R~!#3R~!#3R~!#3Ro!#>QnTO2SDX!s4'U!#>Q$YQ6@Q!#>CXZ!uL&!#>1+VQ!#>#>[!#>#-T!#>#>VQ!#=r0T!#=r~!#=r~!#=r~!#=r1!}K$!}F~!}F~!}F~!}Fs!#=EbY!#=E\\!|}'O!|5-!#=1=]!#=1$DR!|N$!#<wAVQ!#<e&DT!|~~!|~~!|~~!|~5!#<S+DUQDW!#<S,TQ?UO3eO9Q4\g03jYSD^Q1Tp!$6&&p!+eU%25p!&Y0$g03kcSD_!#sG/p!#un/cp+03CfU!#sN61!61Y:!s+;!s/'20!-co3D`!s,%a!s@5b!#d@$Dc!#>p0Db!#>O$d!#>p+Dc!#>p-!sG'e!#>p%f!#>p~!#>p~!#>p~!#>p~!#>p^DbO2SDg!1_a$Dh!#>h\i!#>h2Dc!#>h?j!#>h,Db!#>h=Dc!#>h0!z,%!#>h~!#>h~!#>h~!#>h-e!#>h~!#>h~!#>h~!#>h~!#>hVh!#>h\k!#>h2Dc!#>h?l!#>h'Db!#>hBDc!#>h-!|~~!|~~!|~~!|~4!#>h,dQDf!#>h+!#<A$!#T=-!#=a88Q1NQDaO1SDm!#=+2n!#=+%o!#=+1n!#<c$p!#=+,o!#=+/!sG&q!#=+%r!#=+~!#=+~!#=+~!#=+~!#=+_nO2SDs!#=+%t!#=+\u!#=+3o!#=+?v!#=+-n!#=+>o!#=+1n!#=+~!#=+~!#=+~!#=+2q!#=+~!#=+~!#=+~!#=+~!#=+Vt!#=+\w!#=+3o!#=+?x!#=++n!#=+Co!#=+/n!#=+~!#=+~!#=+~!#=+9pQDr!#=+,n!#=+HNQ!#<|4y!#<|%z!#<|1y!#<[${!#<|,z!#<|/!sG&|!#<|%}!#<|~!#<|~!#<|~!#<|~!#<|_yO2SD~!#<|$E0!#<|[E1!#<|3z!#<|>E2!#<|-y!#<|>z!#<|1y!#<|~!#<|~!#<|~!#<|2|!#<|~!#<|~!#<|~!#<|~!#<|U!|}%!#<|WE3!#<|3z!#<|>E4!#<|+y!#<|Cz!#<|/y!#<|~!#<|~!#<|~!#<|9{QD}!#<|,y!#S&K!#=,'`!#=,0!#=3%E5!#=3$E6!#=30E5O2O2SE7!#=3+E6!#=3-!sG'8!#=3$E9!#=3~!#=3~!#=3~!#=3~!#=3^E5O2SE:!#=3%;!#=3\<!#=32E6!#=3?=!#=3,E5!#=3=E6!#=30!z,%!#=3~!#=3~!#=3~!#=3,!}C$!#=3~!#=3~!#=3~!#=3~!#=3S;!#=3\>!#=32E6!#=3??!#=3'E5!#=3BE6!#=3-!|~~!|~~!|~~!|~4!#=3+E7QE9!#=3+!#<A$3ep+01hO?p!,6/&Up+02T!$q3$g03mBSE@p!%>U&!s=$GQ2oO1SEA!5^Z$!s@%fQfYfUfMfefafIfEObQ::QBKQBdfk!s1$LQBcg03nNSEB!%%,1p!$x[&fp!$v|/!$vM%!$wF'Bp!$w/4OAQ::!%%R,Bbp+01n!tA$MQBag03odSEC!6ee&!%%m/p!6'+$!|k2!/{3%!/b?`!1Ez$2Q1I!6k2'2SED!/bAGED!sc,@0!36v'!/b0<!$Z8,!t:'!s6$!ui+O2O2f!4]i$PSEEO6!v>$PQB`Q!%+`$BNQBOp+01o!%'g%f0O2i3O1WpB013Oi3P3_H!/?k$Pi3Q2_H!s2$Q!s+$<!su$QQB_!#7~O!$um'c!#Cl$F!u;'k!s>1GO2SEH!$up2!0\M/!%y$&!%hZ$1SEIO1SE!v4+kQE!3b3$EK!$wt@nO4SELO2SEMO1SEN!sg-M!sg%O!#9s~!#9s~!#9sTQ:4Q!2Lk/2H!%7F$Hp!-PO%2<!2Lq62!+%Z$!s0$!%0w%!#AJ~!#AJ~!#AJ~!#AJ,BRQB^!vs$!s4$TQB]!|XPEFQEHQEJQEKQENQ!zc~!zc~!zcZ!$ZDX!01:;:3O7SEP!#At'EP!#A-BSEQ!#6D%3z!#@n-SERf0!%9w'3HO2SESp!+Lw%B!/qh-!%:E+3GO2SE!'iI%E!'iI&SEU!|O~!|O~!|O~!|O2VQB\Q48!-RG43gO4SEVQ?hQ!%=};Zf0!%=i-|O3i3R1lpB013R!5k';2YQEV!s^,SEW!sN+1jQ2`Q2aQ2bp+03hO2Q2!7:k%Q!7:f5!tR&!2Iw%2XO4!%6^'!4:-$1O!4Ph$SEX!t&$!5yu%3gQBy!66iBp!2H@$!yy%f!yd$YO4O2O!7;l%2uQ13f3O2SEZp!%r~$!%El+:!0I{%d!5y72@Q!2gP&f4O2SE[!5yA0SE\O4!4:6-5!w]3mO4SE]!u^26O!4TYKf9O2SE^!4aj=SE_!s\57O2SE`QAy!%_n%!}4,f8O2SEa!}1&a!}1+bQ!&P{K4!xu$c!y&/d!%DP+At!t7&!u0$eO4O3i3S3HNRpB113Si3T2EP!s2$Ti3U2KD!s2$Ui3V3INE!s3$Vi3W3NC2!s3$W!s+$2i3X4HRES!s4$Xi3Y2HK!s2$Yi3Z2EG!s2$Z!v:$@!zX3g!zXFYQEW!zY'W!zY3!|X3QBr!uu,!x<'!zq/f!%<T5i!6>qFp+01Z!{-'!%XSA3!'Za/!6?G&!{V-!%fPA3!'j4/!$Nv$[!{~/9!{~&c!{~=!%tEA3k!tq2!|N0!|K0!sp2^QB~!#4],B~!wX@_QE]!wX5!|nE!sm2!+X[240!u5/SEf!4Y~9!}A%!t+C`QEL!ts0A}!}V4!sY2!&Ir23o!vn1SE!'16%E!'16'Ef!vp+4!7Jb+0O2SE!#8k/Edf0O!4Hu%!~[=e!v033!tO/!sh$!|{144!|{Fff!z/'2d!#8U32!#8U'i!{2%!#7X$!u_$!|q,44!|q547!|qKhO4QE!7fh$3!{V,F!{V%40!#8V=5!{'3SEjO4QE_!#8V-7!vT3!-~O$!#6d$!y9'E^!&5-/Pp!4`w$!ta%!wV+f:!&5]8Qp!-#a$O2SE!6u,&:O2SElO4O3!#6^$!#6p$!#6Q$!#6d$!#6P,X!#6V$!#6B$!#6<$i3[2E!1b_$[f1!vO$!tz&!%LV$!y99!+=K248O4SEm!%V=2!2jE%4SEn!yK59!yKFk!sn&!sp$O4SEo!yZ'i!#7V3!sP%!'=M$!~m'SEp!#5r-!sI%5f4f!67J$Eqp!$]D$!y|09!y|6<!y|Km!#7o'!t;%6f5f4!t;%r!z:3K!z:&5!#6j=!sl%7f6f5!#6K4SEs!7CB%!u{1!&ac$!#5jN!s^%;f:f9!t{%t!#?f?u!#7k-!sb%9f8f7O4SEv!y23!+gU+!#5J,!s[%:f9f8!t?%w!#5'%w!#@-'x!|H0t!{q0U!{v$!sN%y!62N$!wI$!zt?3!#C124CO!%mh3f0f<f;!ys'!zn/DO2SEz!zqC36!sn&1f=f<O4!zn&34!}Y$!zJ42f>f=!{:'6!zG2!%Tf54!6N3+SE{!zJA2!wU$|!w703f?f>O!#>w'!zJ,U!zJ&?!zJD4f@f?O!#=o6!zG55fAf@!zGV8fDfCO4SE}!#<l@!zD46fBfAO!-xO24IO4SE~!zD;7fCfB!zD$F0!zD%F!7Zg&!yc/E}!sV%!#7=2_p!32q'F1!u,$F!%>t$!#7/HZ!#6{$i3\2k!#bf$\!{%=!uP4BO!%uk6f;f:!{&7C!#6rD35!sl,!{p%!{$&3!{$8Q2b!{O%SF!6wm$25!{+2B!{+6E!#6MI26!#6M0Q2b!|?%SF!{&6T!{&&>!{&CQ2b!{n%SF5!{-GQ2b!{[%SF6!{2SQ2b!yu%SF7!{3QQ2b!|M%SF!4eI24HO4SF9!{7:Q2b!{m%SF:O2SF;!{;&!6O/'!3,25p!/Qz&Z!{/%<!#>F+!yY1K!yYF=!tV,0fC!yY,!#6V+!{C8!/Kp24LO4SF=!#H\,F>!t$,1fD!su+!z&'!6Q+54M!z&K>!z&52fEO!#M|7!sH+3fF!#7e&?!#M^-]!zJ&G!zJG4fGO!#M@A!sR+5fH!#564PO4SF?!#AG6Q2bf6fI!#7&TQ2bf9fL!s_$!59u>!z>:7fJ!#6P$@!z;&@!#6P5!sT+8fK!&UR:gp!'>V$O2SFAfKO4SFB!#6\/U!#6b,W!#6V,!#6b$[!#6b$i3]2p!#6\$]!{83J!{8F<!tk,F<fB!{9,:!{9A=!wp3K!#Pl/FCQF2!{&2I!{&6L!{&K=!{&4!vk0`p!30R%2SFD!|N$!{B>!s`0ap!3'Z%2SFE!{|%!|B%!{Z-!1&7%4F!{ZF!t'0bp!4cj%2SFF!|_%!{rG!sj0cp!&qO$O2SFGfG!|25OO4SFH!|2:!sq0dp!3:U%2SFIfH!|JPFB!|>X!tN0e!w7$!tN%J!}r%SF!%hD%FK!#7k'\!v/Af!vx$!sl%L!}D%!{f$S!s+$U!s+$V!s+$!#{Q$!sD%X!s+$[!s+$ZfCf8f6f7f4f5f3f1f2f0O>!sl-V!sr-W!sf-!sr%Z!sr%f<f7f9!sp$5!#N^$f1!82t$!u60!'[v$O4SFM!uG9Vp!4{M$O2!v[&FMO2SFNO4O3e!t9$T!tiLY!to/i3^2n!~{%^!s+$]!s+$\!#Qu%3i3_6h_kindi3`3h_pi3a3h_n!3@,$A01013113_13`13af0f:f9f7!ug$4f5f2f3O!1Yd$!#nh$A!tt-T!tt-!wS;!tz'!&7O%!#yv$!v'$\p!0O+&Pp!'rm&Hp+01AfufpO?QBUfY!$%J%YQB[!#M=%4Q!s+$Rp!&>p%!&'1&FOQ!#MU$1I!7dN$Y!{,&6!#Mv&x!sY$!$/F-SFP!s[+!t#0ZO1Q1WQ2o!s_$o!0qn+?J!#4i$f0O3!t-&9SFQ!s{&eO1O4!&<K$0!sD%31g041ESFR!ss&!sR+dO1!#5_51e!se$!uI&S!u^,O6!tu6Y!tu/!t$/!sh&QFP!$2k%!wB$K!skJQB:!si+!sc$O3e!s_&FO!s7+BXQ6l!&/`'!wM&O!w4'1eQ!vx&@p+03]!&/Y'f!+,g+]Q!,d^4i3b2hn!vY$bQ4\Q1@!s`+!v;&!sa$\Q!&0-3!s>$`fmO6!1-k$!s$_!tN$Qi3c3KL!0cg$c!5c]$n20!tD%1012!tM&!sF$0i3d3KT!~%%d!sSEe3KDg!s3$e!sSEf3KOw!s3$f!sS+1!sS;g3KOb!s3$g!sSEh3KA!w4%h!sSEi3KSc!s3$i!sSEj3KB!#wR$j!sSEk3KAr!s3$k!sSEl2K!#4$$l!sREm2K!$5%$m!sREn3KF!x-%n!sSEo3KCf!s3$o!sSEp3KP!x[%p!sS=i3q2SIpB213qi3r2WA!s2$ri3s4STA2!s4$si3t4FRM!s4%tQ:;eO4O5O8Q9zf9O6!3f+-!3cw&9|Q:8O6ei3u3STF!tV$ug041aSFTp+02^Q!4vHs!&S-$lO1Q!3bc$p+!3bHQOTeOdi3v3HN!ve%vf0!#O6$!#3x$b!4{M'!1fx'!$Vd$2O3!s9,aO1!#g3$!&5n0\Q1I!sK,!$:-$FUO!2N#&1QFUO3SFVeQFVQ!2@S$!2?A$<_Q!2>^/!2>L1<dQ!2=i1<fQ<gQ<hQ!2<61<jQ<kQ<lQ<nQ<oQ<pQ<qQ<rQ<sQ<uQ<vQ<wQ<xQ<yQ<zQ<|Q!26,$=0Q=1Q=2Q=3Q=4Q=5Q=6Q=7Q=8Q=;Q!23#$=>Q=?Q=@Q=AQ=BQ=CQ=DQ=EQ=FQ=HQ!2/9$=KQ=LQ=MQ=NQ=OQ=PQ=QQ=RQ=SQ=UQ!2+&$=XQ=YQ=ZQ=\Q=]Q=^Q=_Q=`Q=aQ=bQ=dQ=cQ!$1[W<:!$1<'<:!$1<BQ1IQ2vQ3x!$19-f0Q=hfZ!$0~'!#Ej$<R!$:/~!$:/~!$:/~12~i3w6heq_k0pB213!s`$30Q2veQ2v!1x;%=j!{y$!1;?%p+02!3dx%o!7I1$p!#B$'4;g0436SFW!|M,Q1lQ<!4{P$FXQ4;!so1!|x,!&;/$FY!t#&!sG-f!0yl%i3x1!#:-$x!}j7FYO2SFZ!}^&2QFYO3SF[eQF[Q4U!tE0f!tE,e!tE%\!tE&SF]!sJ/!u?+eO1QFWQ4D!t|-2SF^O2SF_O1SF`O2SFaO2Q1\Q!sj/^QF!tG%o!to&bO2SFcO2SFdO2Q4ZQ!#Cc%\Q!6sA+!s4%Q1Ig043M!4B8$0O2O!66a$!6qE%QF]QF]!us']O2QFaQFdg043kSFe!s~'!s%/^!t20!s19^!sS&!$Ov%4!#D=$!s1$54Q1^!tY&4O2i3y1m!wV$y!w\%p!0pC&f!sd%!s1$O2QF`QFcQ4[!6v,+!#6a%k!tS:4;!#7-'!xk%!uh'_QFcQFe!6u'$!su/g045XSFf!s}'kQ1^g0468SFg!x1/\!vN'\O2SFhQF^QFb!sx8Q!ss1QFg!xl$o!th'!zb$!xz'QFYQFZOBOBO<OBO<!17BH!s+%!1z$1k!$LS-2!&U/$2jO3SFiO3O1SFjO!&D`,Fj!$TT$!$LP>5O4SFkO2SFl!sa0!8\M$!&Cz6!5+1+F!6rs&!s>+!&A~$5[!#6s'000SFn!&C]%!%r2%F!2Mq%!s9$!&C]43!&0~/!sj'p!&CZ7!2P+'SFq!#V`&!s>'!&CZ6!1wx$!&CZ4F!uU$!2P,%SFs!#8h&m!&CM:3O!&CM7Ft!1yo+!1y3'F!uV+!s>'!&CM$>E!sb1v!1yo+!1y%'Fw!1yo2BO!&C3,:pO2Q7q!&0~,Fx!1yo+!1y0'Fy!2PJ0!'dq%:s!sE$!#{#'Fz!1yl+!1y0'F{!&Bj/<{!#4u$<{!&0Z0F|!1yl+!1y-'F}!1yl5!1y-+!&0Z+F~!1yl+!1x|'G0!1yl5FO!&BX-3F!&0Z,G1!1yl/!sP'SG2eSG3QG2Q4}!1y4'G4!1yl,6Q!&BA';0O2Q8!&4p-G5Q54!1y7'G6!&B1/!1y7$dQ;4!&Aq0G7Q57!1y7'G8!&Aq/=:!vb%=:!vb1G9Q5:!1y<'G:!&AY/!1y/&!vT-G;Q5;!1y+'G<!1yl8>O2SG=!sc%G=!sc,>!vL&!sB&SG?eSG@QG?!1yl+!1x~'GA!1yl2N!zE,qQ;@O2Q8G!vS/B!1yl+!1y,'GC!2H=0!6q#%;C!&830GD!1yi+!1y,'GE!&83/=!2P&%=!2P&1GF!1yi+!1y''GG!1yi5!1y''!vo/H!1yi+!1xy'GI!1yi5!&;x'GJ!s8,!sn,K!1yl/!sS,LeSGMQGL!1yl%!1y0%GN!1yl/J!vw'sQ;OO2Q8W!vw/O!1yl%!1y5%GP!2Ox0!/|V%;R!&@D0GQ!1yl%!1y5%GR!&@D/=T!vm&T!vm2S!1yl%!1y8%GT!1yl2M!&@73G!5&#&!1y0%G!5&#3!5'{$SGW!y4%!s_+!5&#,!sI'YeSGZQG!5&#,!1x~'G!5&#3Z!zR0_O2Q8i!vY/\!1yl+!1y0'G]!zR1bO2SG^!va$b!zU2_!1yo+!1y3'G`!zU09!6x@%9!6x@0SGa!1yo+!1y@'Gb!1y@,N!va0c!1yo+!1y6'Gd!sU,=g!sD&^!z4/e!1yo/^!s_+feSGgQGfQ!#@M'!$iZ3iQ1IQ!4bu$rO4SGh!&4F`5Q!3/M-!#Nu'!$~&F!1M['EO3SGi!$~,$GjQ!1Mw/!s/%E!s/'UQ;!8_&$3!$j:&!1b3M!v4,!xq$!#L+$!1`W&!4c;$G!3dL$SGl!&4x%^!1aU$1of!'0-'!wK%pB!1`22f0Q?9!#Jq'3UO1O1SG!wh$VfZ!$d^'1!#KH+3UQ?9O!#LX-3UQ1^!sm$^Q1oQ=h!tC'!#Qm~!#Qm~!#QmUi3!6N@$!vO$3!#Qj$!#Q|G!w%%!#Qt'!w/-2dQ!#Z[$!#Pa+dQ1kQFX!#Pb$eQ=ig046[SGnp+02cQ<TO2O6!sj1f1!si&SGoQ=jO2!79g&!2w;%;!sW%Go!s=,O2Q!3zZ$?`p+02k!4,k$eQ=kp+02=fqfp!%5<+=mQ=!&Tp$p!+Y\%2eO!zT$!%`a,=m!1PC,!sI-!%`c%G!%`c1Fh!#Rh%3QF\O3SGseSGtQGs!&li7?iO2SGu!&lV1GuO1SGvQ1sO3SGw!&lVBGuQGv!#M6%GvO!2JQ/PO4SGxQGw!2JQ+!-'B%!2JQ'bO!#J\%Gy!2JQ;b!sR-!2JQ-bO!&l]0fhO4SGzQGy!&lZ/@!,gY$G{O1SG|!#8_%1kQG!3E8$G}!#Ne%dO!2JA0!#UE$G~!#`T&!2JG&!2QK$H0!sp,!s>01O2SH!7B|3l!#OH/!855%!+^a$1SH!s'$4!sw,H3!tJ$H5!#Nh/FmQFnQFoQ!#ML1FqQFrQFsQFtQFuQFvQFwQFxQFyQFzQF{QF|QF}QF~QG0QG1Q!#G[$G4QG5QG6QG7QG8QG9QG:QG;QG<QG>Q!#D`$GAQGBQGCQGDQGEQGFQGGQGHQGIQGKQ!#A%$GNQGOQGPQGQQGRQGSQGTQGUQGVQGXQ!#=|$G[QG\QG]QG_QG`QGaQGbQGcQGdQGeQ!#:c$;gQ!3_70!7Mj$!$xY,U!$xY/S!$,j$T!vb%!vN%6!&xM%V!3_7,VO!3_70?5!sK&U!3_70U!#7m$!$tt~!$tt~!$tt~!$tt'!#6k&::QG!%cQ4!#3p$!~O%!}=%G|Q!|m0!|[+H0QH2QH4Q!{I~!{I~!{IY!3_CT!2+x<;rO3SH7!3]`&jQ!3^V2!3^@4;qO1!3_\'H7Q!3]?_?!3]?,?Q5n!s,%!2+:53!s6&;!4qL1!sU,!sO&!s6+jQ1If?O2!t2/!s$%!3]I:!t[2!sC-;w!sC8;x!t'3!2-n';zf?Q!3\OJ!2BKD!%F~:!3[NU9d!3[;g!3ZMJ!3Z=>!&8k$zO1SH8O!#va$!3Z&O!%5kF!3[:'8Q6GO1SH!%5s$H:!#KD2!t2X9Q64Q!srL!21dD!3ZeD!3Z8D!3YcD!3Xx[<:Q<C!u^E!3W^D!3V{D!3VCf!3UnD!3UAD!3TS[BO6Q!3SbH!24Rp3!$8/$!$32$!1V%$!1V=$!1VQ$8i3{5__x1!sA%{!s_$O!s2$9!#9PV!3SA6?!3SAE!sJ3!3S56?!3S57!3Q0+7f?O!7'N,5!&m/&H!#xx%f@!3Sx&!sW&!40=$SH<Q!1^Q$@!#T{&f:!3S>$?O2!#[4'f:O2SH=fIO2Q6c!sN&C!3S>$>!s_+C!3S>$DO2Q!3R`+pfA!3S4+!3TL$!tN$!5e_$!sL'^fA!s^$!#Po$pf!#co&Q26fR!t,+3JO2fBO!#mb1!s+~!s+'!#WP1!s+$!3S4c3{!sV$!3S:/H6!v,$cp!'{?$!#by%!s@&2!2}}/`!#]L&H>!#b@%V!#b@$!#mV'!sH$oO2SH?QGm!3S=%[O!3S=,!sH,@!3S=%[O!3S=&`O!3S=7!tE'!#c$%!tB%fc!sD/!t%'!sF$!3S&&f_p!'P[&9p!+Jj&Fp!+vc&Rp!4X|&cp+!4V'-jp!1K^&lO!#JS$!#K=-!vJ'_O!2&G7_!3S+,!#KO~!#KO~!#KO~!#KO5!%Qo+GpQG!%}z&!#Yu$eQ=l!3S2-!#Z''O4f0!s:&{p!$'8$!#TU&!'A>/2!5EA%!+@p&1Gg047gSHAO1Q1EQ1IQ1!9i3&!s-&2JQ1f!$O=$!s{%f1f0!'pM&1f!$OY&O4!s3&Q1^f!$9U%f2!#Q|$!$~X$SHB!~-%SHC!s|/f1!sb%4f3!#c5%!sb$!%iy$!9LP$2!t7+!tQ&2f!7>S$H!9l5&HEQH!#tf$f!$Q=&!s|%6f5Q1^f4!s|&!#S^%!$y9$!sb%g048!tY+f0O5SHFf1!$EB'00120!$?e&|3cs!$Ny$|i3}3cs!1hz$}i3~1!$O]$~!s+$yi404segspB0140SHGQ1GQ!w+>HCpB113|!s+$}!s+$~!s+$ypB1!sh$Hf0Q1gf}p!1wC'Q7Of1!'_\$!xi%!sB-O!9>d&}!#a3%h!#Zt+g!uz%Q7O!$XH$!se'~p!1xK'!se+~!se&iQ:VO2!ya0!6V/%g!$Z\$!6A5%33Q3!5%F+34!4n6'!$Y5$!#S<$2Q!4nAfh!$U|$p!%+v$O4!4nAn!'JM%2!4nA@!,<T$38!4nAK9p!0^%&5p!0y?%!'S'$0p!1[R9gp+!5%Y8bp!4c,4!wp$!$Dq$f!6A5ej!6A553!9,,%h!ta2!'cP'2k!$ao$!+Fk%f!&Wm$!,'-$Fp!+hB&Dp+01Cp+01Bp+01!18L&!#9'$!9,#&!4oY:!v<$!$HOAOOp!6Aw$!vs$!+~4%1!+~4,!#60+p!4pH%!1_c%!{a'!tk$!v$&lQH1O2QFiO4QHGQ!}B&!u?$!sH&nf;O2SHI!|00k!%'R/HJ!sq$!}i0!si%HIQHJ!tF/DQ1^QH!$HN%QHJ!}g%p!4cH&!se0E!tP&of<O2SHK!tP0l!tP1L!t3/E!t3$K!t3'L!t3,m!~//9!~/0:!~/6j!~/jn!~/,m!~/s!'g@%8!~/A!-<~$3>!~/L?p!0OA&;!~>+!~9$6p!1I88!20?Lp!~M1!~/f30!~/7:!~/-!ta-!~/+3!y'&!,#^%f!,m:$1Mp!-M~&Kp!$by&!x4$Hp+01G!~/0:!yo'!#4r7!~/&!~K8p!$Sv'!~/%X!~/&!-VB%1F!~/;G!ui&1!#M5$!{y-n!$~K2!sY'H!#zu+!#M>%!#kr$!sb-o!sb0!|>'30O4!$SD>3!sQ$SHM!#N:'AQHMO3SHNeQHN!#tw7@TO2SHO!#tw1HOO1SHP!#tw$HQ!#twBHOQHP!t[&HP!#tw0^O4QHQ!#tt'20!#tt02!2Fj&SHR!'bS;0!sR-!'bS-0O!#tt1vO4QHR!'bM>?!3@D%HSO!$Bz,H!9^c$!%a$$2O!'bD02!sB%!%ji&8O!88g4!s;%O!#ti239!#q,/!,@a$38!#ti&T!tQ0T!sg'!$E0<CO4SHUO2SHV!sa0V!sa%!$E06!'R2&!sT'!s;'O!3nz6!6=m+!#Ru-!$EA%?!$4E%\!$E>%?!$E>4A!$5x/!sd'!$E;6L!te1!s;+!te%>_!tN2!$<i+?O2SH!'Z&$!sb&HW!$E$:AO2SHX!$E'5!$E$+NO!$A2&!sd%!s;'O!6KT6P!sS&SHYO2SHZ!sy1!$E?&O!sy'!$E<1!sd$!'aI2!sz+O2QH!7zt2!sG0!6KK8Q!ta+!'\_%H[!su&!sn'7!sP2!4n-8R!sn+!4]j%H\!$6m/!$E`+!sP'!$E]5S!sk+]!$6y,!$E]+S!sa4!tN+T!sa+^!s8,!sh,!$EZ,!sP,_eQH_!'a1-3G!$Ja%!6K,5HO2SH`Q!'a--H`!y1&Q1r!s3,!wH/!s;&!6K#;IO2SH!4uB%Hb!wG&b!z/0Q57Q!sI&!6Jy;JO2SH!3H0%H!2Tx%Hd!wF4!sI&!6Js8KO2SHe!$FN2Q5;Q!s<'!$FH7LO2SHf!tI&gQHf!w:2!sB+heQHh!$FE+!3e,'!$FB1\O!3oU6!$=6&O!6Ja,!$=J'Hi!w;1!sE1!6J^8!$=X'HjO2SHk!w?$j!#4j/!$Fo+!sS'!4na8!$=j'Hl!w@&l!w@4!sP1!$Fx5!8D3+!wA0!sC2!$Fr4!#`i+m!s8,!wI2!sP3neQHn!$Fl%!3@W$!$Fi/XQ!'`P03X!#^n'r!s5/!w9-!s=,!6J=5Y!#=4%o!{E&o!#82/!$G%%!sK%!4nT5Z!sd&!$6G%Hp!vz3!sK,!$G,2[!#9f%!vp/!s>-!$G#1\!t7&q!s3$!va1!sF/reQHr!$Fy+g!{-4!s>%hO!3op6h!wK+!th$r!s=4t!#7h1!sE0!6It8i!sc+u!w$&u!{-4!sP1!4nT8!::n&SHv!w2&v!#7h4!sP0!3p<5k!{-9!sC2!'_u33l!tK+w!s8,!#7e2!sP2xeQHx!#q16!6IP1e!31@3XO3!30E+!sC2!4bS+!-jB$HyO3SHzQ!836$!$':'!$'8G9H!4a/+vf5!$%+-SH{!sB,!30j+!si/n!sX/!sd1O!6Iv4!sc+r!t73|!$&&D!#~RL8Q1NQ6G!$7[&}!#}[%SH~!#~Rf!su+I!6COa!8+\4;O2SI1!5s_/I2!#}hY!vMFI1!t4+3!#{3:7O!sF$!3G,C!5u5b!$-F,I1!4Ry$I!4S~'I!$%Q,~!t'\!4b1,I7!#};i!32U63|!#3@$f3f5O3SI8!31l+!#IG%2!8<4$I9!sO&5Q1^f6f7!%#2$!s9$6!#yG$!4PC'I:!s/%!s+D!#x'B!3G{/d!$A92!4CE/!,$%&b!$A9+!#w\$EG!#E~%nO1fq!so$p+03efZ!#un$Fp!#dx&lfrO<!vl$P!+Be&I!tG&eO3O1!#tp~!#tp~!#tp~!#tp0!vT/4!vT&f}!#[l'AO2Q3M!#Yk%J!#9v%>O1Q3NO4g04:@!#\D&36g04;_!sQ&K!:M`$p!#`6$!:OD%{!sM$!&C7'!#Y|>5O1O1SI!4Vx+CQI;O3SI<eSI=QI<!#Z#+6i!#Yo-6jQ1sO3SI>!#YgB6iQ6j!tF&6j!#Yg0`O4SI?QI>!#Yj+2!#Yj12O!#Yj%I@!#Yj;2!sR-!#Yj-2!#Yj2xO4SIAQI@!#Ym>A!#Ym%IBO1SI!+7:&1kQIB!s>%D!#Ys%4O!#Ys0!s]&E!#Yv+!:5<$I!&Ea3:!#:s%IG!#Y|2;!}p0!#p[%!2ic$1SIHO1SII!t`-H!sm%J!#Z&@EO4SIKO2SILO1SI!7$h,IL!sg%N!#Z08!+'`'I!5LO'!s>'!#Z37!4>&+!#4}-SIP!#Z6%!#Yk$SI!7%A%!w4%!#Z93CQ!#Z94SIR!#Z<8!$mu'I!5M=&!s>+!tq/=G!sv3TQ4sQ!#Yi%SI!5MU&HX!#Z@:CO2SIV!#Z@5SIW!#ZC+!#Yn'IX!sj'!s>'!#ZF-H\!sj3Y!#Z4+!#Xw'IZ!#Z72RO!#Z76!#X`'I[O2!t&$!#FN&SI\!#Z=+!sM,]!#Z@8!#Xc'I^!}9%I^!#Z@/SI_!#ZC+!sS,`!#ZF/H^!#IJ%^!#IJ/SIa!#Z7+!#Xg'Ib!#Z:5U!sD&!#IP,SIc!#Z:+!sF'SId!#Z=5V!sD+e!s8,!sn,f!#Z@/!sS,geSIhQIgQ4}!#XS&SIi!#Z<+Hc!#Z/0!5O-&QHd!w5/jQ54!sC'SIk!#Z,2!#X/%SI!+7I%Il!yg0SImQ57!sL,n!#Y~/Hg!vx&g!vx2oQ5:!#XM'Ip!#Yl8MO2SIq!#Yl2SIrQ5;Q!s?&SIs!#Yr8NO2SIt!sJ&uQI!62c'SIv!vo&!sE+weSIxQIw!#Yx+!#XQ'Iy!#Y{2^O!#Y{6!#We&O2QHl!v}/z!#Yl+!#X['I{!#Yo8!3a<'I|O2SI}!w6$|!#4N/SI~!#Yr+!sV+J0!#Qm/H!5QM%H!5QM1J1!#Yf+!#XA'J!#Yi6!8vI&SJ!7%y/J4!#Yo+!sI,5!#Yr5b!sD+6!s8,!sn,7!#Yu/!sS,8eSJ9QJ8!#Yx%!#Xm%J:!#Y{/Z!#Y{2!#X1$O2QHp!wA-J;!#Yt%!#Xu%J<!#Yw5!#X>$SJ!4Nu%J=!#7p/SJ>!#Yz%!sN'?!#Y}/H!#k'%H!4VT1J@!#Ys%!#Xg%JA!#Yv2]!#Yv2SJB!#Yy%!sA%SJC!#Y|2^!s?&D!s3$!s_,E!#Z#+!sI'FeSJGQJF!#Z&+!#XX'JH!#Z,2jO!#Z,6j!{8-v!vu/I!#Ys+!#Xe'JJ!#Yv8!#W|&SJ!%c_%JK!{51JL!#Yy+!sS,M!{51w!w+&w!w+2N!#Ym+!#XH'JO!#Yp5m!sD&!w60P!#Ys+!sF'SJQ!#Yv5!8s9&SJR!s8,!sn,S!#Yy/!sS,TeSJUQJT!$L/?!#Z,0!6RD+!#Yh&?;O3SJ!5<S6;m!#Yj/SJW!$_:2!6SC+Z!#Z@%!5>\9qO!5>\%J!6SO&!5?W'!3e+4!tR+8mQ8n!tR'!$_V7!#[FB!3dn'kf4!$_%/!s?+!3e:,p!#ZY-SJYO4SJZ!#[25!8fm5u!$^3H!#V>:!6GEM!6}y92BO2O3SJ[Q9aO3SJ\!$\?'SJ]!#WfB!#\+a!5=C$!#\++J^!suC!#X99<@O6SJ_!sdC!#\#[I3!3g#$J`!#[:d!6NSbA!#[\/8rO3SJa!v`+b!t'a!s}$Ja!6z=16B!6NP-SJ!$dwJ5!si08|O3SJd!sl+e!$Z{~!#\x$SJf!#59>!$Z,'1Q!3hH,JgQ6a!s?&4f8O3QI:QH;Q2JQ<Hf=O2SJhQ<KQ9!&=u$If;Q1^!4T|%Ji!$WX-:f;O2SJj!#HO$?DO!$#U'pf:!7&<$Jk!#L&0!s+V!$VyS2OSJl!#^1-fQC7!#]^%SJm!#::'4!9'z'Jn!#Su+!%T7$Jo!#Ik$!sJ%r!sW4pp+03gfs!t,%!sD+f6fZf_fbp!$U+&!s0$np+035ftp+03<!6Np,!vI%!#:\%oO!#Z1$SJq!$TT~!$TT~!$TT~!$TT2!#]?/!#\l$!#[c$!#ZQ$ICQ!#Yq/IEQIFQIGQIIQIJQIMQ!#Wm1IOQIPQIQQ!#V:1ISQITQIUQIWQIXQIYQIZQI\QI]QI_QI`QIaQIbQIcQIdQIfQ!#O~$IiQIjQIkQImQInQIoQIpQIrQIsQIvQ!#L`$IyQIzQI{QI~QJ0QJ1QJ2QJ4QJ5QJ7Q!#HZ$J:QJ;QJ<QJ>QJ?QJ@QJAQJBQJCQJEQ!#E>$JHQJIQJJQJLQJMQJNQJOQJPQJQQJSQ!#A>I!#@Q'!#AG4!#A9';!#tC&Hy!#@B%r!#t$7!#?b9!3}W-!#>_'JYO4O4SJs!$w-2r!8~'-!#?@+v!#?;%SJt!s_%u!#?AB!#=|f!#rUD!#nbWE!#nb2J!7>cD!8xEBQ!8w+D!#=Z~!#=Z$E!#Bm,H!#r8$Jw!$vbg!#=W$dQ92O3SJxQ6!8zG,!#=LHJd!s[$!8vB<!#=;r!}3?!#<z-5f8O3SJy!#=1&!#rl1JzQ6`Q6b!#=1/9QJj!#=$$9?!5CY$\QJkf;!#<c~!#<c:f0QJmQJnQ!#<&/Jp!#;k%p!,y;$!#;pL:!#;p-J!&l0$!#;`~!#;`~!#;`~!#;`2!'8cC!#FRBCQ!'8<,!'7]91!9BY$!'7Z&!'7H&!#=,~!#=,~!#=,~!#=,p8nQJrO3SJ{!#<d3SJ|!xc+!#;^D!#6}:!4:@O!#SU/}!#<W~!#<W&I7!#;i~!#;i~!#;i0B!v]$!#;[&SJ~!#;^fw!#R7'!4:p'SK0!x?J!%X@&E!3~\0!4;o&8|O3!s'$!#<#~!#<#K?BQ6aQ!#;s'3!#;s1K1!#;s58QJjO3SK2!#Qx+;f<O2SK3!#Qx$9BO2SK!%Lb$^f:!'Ei-^!90P%{O2SK!7M|$SK6!#<U~!#<UY!#<P+!#QX$!#QGQ!#S6%!up0Jq!uf$!#QL~!#QL~!#QL~!#QLwjQ!;XO%8Q18Q2SO1SK7O1SK8O1SK9!$S~$!#V<$K!,ll%1e!;Ll%K9O2SK!7TB1!9lE/K9f1O3!9lE-!9lB/!sb0!sC$!$'r6!4lR'K;!#Wn&!s>'!$'r7!$&W&!$$W1K!,A|&!,/K%K!,A|,C!$'r4E!$'r6K>!$'r8!%qI'K?!sk&!s>+!tq/GJ!sv3@Q4sQ!$'C%SKA!sN&IV!$'r:E!%}68KB!$'o+!$&''K!$2@'!s>'!$'o/^!sj3D!$'o+!$%y'KE!$'o2TO!$'o6!$%n&O2!t#$!#a6'KF!$'l+!$&:'KG!$'l8!$%u'KH!z$%KH!$'l0KI!$'l+!sS,J!$'l/Ie!#K`$Ie!#sL0KK!$'l+!$&;'KL!$'l5WO!$'l4KM!$'l+!sF'SKN!$'l5X!sD+O!s8,!sn,P!$'l/!sS,QeSKRQKQQ4}!$&D'KS!$'l,f!$'l0f!$'l'!6R<-KTQ54!$&O'KU!$'l2!$&+&KVO2SKW!w&$!$2X0SKXQ57!sO,Y!$'o/Iu!v{&u!v{2ZQ5:!$&G'K[!$'o8OO2SK\!$'o3K]Q5;Q!s?&SK^!$'o8PO2SK!5W}%K`QK_!sf,a!vr&!sE+beSKcQKb!$'o+!$%y'Kd!$'o2`O!$'o6!$%n'KeO2QH!5$R-Kf!$'r+!sM,g!$'r8!$%u'K!1ip%Kh!#4K/SKi!$'o+!sS,j!#{`/J!8YZ%J6!w=2k!$'o+!$&;'Kl!$'o5cO!#{`4Km!$'l+!sF'SKn!$'l5d!sd'!s5+!sk,o!$'i/!sP'SKpeSKqQKp!$'i%!$&7%Kr!$'i/\!$'i2\!$'i'!&1s-Ks!$'i%!$&F%Kt!$'i5!$&-%K!$Z`%Ku!$'i0Kv!$'i%!sN'w!$'i/J!#mg%JD!w%2x!$'i%!$&Q%Ky!$'i2_!$'i3Kz!$'i%!sA%SK{!$'i2`!s?$!s0$!s\,|!$'f+!sF%SK}eSK~QK}!$'f+!$%s'L0!$'f2lO!$'f6!$%h&O2QHw!vr-L1!$'f+!$&4'L!$^^9!$%o'L!:'Y%L3!{+1L4!$'f+!sS,5!{+1!4}Y%J!4}Y1L6!$'f+!$&5'L7!$'f5o!{+6L8!$'f+!sF'SL9!sd,Jp!#E}+!s\,:!$'T-!#pz+L;eSL<QL;!%P]B!$&a0!$%~+Y!$&a%SL=!#SN+!$&N+t!sW4!7W`4!$+B&8mO3SL>!4hb/!$&\+!tP+!t7A!$`H'9XQL>!$'I[!7Wt,!$'I0!7Wq59`!$_O<!s+/k!%d?-!s23!#l%/!s65!7XT&O4SL?!#k\~!#k\&!$&,D!$%iD!$%G=!$]s8;O6SL@O7SLA!#VCel!#VCc!65B-LB!#W\d!$&@a!#kY$!$a\+LC!#V|NJd!$%|$LD!uO$!zy%jQ17QK8!%2L%!#Vy:!%^6v!#W%@!$&?0!7Qa+SLEQ4!#Ho%f4f9O3SLFQI!$`^$}f=O2SLGQ<KQ1\f;Q!<$R$\f7f<O2Q6d!s^&<!#lG'1^QJk!%[B$!#lO%K6QK!7|d^!s+/!%Z6Y!$aI0h!$aI2!8Vb/!/5@&!10x$!$aI+SLH!$&i+2!#8<'!$[w,gO1O1SLJ!#X6%2O!7Re%!sT%r!sa4Kp+03ifu!tb&!sD'f6f\fafdp!%:Z%30p!%=m&4p+037fvp+03<O!yG%!&57'!#:C&1O!$^''O2!wA$!&4z~!&4z~!&4zV41!9\k%7pB2141i42!s7&8!s7$!&$X$!#XySf0O<O3i432S!sh$43g04=6!$bt+^g04>6SLLp+035Q1!<2/$!<&<$LMO2Q3k!#<a$1!3-e$BQ1eO2SLNQ3BQ1C!#35$g04>VSLOp!'9s$=p!$cB&!</W%!s6&!%`A'?O!%>P%6Q!;V'$;!#o8~!#o8~!#o8~!#o8Y!$GZ3!#BP=?;Q9Z!#AQ/SLP!sfFXQ?<O3SLQO!$,n6SLR!&#/>!#@i2o!$F6/LS!:-f5!#B?,!7qu-LT!#BB6r!#B08v!#B'36!#B'%SLU!s,%V!#r+~1!7iA'!#<s$[Q8uO3SLW!#r:+LX!#C5d!$C=E!$Fi+LY!#@7C!$/Rf!${N9LQ!#Ci$Z!#Cid!ul@!8C}$!8Hd+L[!#CGC!%##a!$0h$T!t?+\!sua!#s%-9!#s%$92!#sE%!:+-'L!#IbC!:$N,!50G$!#Cf~!#CfV4Q1^Q9sf6O2SL!$Z^+L_!#Cp+6!#Cp$`Q!$0w$2JQ6af>O2SLa!%x@+7!#s@$Lbf:O2SL!9}U&=Q1eO3SL!#D+&:!#tJ$=O2SL!s?$f!#?z'f=!si&g!#DB$<O2SLh!sE'^f=f?O2SLi!#d]%pf!8a7&SLjQ1\f<!s|%k!#Dlg!#Drd!#ty9!#UZ+p!$2Z+2=!$2ZD3p!$2_,!#C\$F!y=$!5uj,!-l@%f!$GM~!$GM~!$GM~!$GM~!$GM~!$GM~!$GMh!s%%!$GJ1!5F7<5b!$a]2!$2$3mQJ{O3SLl!$GfH!s+0of:!#@=-mf:!s@'s!#A'0!:Hk/v!sM,!#A+$^!sm1!s|0O!5G3<:Q5kO4!&A~'!s=-!s68;y!s~1SLp!$aM~!$aM+A!#AL/!:EvO!#AFb8Q1IQ<1O2SLq!#AQ/!s}CI!$GHa!%>a,8r!%>V/Lr!#B-Y9f!#_4:<O6SLs!uKE!%>%bV!x='3O3SLtQ!&fq7!t$;!:C%a!$h&,8rQLqO3SLu!tJK!#B\DLu!$7['Lt!wq+v!{HJ!$7[&6UO3SLw!$7^,E!vT&;~Q6EO3!#_c~!#_c7!&>s$!#C%C!#C+-5!#pz'!#B=$xf!&{c,Q4!&=@+:O3QK1Q!&=C'7!%pf&2JQ41!6i8&2!7,h$LyQ1\Q6ff9O!sh'>!#C6%!;X=&9Q1^f<!#Ct${O3QL!6UF$^f;!#Be%^f<Q1pf=f<O!&kH0!#BV~!#BV9!&;Z$!#B\M!#Xy'40!#Xy+!$8pE!&%P$!$8u'!#Bf,!$8u'!v;%!#Bv+!#Z7/o!#Z7,!5I4%!#C9~!#C9~!#C9~!#C91O8!<LH$!32;$6Q1oO3Q!#^@$?Q2M!vn&@!#_-$|!<fF-!s>-}O1QL|O2SL~Q1^Q!#_k$7QLMO2SM0Q3kO2SM!<Lz'!#^g%8Q1!$$m$!t0'!$9J%!s\%2O2SM!8=c$!|%$0!+{W?!s%7!<aZDSM4O2SM5!u&,!tL%QM4!}+%!'^%,!#~h$7Q!tg%6!tg+!u8,AO1!sD$!sd$SM7QM5!sj,}!u]-1!%nT/!sc,!$6R-!s<-!$6R$1r!s:4!#4Y'54!sB2!$6[2!sD%!'5K'M8!#~A$M8!$6[/Q57!sP2!%nc2!sD%!'5W'M!:|c%M!:|c0Q5:!sP2!$6a/!sA%!6005Q5;!sC3!$6[-!sA%!'5z'!s5+!se,3!sJ3!s_/!'5u+!6V~&>!wP1p!%v[$!wK,!s7&!wF'!s5/!wA-!s=,!w<2p+03@!vG&!-C;%M:!w73!sK,!w22p!%E%$!sd$!#r#%M;Q!%f45A!w$4p+03B!v{6!s>-!vv-p!$AF$!</i$3C!vl-!s@,!sP,D!vb-!$:`%N!{94!s>%OO!$>e6O!{90!s:3!{9/!sB1!v{&HZQ1dQHY!vf3!sT&P!zw7!%w:$\QH[!ze4!s\%Q!z,4I[!zV2!sO%!%vs4I!%u~&S!zG-H]Q1IQH^!vE&!$5n$!-Gm&!$9s2!94R2!s<-!%qa1!s:,!~X0!sB0!$9y8!-Gc'M<!zG&<!$1s/!$9v+!-H_'!%q[7!6-V'M!-JV%M=!~X5!sP0!$:#5!'4U&!~X3!sC1!$9y4!'4G'M>!s8,!~[0!sM0!sb0!'4D'M?!zz'mp!%u5/!$6G0]!w[/<NO2Q<QO!%mj5]!w=7=!+Mf%=g!w'4!s\%^!w'7?!%_`%?8Q!%mF8!%tn4H>!zd3!sO$`!vb7!sA%!$?E&!s5,!v_/!sJ3!s_-b!s;-!%~%-UO2SM@!$BS$MA!%~/5VO2SMBQ!$F8-MB!$F8&1r!s3'SMC!$:8,MDQ54!sA,E!%~8;WO2SMF!sM&!1s7%MG!$FM0MHQ57Q!sL+I!%~>;XO2SMJ!sM&!5f0%MK!$:H0MLQ5:Q!sL+M!$Fe8YO2SMN!sJ&!7e_/MPQ5;Q!sB+Q!$Fh8ZO2SMR!sJ&SQMR!sf,T!v`$!sB'U!s`3[O2SM!$P[%MWQ!#;2'!$?5$!$BX/aQ!$BX1a!$BX&!#89$!s5'!#;21!s=%!$B\5b!$@@$M!/#d$QMX!$B\/!#;2%!sK%!%z@5c!sd&Y!w>&Y!#;26!sK%!$B]2d!sa&Z!#;54d!sW2!t:%!;1;%M[!s3$!#;81!sC'\!sV,f!s9&]Q!'im8LJO!#OQ&uQLJO3SM^eQM^!&=@7EcO2SM_!&=@1M_O1SM!wl$3SMa!%bWBM_QM`!tL&M`O!-xi2SO4QMaQ4^QAnQ!%bM'dO!%bM%Mb!%bM;!sR/!%bM-!,-T$!-xf0kO4QMb!%bM=43!%bM%McO!&;-,M!<rT$!#g,$fO!%bG0!9u=$!%bD'lO!&=<5!s;$O!&=<3m!$2e/!/0Z%!0xj$1SMd!tQ0!,0t%!%b8=47O4O2SM!;Qp/Me!s^%!$];-!#he+!&nBH!$$cN!#f['!s/&f!sJ'Y!se'!%/K,;pO3SMfO3!s$1!#g47!$%B7!#gO'!#gq2!#gR'SMg!#gUF!#ew2s!#fv/MhO4f:Q!;1?/!#gy$k!$DY<!t#2;yO4SMif3QLo!st%!$%_'!tD+v!#h,2!%}Vk2GO2SMj!#_|gAQ64Q!srL!u0[CQ6U!#`|&Mk!#`|+!#eX8Ls!sxA<0!sx0!'&i~!'&i%!8pZ%!#bJ$!'&i'EO3Q<0!'+?d!v0E!y1M|O2SMl!x='!#i?9=O6SMm!vV~!vV'!tc%H9O2SMn!va7BO3SMoQMl!vdO!%9489nO!7^yDJ!#i:eMn!$I-$Mp!$/6/!t$`!yw&T!srJ!$,{,!#jPI2!u0$4O2SMqO3SMr!#j[/!s:%s!#jS~!#jS>!'%yL!#j5'5f:O3SMt!#TG$f=!;}p$!#TE/!'%N'9!#U_'f5!'%N1!#Y&,f<O2f@!sd5<!sd,6O2SMuf=O2SMv!sj+9x!$|y'Q!#kk'9!#kk&!#av$>!'%3$!%~L+>QLeO3Q!$/3&f;!wc&w!#kE$!s3%x!t\'!s+b!#kBap!'#X'dfh!#Yx%!vP$aO2SMy!#AP'44!#c]$zfafh!#^6$!1y&&6p+01C!#kq%!s:&5fbfif7f<fffgfmfnfqp!-L{&Bp!&k=%3IOG!y~$P!s+$!#he:!#hGMi443H34pB2144i452r5!s2$5i462q!s2%6i473H33!s3$7i483H3!$I/$8i493H31!s3$9i4:3H30!s3$:!t3$Qi4;2!'XZ$4;i4<2q!s2%!&1Z$!#lr;i4=2!;$p$4=i4>2q!s2%>!sD$!#m2;i4?2!;%?$4?i4@2q!s2%@!sD$!#mJ;i4A2!;%f$4Ai4B2q!s2%!6>$$!#mb;i4C2!;&5$4Ci4D2q!s2%!~i%!#mz@=i4E1!wt$4!#3:$!#n3930QM0g04?\SM{p!#l2%!%=8d!,My&LM!,My'!%=@<\Q1e!sP$!,M]'M|O3SM}O6QLL!#je,!#m>$~QM{!s;0Q!sU$N0!'\J$L|QM!9Bs$8Q1IQ!#l#-M5!%0@1^!t-,A!t-&!~e%N1Q1p!sF'!#oa&AO1!sK12QN!#s{%!#mO/!#o',!#mE$p+038!#m@+!,Ql,N3!tf'pQN2QM5!su653QL}!sd%!s}%!s[&7Q1pQM5QM7!s[1}!x5%1!#i`28!#i`28!#em+!s5/!#UT18!#ec-!#UT-9!s?$SN!'xD%N4!#ex2!sK,!#i`5!#j6$SN5!#50$N5!#UT6:!#eR1!u-%!#{z&!#UQ2;!sT2!t7%<!s<$!s0$!#UN1!s@%!sP,=!s6+!#qs'GO!#i`2!s>%HO!#qs6HO!#i`-!s:3!#b&-!sB1!#qs8I!sD&SN!0'&%N6!w$3!sP2!#qs8J!sn+!7Mo%N7!#qs9!sP'!#qs5K!sA'!#qs6K!s^4!tK+!=N2'!s5+!#b]-!sJ2!s_/M!s;-4}!};,N!#Uu$!wZ1!sC'OO1O1SN!{P0QN!{N-!s3,!wT/N!{J8!s},P!s}%!{W'!#r9%N!#r93QN!{U8!so,!9`,$N!zg%SN<!wV&<!wV4N;!wO6!sl'!7i'$N=!wW7!s<'!wP0!s_'!7=\$N!#u\%N>!wQ/!s<'!sY2T!w5,!#r`-U!wJ4!s>%VO!#r`6V!{~,Ie!#rQ6V!{o:!sD%!%0J'N!2mz%N?!w@4!sP1!wG0K!;n[%KO!#rk9X!{]7!sA%Y!{]9!sC2!%2/4Z!s^+!s5'!w2/!sJ3!s_-[!{]2Ep!#nr7!s>%!#nr/!#ou'!#n`&O2QHj!#s@6!#o%7!&ds$dQHl!#o%3!s\%!#o%7I!8Y>%I|!#rt9!#o%4Ke!#re7!#o%4Kh!sA&!#nr-J3Q1IQJ6Q!#r2-cO!#r28dO!%%S6d!v>,!#oS'!s:,!z[0!sB0!%%\8e!sD&SN!+tU%N@!v_4!sP1!&a<8f!sn+!:4y%NA!#rt9f!vH4!uQ+!&dC'!#s'6g!s^4Ht!sA&h!#zi-s!sA$uQ!#rV1\O2SN!;}R%!#rS4]O2SN!/Jb&!#rS$NC!#rS,!s3&SND!#6y1!s>%!#rM;^O2SN!;~A%NF!w$&F!#rM/Q57Q!sI&!#rG;_O2SN!#s+$SNH!w#&H!#6u4!;~Q2!#rA-`O2SN!9P\$!#6s2I!s]2!tI/aO2SN!#sD$QNJ!#6q/!s<&!sW2b!&ub&!#r%'g!#r%4hQ!#r%1h!#lW$NKO!#CV&!s8'L!#CY3h!#r/:i!sY&!;~`%NM!#r/6i!#r/:!/bH%N!/\>%NN!#CY6j!#r/7!;{v&!#CY2k!sT2C>p!#lP$!vd+p!/cC+N!+n;$!tZ$!:Mz%NPQ1!+\f?3n!#;Z$QO!#U|&|QNQO3SNReQNR!#r-8mO2SNS!#r-1NSO1SNT!#r-$NU!#r-BNSQN!t['NT!#r-3ZO4QNUQ4^QA[Q!#r-'kO!#r-%NV!#r-;k!sR-!#r--k!#r-422O4QNV!#r->:!#r-%NWO!#o{,NW!#r-,mO!#r-0m!#r-/43!#r-543!#r-744!#r--!0i1%4!#nV$1SNX!tQ0XO1SNY!#r1B>O4O2SNZ!sa0Z!#r1d!&<M<!#qzF8nQ!#ql0!#q'$!#pyB!#or%;!#pW05vf;!#q,+;!$Xn@!so3!s6$9^!s]/SN[O4f;!$Y81!se8;{!sP%!s=$;y!sl1\!sB%o!#q@q!/&I%}O1SN!/re$N^!#oN&N_!#g8_!$XW$!su+!#mq{Mm!#l1F1NQ!'s/$SN`!#q3~!#q366Q!#mP5;~O3QN`!#q3~!#q3M<0!#q$A>O6SNa!vK~!vK'!::k%!#ng$o!#tMQ!#pg90!#pgD!$^lE!{S@t!|b$Q!#pYf!ux%!$\cK!$\'PMr!%l`1Ms!$_V&!s5$;~QMqO3QMsO!$\3~!$\3>!'t$$!'s_RH!::_&6f;O3!#pd%>Q1df<!#R>0!#o~';Q!#oj,!#pV-=!8DL$!sV3<Q1^QMuf!8~A,Q6d!#pI5:!#pI-pf!$Cr$SNb!'r+,?Q!$\h/QMw!#d{0Mx!#da$f=!#ck$MxO!$\x~!$\xM!'qT$!#pb0o!#Sl$!#pX-;O1O1fafo!$\}+FO!0u,$4=!&t8,4!6XO$4<fbfifp!#p\'tfu!+|4$^p!-;R&Kp+03ROH!#iM$!s+$!#p\gF3H39pB214Fi4G2r6!s2$Gi4H2q!s2%Hi4I3H3!%;H$Ii4J3H3!%;f$Ji4K3H3!sM%Ki4L3H3!#q8$L!s+$!#pJ$!#qJ%!s+$!s^%!sq%!tD%!#q-%!s2$;!s+$!#pzA!sJ$=!s+$!#pnA!sJ$?!s+$!#pbA!sJ$A!s+$!#pVA!sJ$C!s+$!#pJG!sP$!#pEBLLQL}!#l|%{!s1%QM|O3O6QM~QN0O6QM0QM}!+LQ'!$]e+!|?%L|QL~O2O2e!$_8'?!sK/3g04@Ep,2rcp!4js&3!'YO/A!sq$!'YO$op!6d_Sp!'Xy&!'Xg'3!8:I,p+038!#p',!#M[>7!#M[$c!#33'EQNcO3SNdeSNeQNd!0:dFAO4SNfO2SNg!#Mq2gO1SNh!#Mq%i!#MqCgQNh!#Mq&h!#Mq/fbO4SNjQNi!&|R+4!&|R14!#M{'k!#M{;4!sR-!#M{-4!#M{1fzO4SNlQNk!&|R>C!#M{&mO1SNn!#Kp,!0y5$No!#N%%6!#N%1!3H0$Np!$A4+<!wP%q!#N/1!s>%O2SNr!$A:2=!$A:/!2Gx$3<!#N2&sO1SNt!t`-s!sm%u!&|R@GO4SNvO2SNwO1SNx!sg-w!sg%y!#N>/K;QK<QK=Q!%v'1K?QK@QKAQKBQKCQKDQKEQKFQKGQKIQKJQKKQKLQKMQKNQKPQ!%ou$KSQKTQKUQKXQKYQKZQK[QK]QK^QKaQ!%lT$KdQKfQKgQKiQKjQKkQKlQKmQKnQKoQ!%hT$KrQKsQKtQKvQKwQKxQKyQKzQK{QK|Q!%e;$L0QL1QL2QL4QL5QL6QL7QL8QL9QL:Q!%aML!%Dk49XQ!:c<5O3SNz!#P379]!7Iv-9Q!%Ci8!#Nz%9!#PR$9Q!%CG%N{!%$y~!&aa'!%C9-N|!#DVB!&K~~!&K~>!#On$!&K~-N!&8IC!:b4[8y!%CR$N!ucD!7`l~!7`l+!v8F9!'?k'O!su,9!#H@~!#H@,!%AJL3Q!%A@,O1!%A@+5f9O3S!#:K'7Q1!&6Z/O3!&ad+>O2SO4!%AV%Lbf9O2SO5Q!%A?'=Q6eO3S!+cN+pf<!+:k,;O2SO7!sB&L{!#r9%pf!8HP&SO!7~v$^f<!:\[$=!#GWi!#G]_2Of0QLHQLIQ!%]r/!%]V'!#G/%!1J:%!$9-&2!%A/'dp!,Dx&!%]e+5p!%]`,p+03>!$}G0!sk&1O!:[k+g!%A7~!%A7~!%A7~!%A72!v[-3A!v[-7!:Pg3!#Bh$!#A4$!#?z$NnQ!#?B/NpQNqQNrQNtQNuQNxQ!#=>~!#=>~!#=>VQ9NQ!:XL+!%fL$!:XL,36O!:XL<!1fm$!zl~!zl~!zl~!zl7!:[~2AO1!zi~!zi~!zi~!ziD!#;F=!s%&!&#S1s!:XN0Q!:X-;IO2SO9O3SO:!sb,!sQ2;lO3SO!#oO4e!&#^?LP!%IyJ!#mw'Ln!#mw,5r!s1+N[f6QN\!#oJ>o!:W</;!s21!sI%!#pG,!#ox1;{!#pW2!%ID~!%ID&HQ!&Vp0!#FZC!#Cj9!9@>^8sO3!:V/1O<!#Hwd!&%Af!:Uff!&$_D!:T1D!'+/g9p!#Gj'!+`l+!:Qh4!#Glz!#i-&Q!#3OC!:Qx6;!+]IE;!7ko1!#id'5f;!'``'8!#HI2>QH;QLyQ1\f=!:R%$O?!8Xz$>O2Q!%FN'>Q6eO3QLzQO8QO?!#GYm!#G__!#h>&f0QLIQNKQ!%~Y9!#Go%QNL!#Gr3!7lP$!#Gj-!%~L9=!#Gj$!#h&%!+|>%g!:R=~!:R=~!:R=~!:R=,!#?m+!vh$!:RC'22!+Dr/A!+Dr421O!+Drg25!+Dr'24O2SO@!+Duo2!%Ld%?!+Du@!7HR%E!+DuKFp!5;r&Bp!#h[&<p!+E1/:p!6/V/!+E15!7L\H!+DuOp+01Mfo!-1W-!u|%2O2SO!u1$4!:RB$!tU2!7PI+1Rp!-W@&Pp!3[j&Np!+Q}5f3!#E|~!#E|~!#E|~!#E|=!/$32!4DV%1afxp+01U!:M{7!3/}$!s0$!/$0~!/$0~!/$0~!/$0/!#4~&!v^'!>>w$df!2OF&!#Mm~!#Mm~!#Mm~!#Mm=!'8Ub;nO!'8<P!'P49JtO4SOB!9d[~!9d[,!&{&-OC!#Ibd!#k[D!&/AD!#IbD!86J~!86J+!#I@@EQ64Q<!=6tJ!,%S,!&+s8!&yT~!&yT0!#jB,!'Lg,OD!&yj%JzQ<IQ!&I;$!'6I,1^f8f;O2!'LQ-9!+~o$oO2Q6fO2Q1\!'Ld$!#HO~!#HO6!#i&<!#H12ip!#H6%!#hx:!#H/%>!:sA1g!s^$!#H+~!#H+~!#H+~!#H+9p+038!#9z~!#9z~!#9z~!#9za!#~`-LlO!+?~P8Q5p!'cL3n!#_,6m!'K#1!'Jo$!#:0B!#97D!%~>D!'_Lg!&\h`8rQ!&\h-!#9?dI!9rBa:Q1IQI5!9iO5OE!t$+!#}R@wQ!;/I2!#9u~!#9u>OD!#9J%1!#[F0!$Eg+3!;Y/$Q9<Q1\f9!&\4,!s<$>!#}Q'?CO3!8_;-1oO2!=uI3!#9q~!#9q/!#[38!#['3p+03if6!&ZPC>!8HZ,!&\y+!uX'!#{b~!#{b~!#{b~!#{b5p!%,[+!vT$!-QR&!$@?$!,>R$I!+ps+Nf0!$:p/5!+qD0pB013bf5!s|$fEO6!#WT$p+01Jf~QOAf!#RB%LQ!?>N6p!%-R$^p!%-Z'!1Vk%!tI&O3Q!?BF'Of1O3Q!?H6$2O!-c+%f!%,Q&!tq&!#XH%O@!-bM4>Q1gf!%+Z&!#[8%<!:vV9XfT!#q`$!s?&!#^I'G!#^I'f!:vVg2;!#ZD+:O2SOF!#^>p!2|Q$3E!#^>@!6KO%K!#^>KLp!1h0&Hp!#^M&Bp!5sA&!sI$@p+!63|-!#^M17p!7FyIf!:vYN3:!+{L+>!+{}1!>RK,!tV9!+{u%v!zn%[p!7fg8!80<+!#`a[p!,7[+Op+02f!1k_%!3WB$2eQ3of!5I9,!:vh&Q!:vc&3F!ypH7!yp,6O2O4fXO4fTO4O2SOGp!0kD&D!y0A!>0R$3J!y0LKp!1n5&Gp!5yK&!s?$!#dW+!y',!}A$!y'V!v~$!y0GSOH!y3,9!y3,=!y32G!y3-!tY8!y3&u!y3%!y-@!0ok$!y-`!y+$!y3%e!y3&!&1,%dQ3of!1qi-OIQ!:yE&3F!x18!6p_%!wU$G!x4J!~4,!#i[+!wx$!v\%p+!6X%3!w}L!uu2Q2!:yEM28!{:,7!{:$YO4fUO!/6,'!tJ$!z2$G!:yE/OIQ!:y@23!=/7$!u\%F!v6J!{:,!#5?+!#t$$p+!6uC8!v1Vp!/B-$!v6'!}c&!uR%!wU$FQOIOOSOJQ!:y;/!uH+O3g04A[Q!1m,7=!?Qx&3=O4SOKQ!1m,:G!$Tg%!s813JO2O4SOL!#=`5!?Q_%!&1N%!#=`%SOMO3O3SONp!vU&1Sf5g04BdSOO!sl&!tU+OL!1n&&OPQ!sY/Q1IQ2JQ4~!#G;&!uC$>!1F`$OQf!/7N$f0!s<$O2O2O1!sV1!u;'H!$W6&OR!s[+!sD13JO2SOS!sk5p+03?!s[/p!&3A'SOT!sV&4!%@^$2SOU!$['??O1O1SOV!$G^'MQOVO3SOWeSOXQOW!$['F!-yA$OY!$[$1OYO1SOZ!$[$$O[!$[$BOYQOZ!tn&OZ!$[$0jO4SO\QO[!$[$+<!$[$1<!vp+]!$[$;<!sR-!$[$-<O!%%}31CO4SO^QO]!$['>K!$['%O_O1SO`Q!$X`'O_!s>%a!#Y9%>!$['1>!sE%b!$['+D!wP%c!sj,!s>0dO2SOe!$[-2E!#G</!=Ix$3D!$[-%OfO1SOg!tc-!28N$Oh!$[-@OO4SOiO2SOjO1SOk!sg-!5bi$Ol!'Sf8!1V/'O!-Qn0!,4z%!$\`&8!+U02O!-Qv&!-Ar%O!-Qv,KO!'SW,>r!s`3!-Ql9!&3h'O!-Ql0X!tX1M!1o@2O!uD$!'MM&O!-Q]&HeO2Q4nQKW!sT1!-QC,!%C?&SO!-QC0!%,m%!,3D3\!sV+v!tR3w!%Gy+!%D$&SOx!%G|2!,&z,!%G|,!s}'O2QO!+Gk-Oy!%H#+!tI,z!%H&/<PO2SO{Q1dQ<P!$t[/SO|!%Gv+]!se+}!,3D8^!sG+!<Rw%O!<Rw1P!%H6,!sS+P1!%H95_!sD+!'C1/P3!%H?+!sI,4!sg,H@!sD&!,&_,SP5!'S9/!,d3'P6eSP7QP6!%@i/S!%<`%SP8!%@i5TO2SP!%iF&!%@i$P9!%@i,!s3+!tL,:Q54!s>'SP;!%@l2!&5U&P!&<J%P<!%@_/SP=Q57!sL,>!%@e/M!9IW%M!9IW1P?Q5:!&5X'P@!%@S/!&4z&PA!vz0BQ5;!sB,C!sY,MKQM!<Ml+P!:uy&!&4t&PEeSPFQPE!%Kj+!%E4&SPG!%Km2!,&q2!s<-!&@>1!s:,!tJ,H!%L#+!,'5'PI!&@D8!+Q?'P!7hn%PJ!%H[/SPK!%L?+!sS,L!&@J8!+Q8'PM!w9%PM!w92N!%LW+!sS,O!&@P5!'N@'PP!wG0Q!%Lo+!sI,R!&@Y5!'N+'PS!s8,!sn,T!'SW/!sS,UeSPVQPU!%Dw%!&61%PW!%Dz/d!$>3'QMZO!%Dm&!&5_$!wP/X!%Dm%!&6<%PY!%Dp/M!,?n%M!'Td$!vC,Z!%Df%!&5}%P[!%Di/M]!{5&]!vz2\!%D_%!&6I%P]!%Db2!%G<$SP^!vp0_!%Dh%!sD'`!s],NLp!y[$!sR+a!'SC+!%GS%PbeSPcQPb!%Pk'!2&t+Pd!1l>24O!%Pn5!s<%!%Pn0!s:-!tL,e!%Pq'!sE+SPf!{?&C;Q1dQC!1ky1Pg!%P]'!2+++Ph!1ky8!<nu'P!9|:%P!9|:1Pj!%Pc'!sS-k!%Pf4!2't+Pl!w30m!%Pl'!sI-n!&Dt44!:;R'Po!s8,!sn,p!'S_/!sS,qeSPrQPq!#iB/!%n[2!-SfE!$l$8!$mq:!%:1UDGQ!+6r-!$$ED!;a+,O7O6SPs!tt~!tt'!%6-'6DO3SPt!u&T<E!u&0u!%<i:5O6SPvO7!+:Q-!t~9!un=Pug04Cn!sB7O5SPw!%A>%!#pBP!#o|0!2Ec+pf0Q3I!<;f&!/8H%O2!#p#/!#O=&!>/E%SPx!sT+!s<%3JO2SPy!s_0!-Wz$!se,DJ!#gq$df!t:$!t1;!-qn$SPz!sT+!s<%!t1%{!s_14!#CE,!#pN9O!=5p$!#Pf,41f!,K~$f!/1;%4!#AY&|O!#Pf+!#Av$4:O1fbp+040faO!=~3$PQ!#R{4o!vb%!0'n$fa!s9$O!#Rx<!26[$s!sX-!sA13J!sc$!#RB+!%2#$!%4',!#q,~!#q,o!#q#~!#q#'2n!'{{,9!-}B$DRSP}!#Yh2OQp+03>O!2H03ORQOS!s=4p+03?QOT!#YV%O3O!=H/$P~Q!t&5!xx%?!#[:'?O!2I><IO!#[72IO!@-41f1!{@09eg04EWSQ0QOPQON!$Od$1JO6QOOQOM!#Z`$1Sf5!uE$!#X_1!#X4$!#V[$!#UF$O`Q!#Tf/ObQOcQOeQOgQOhQOkQ!#R_1OmQOnQOoQ!#QE1OqQOrQOsQOtQOuQOwQOxQOyQOzQO|QO}QP0QP1QP3QP4QP5Q!#KK$P8QP:QP;QP=QP>QP?QP@QPBQPCQPDQ!#H0$PGQPHQPIQPKQPLQPNQPOQPQQPRQPTQ!#Cd$PWQPXQPYQPZQP[QP\QP]QP_QP`QPaQ!#@_$PdQPeQPfQPgQPhQPjQPkQPmQPnQPpQ!#<U&!%F:/!#<X2!<M2E!#:49!#8u84O6!#8L;v!#;Vh9M!#:vFLw!#:v-Q1!u#;6O!sJ%!#:uCQ1QPw!#:>O!%JZ%i4M4__p3pB014M!wW32Jf2Q2Jf3!#8{'f0!#9{/0!#Tz%!#9x-!/]a$!#9z&9O!#9E'1!sS5Q4o!#9@;!%Gf%pB114Mf0Q4o!#7y5:!#7y&!#9S,!sA-!#7y-!#92/4!#<n%!s]'!s9$!sP%!s3%1faO!>8l$P!#:h20!#96-!sr%!uO'!#91%!#9/~!#9/~!#9/~!#9/>Q!#8%6p!&t#$^p!&t/'!#7L%!#7J3QQ0!#72$O2ef4O6O6Q3G!#j{&f5O3g04F[!#sJ%Dp+01Tf6p+01J!~q$!$&_&3Df6!$;U$!-8K@HCQHEQHB!-6X'!-7%%3f2!$+`$!{@$HFf0!-616!}-$|!s+$}!s+$!-5v%!}8$0SQ2!tOBH!0D+$!-5n<Q3!-5n$8p!#z-'!$+l+@B!#fG$>O3SQ4Q:!-;~&!sS-!-5@'8!wC+OVO2SQ5QQ4O4SQ6Q!;kC6p!$d6$^p!&xe+Q7!#p1&Q8p+01V!t5/fDf7f6Q!;j903@f!787$3!%z4%Q!&yv$O2SQ9O2!-bl3!#n11!''s$Q:O!#n1&NQQ:O3SQ;eSQ<QQ;!#n1F!/q|$Q=!#n11Q=O1SQ>Q1sO3SQ?!#n1BQ=QQ>!tn&Q>!#n10kO4SQ@QQ?!#n1+=!#n11=!#5-%SQA!#n1;=!sR-!#n1-=!#n15DO4SQBQQA!#n1>LO4SQCO1O2SQDO1SQ!2W&'kQQD!s>%F!#@L%?O!#n40?!sE%G!#n4+E!wS%H!sj,!s>-O2SQI!#n12F!#n1/!82Z$3!'<Y$1SQJO1SQK!t`-!8ne$QL!#n1@PO4SQMO2SQNO1SQ!;lZ,Q!8Qy$QP!#n18!2DD'Q!=I2'!s>'!#lW$8`!#44'000SQR!#n%%!/0>%Q!,FQ%!vx%!#n%,G!=GV2QT!#n%8!//U'Q!,F_&!s>+!#n%/?!sv3VQ4s!+;h'Q!=I|&HfO!+BP,Iu!s\3X!#n1+!#m3'Q!;m_'!s>'!#n1$O{!sb1Z!#mo+!#lr'Q[!#mo2!&2_,oQ<OO2Q<P!#]9,Q!,Fm,!#ly'Q!,Fm0O~O2SQ^Q1dQO~!#m`0Q!,F^,!#lj'Q`!#m`8!#lJ'Q!/NZ%Qa!#]D0Qb!#m`+!sS,c!#lw,?!#]2-Qd!#mN+!#lm'Qe!&6j5!?5B&SQf!s8,!sn,g!#m`/!sS,heSQiQQhQ4}!#lY'Qj!#mV+M@!#mI/!#l<%O2QP!&Ws,SQkQ54!#lY'Ql!#mA/!#lY$dQM!?/+0SQmQ57!#lY'Q!,FV0!&zs$\QM!/<|1QoQ5:!#l['Q!,FV0!#lG%!v_0qQ5;!#l`'Qr!&-\/!&z,&QsQM!/9'+Q!2V@&!sE+ueSQvQQu!#m>+!#l2'Qw!#m>2iO!#m>6!#km&O2QPJ!vX/x!#m/+!#l9'Qy!#m//!#l#$dQP!?-%0SQz!#lu+!#l#'Q{!#lu8!#k_'Q!&:K%Q!;lc1Q}!#lu+!sS,~!#lu5!#k_&!w-/R!&:c,!#l#'R1!#lr5!+;&'R2!s8,!sn,3!#lr/!sS,4eSR5QR4!#lr%!#l+%R6!#lr/e!#lr,\O2QM[!w1-R7!#lh%!#l1%R8!#lh0]!ze&]!#lh0R9!#lh%!#l1%R:!&2S5!#kn%R!'9h%R!'9h0SR<!#lu%!sN'=!#l>,K!vf0>!#lh%!#l9%R?!sP-M!y<%!sR+@!#lh+!&4b%RAeSRBQRA!#lh+!#k\'RC!#lh25O!#lh65!zi,C:!v^/D!#lY+!#k}'RE!zi1!:;i%P!:;i1RF!#la+!#kk'RG!#la8!#kK'R!&:B%R!&:B0SRI!#la+!sS,J!#la58!zi7K!#l^+!#kk'RL!#l^5!:R6'RM!s8,!sn,N!#l^/!sS,OeSRPQRO!%v@B!$r%3;n!$qkB!,&_-!$q^%3!$^QI!#X::!%=mJ9!%=mQ!'`$bEQ!'_uN!%^_V!-zE%!%^_,RQ!$_IC!$rp~!$rpj!uO%Gi!vZJ!sr@!/GN%W!sr3!1=JVGiQ!;Qb/RRQL@O!+na~!+na&!&$`F!'y|,!$t<+!,'~+3f8!%>/'5Q!$ag0!$tU4:!$tU$9!$tU,J!'x{%NbO!A$I&Jjf!;Gg%!so%!s+\!$adUp!&#-'!#S+%4!$v?$SRSp+041!#6y$!#pc'!+>x/4!$]30!3Y1%!5N}$!&@a$2[O2SRT!#70+!<6+'RU!#Ns'!'^#$SRV!#_B%!sJ$r!sW4W!s8,!tu$f!49C$!$v:%mp!/~G&mp!$It&@p+0!01c$GO!yU%P!#Uf-40f}O2!u\-P|p!#`8&!$cU~!$cU~!$cU~!$cU05<!-nR$!vo%Q5p!#YN%!#YA%!-pW%Q!#Z3$QOV!-pW$Q2Q!#\1&!$bX&AfNO2SRXQ!$a|2FO2O1SRY!$b#+SRZp+03?!#\I+9QRXQRZ!#\E'9Q1^QR!?iJ$lQRZ!zF%!s[$O4SR[!/yS$p!'Ty$!$e?%f:!$e<,!%<k2!9Oh$1SR\!$eO226f5QRXfOO!#]J<!-cX%!'V6%SR]!#]J&R^p+01W!t~/4!#XS$R_!t|$f>f8f7!#]X-QR_QOV!uC%B!#AH%]QR!8\K$!#]RAA!|p%`O!#]R&OQR`O3SRaeSRbQRa!#]RFKO4O2SRc!#]R1RcO1SRd!#]R$Re!#]RBRcQRd!tn&Rd!#]R0lO4SRfQReQ4^Q@I!#]H+>O!#]H%Rg!#]H;>!sR-!#]H->!#]H5EO4SRhQRg!#]H>!A9t%SRiO1SR!;DC&1kQR!:yP$Rk!#]E%@O!#]E0@!sE%l!#]E+F!wF%!$J='k!s>/O2SRnQRmQRn!#]K2H!#6_/!$jU%G!#]K%RoO!&O/,Ro!#Y5$!#]E>R!x0%pO1SR!&&4,Rp!tS%r!#]B8!2y\+!sW%!s;'!#[m$=!/w:/!#]<%!/e<$!sW%!s6$O!+xm3P!#Mv/!sd'!#]@6[!tN1!s;+!tN%Hk!tN2!+pT&!sU&It!#]/-K`!t@3s!#[Z1!ts'!s;'!$L4-QaO2SRs!sg1}!#[\1!#]-2_O!#]-,P2O2!sm$!#?@'!#]''!#[N&!#]$/H!&dw%H@!#\}/!#\z+!#[U&!#\w/Q!%4k$QQfQ!&lT8!?j1'!$KA4!?iD&Q1!&lT5b!s^4!#\h'c!sA&SRt!s8,!sh,!#\e,!sP,ueQRuQ4}!#[E&!#\_,F!#\_+PAO2QMG!vR1!#[B%!#\Q0!,ob%MK!#\Q/Q57!#[Z'!#\K-Q!za&Qs!vD4!#[:%!$Iz,U!v-2!'VB%!sH-WQMV!uf2!'VI&RveQRv!#[~+!-KB+!#[{0k!yA,qQPPO2QQ|!um1!#Z70!#S{0!3V3%PS!#S{/!#[c+!#ZO'!#Su-R2!#9A%2Q!&ns8!,r1'!#[H4!?ey'1!&o&5n!s^4!#[B'!+m|'Rw!s8,!vY2!sP3xeQRx!#[<%!#Yy$!#[9/g!#[9+P^O2QR;!vV0p!&g_,!#[3,N!;E}%NL!#4;/!#[0%!&g@&!#[,,!&g3$\QNMQ!&fM5!&g3&!$Hi0!&fc%1!&fM2!&f{2!#5m$!&fc$SRy!xV%!v30!sF/zeQRz!#Z}+6!yh4!#Xf,!yh+lO2QRH!#4'1!#Y6/!yh1!%N?$QPo!yh4!#YN1!yh0!vB&R!vB4!#Xq1!#ZG5:!yh9!sC2!s^+!#J2-!#3q2!#J\1{eQR{!$Ga?!%8~/r!%q#/!=Xb,!&`I`!%'s$:O2SR|!#TK8!#SW9Pv!$FLFR|!%6Q'Gj!$1|+!$DG`!w1$!$03$0f1O2SR}O3Q26f!,Aq&!,B-%Gl!#=e/!$BX:1!%H;%!#NB%3p!@Ab&!z'$!#Oy&!+#G$R~!#N^$!$sh$44p!/+j%!s\%B!$B\+6!s}32p!6oF$!#9_$S0QR!#G`$43O!#R/,!u0&S!#OY~!#OY~!#OY^!/u@Np!#O_33PQR!#KX&3eO:QR[eO4!$4C$30QQ6!s4/!#M|$7p!$+\$!#FZ&>!#N2;!$aw$1p+03=O!&]]$!;ml$8!'6Z+p+!9h31Q4O3SS1f3!;mU2!$&z$!$%I$!$$4$QEQ!$#Q/QGQQHQQIQQKQQLQQOQ!#}M1QQQQRQQSQ!#|;1QUQQVQQWQQXQQYQQZQQ[QQ\QQ]QQ_QQ`QQbQQcQQdQQeQQgQ!#vb$QjQQkQQlQQmQQnQQoQQpQQqQQrQQtQ!#si$QwQQxQQyQQzQQ{QQ}QQ~QR0QR1QR3Q!#oi$R6QR7QR8QR9QR:QR<QR=QR>QR?QR@Q!#ln$RCQRDQREQRFQRGQRIQRJQRKQRLQRNQ!#hn&!~K-!s%4!&H/,!&G>D!&FE~!&FE+!&EWf!&E8~!&E8N!&Dc,=!-#&~!&DcNO1Q41QO2Q!&D'$O4Q6cQ!&Co$O6QO7QO8Q!+]&~!+]&ORTQRUQ!#as/RWp!#aW$!#ah0!&:<&;O!#ak>>p!#ap/Ep+03G!+],3!5hY&0!+@r~!+@r~!+@r~!+@r4!%CE$!#7e,!$Aq+kQ1lQS!+>Q$2!;Sq03A!#h?13@!#X^/!6Ee$3?O3SS2O3O1SS3O1O!%G%$jQ1I!%+U'B!so3A!so&R\!s}$!#i%+SS4O!0vd,4;!0YD'!+>{$lQS!/4x%;!#H7&!t0+!0UL$SS5Q!sk'3x!sk:!tL&Y!u6+!&]T$S7!s~7!sd,A!sd/!u{%!/A;%@!u7$!ti%S5!tL,\!vl2S!A<c$2!vu2S6!v^%8QGn!s8+2O6QS3!s8,2!03j$!|:$!@Hm%X!0w#'!s=+!t<0!/qS&!%Km$S4Q1!;XQ&;!'Kb+!;XQ,!?f4&L!s<$!;XN&:!'LK-!sF'O4!'X1$!;XI%!s2&!z%7m!s0&O4Q=!uB$K!$Z8%A!%4/$S9!u#&!$Z99!uK$sO2SS:!s;13JO2SS;O4SS<QR^O3SS=!;XJ3!#e6$!#c]$!#bR$RjQ!#ar/Rl!#a48G!xW0E!%8n'!wq%>O1SS!,X<&1kQS!%0&$S@!#a:@QO4O2SSAO1SSB!sd-!>@$$S!,[I9!3\6'SD!sZ'!s>'!#_m$;Y!#7z-SSE!#a@%!0H:%S!']1%!s9$!#aC4O!#aC5SSG!#aF8!+:$'S!$CE&!s>+!$?`-Hi!sv3IQ4s!,S_'S!#RD&IqO!,[20!,Rg%!sd3K!#ab+!$?+'SL!s]'!s>'!#ae$Q^!sb1M!#a]+!$>z'SN!#a`2^O!%-Y6!#b6&O2QO!;~k-SO!#ar+!$?8'SP!#au%RsQ1dQQa!#am/SSQ!#ap+!$>v'SR!+C60!/oA%H@!$0=0SS!#av+!$?''ST!#ay5!$>V'S!#^t-SSV!#b#+!sI,W!#b&5!#bE&SSX!s8,!sn,Y!#b,/!sS,ZeSS[QSZQMAQMDQMEQMHQMIQMLQMMQMPQMQQM!$~\&!+7k&S\eSS]QS\!#`,+!$<0'S^!#`02!-T12!#`^0O2QPM!wi/_!#`B+!$<I'S`!#Y[/!$<7$dQQ!-\-1Sa!#`H+!$<7'S!>Qb0!#a%$\QPS!wq2c!#`N+!$<5'Sd!#`Q5!$;`'S!'PX-SSf!#`W+!sI,g!#`Z5!,P>'Sh!s8,!sn,i!#`]/!sS,jeSSkQSj!#``%!$<:%Sl!#`c/f!#`c+!#_1$!#a/$O2QM]!w+/m!#`p%!$<I%Sn!#`s/!$<<$dQR;!#3k/SSo!#`v%!$<<%Sp!#`y0!<~A%N!<~A1Sq!#`|%!$<I%Sr!#a#2!$<3%Ss!vp0t!#a,%!sD'u!$=$,N!y7%!sR+v!#`~+!'I~%SweSSxQSw!#a%+!$<''Sy!#a+26O!$=$66!zd-!0V}-Sz!#a>+!$<D'S!-d%0!$<2$dQRH!zd2|!#aD+!$<2'S}!zd1!#pd%P!3x51S~!#aJ+!$<0'T0!#aM5!$;['T1!vr/T2!#aS+!sI,3!$<q5!0m0'T4!s8,!sn,5!#ak/!sS,6eST7QT6!#S%~!#S%~!#S%~!#S%~!#S%;!;Qp2!#S%~!#S%c1\!&o2%<O2ST8!&oQ$3!;R<`!s+5!#SB^1!$7Z,!$7@01!#EQ/o!#RK&!$7@1T9!}Z,!<F}'T:QR~!#T<%!s;$r!sH4;p!#fB&@!sB,!tV%!#Sd$<!#TQ'np!/m;&np!%Z9&?p!%Z\%1!&H]+H!&pO7;O!;9;%T<!$pi%1!;R^~!;R^~!;R^~!;R^/!#ff&!#L3ZS?QS@QSBQ!#Jj1SDQSEQSFQ!#IN1SHQSIQSJQSKQSLQSMQSNQSOQSPQSQQSRQSSQSTQSVQSWQSYQ!#CiF!#CW$S^QS_QS`QSaQSbQScQSdQSfQSgQSiQ!#?f$SlQSmQSnQSoQSpQSqQSrQStQSuQSvQ!#<a$SyQSzQS{QS|QS}QS~QT0QT2QT3QT5Q!#8pF1!&hR4!,hW3L>Q8!$A2$!&hh6O9!s_<9WQ!>@x+!&h62!,4+I!,N=1!&hjQ:Q!,ME0r!+I|'Mhf6QLoO!/H}8!+JJ/!,2EJ!->xD!&ez~!&ezp!%%h9<:Q!,06h!$OhD!&eG,!;Qu2!#<Kz!,+ZU!'Cj$xf6O2ST!0~i'!&eA7:!&eA142QMtQ!&dz$!'-E$@O2QLy!'-5-9AO3!s6$\!t6$!@G+%NbO2!#i^~!#i^K!,+2,T9QT:!#K-$4!%Aq$!#<[0!#<I%!#YM$!sH&!#<V6!&e0'!#<N6!#<I+G!#<I$!+?h%!%@{&!sr&;O!&}|~!&}|~!&}|~!&}|3?EQ2nQ?FQ?!vl$K!;@2$S<QR^Q!;RU33K!#@@'>!;?^'QS<O3ST!,4W%!1_`'!s<%!xH&3KO!;RP4T>O1Q!s^'T@!;RP'!sS$!;RP$TAQ!;RP0!tP$!sZ-!#cw/2KO2STB!s`%CQ!;P_-T?Q!;QR,T@Q!;Q'5T?Q!;P5,T@Q!;Oz/S<!;Oz+TDO2STE!;Oz$TAQTEQ?YQTCQTD!#@#~!#@#~!#@#~!#@#<Q?\Q!;Lu+4<O!;Lu7!$5?$^!s3/!+nJ%\!s=13!;Lu-!#H,$!;Lu~!;Lu~!;Lu~!;Lu/!~g'!|s3S!1;t%S;Q!|a%eQTC!;L{%!#ng&p+03BQR]Q3K!#mo^!#Hb~!#Hb~!#Hb~!,m4,!,k8D!,j1f!,i\~!,i\+!,i=f!,hhf!,h;D!,gPPL!#Es6O!#[D~!#[D<!,g0$!,f|'!,fr$LcQLdQLfQLh!'lG%T8!'KI~!'KIQ!#Dh$!#D[4!#DI3!#Do$!#Y~gT<!sx$!#Yd~!#Yd~!#Yd~!#Yd~!#Yd~!#Yd~!#Ydg!-o=O!-nD~!-nD~!-nDz!-moD!-m7J!,\L%!/%o~!/%oL!-ln'!-lX1K2Q!-l/-o!'\S$!#7K~!#7K6!#7EAp!#Tw$!#7J-3!#7;=!#76+H!-kr-RS!#Td~!#Td~!#Td~!#Td=^p!#T[&2O8O6O8Q?_!s9%!$851!$8L%O4QS=O3!;n@'!;n3;Q?bp!$9F%3Q!;l}@!s+$;Q?fp!&OF$KO2STFeQTFp!0TB&Yp!@@0%!/wJ'Y!#U:%M!/wJ+Gdp+01Zf<p!&@J$^!s-&oO2!/DA+NO!/DA%TGg04IEQ1CQLNQ2QQTG!s?&HO3STIf0f;!$x|6OdO!$xm&RQOdO3STJeSTKQTJ!$xmFNO4O2STL!$xm1TLO1STMQ1sO3STN!$xmBTLQTM!t_&TM!$xm0oO4STOQTN!%WA+A!%WA1A!#RY%STP!$xw;A!sR-!$xw-!+#$$!$xw0HO4STQQTP!$xw>P!$xw%TRO1ST!>AJ,T!:cQ$TT!#>8%CO!$xw0!%Wu$TUQRqQRr!$x}+JO1O1STV!sp,!s>-O2ST!>Al23!0a~/3!B?u$!:D]%1STXO1ST!>Al,T!>Al$T!>Al9!%U1'T!>Al0!%U1'G!$:}0T!>AU%!$wz%ST!>AU+3P!$>'-9y!$<C1T!>AK9!/lE'T!>AK0!$w6%tQI}!sn1`Q4s!-hM'T!?um&K!=Ak;RO!-q}7Tb!$={+!$;f'T!&Jz'!s>'!$xb/f!sj3d!$>'+!$;n'Te!$>'2aO!$>',SUO2!sp$!$-R+f!$=t+!$;s'Tg!$xk/S!,Ib%SX!$=|0Th!$=|+!$;d'Ti!$=|/Rt!#Wc$Rt!$1K0Tj!$=|+!$wO'Tk!$=|5!A`t+!$1H,l!$=y+!sF'STm!$=y5!A`Z'!s5+!sk,n!$=v/!Aa['ToeSTpQToQ4}!%T:'Tq!$y',NQ!$y''MOO2QQs!vp/rQ54!%T<'Ts!$y10!$v;%MS!y,0STtQ57!$>j'Tu!%V\0!=9e%M!=9e1TvQ5:!$xK'Tw!%V\/!+a,&!vT/xQ5;!s?'STy!sV,NDQN!,aJ'STz!v7&!+a7&T{eST|QT{!$@J+!$>,'T}!$@J2m!z0,qQSeO2QR2!v>/~!$@;+!$>2'U0!$8U/S!-pR%S!-pR1U1!$@;+!$={'U!$rv1!/m4%R!/m41U3!$@;+!$x>'U4!$@;4!-gK'!vZ/U5!$@8'!-gk+U6!$@844!A^5'!s5+!sk,!/u=/!sP+SU8eSU9QU!/u=&!$>1%U!/u=0i!$@5+SsO2QN!$D1-U!/u3&!$>6%U!/u30!+`n$dQN!?s61U=!$@'%!$>>%U>!$@'/Ry!vj&y!vj2?!$@'%!$xu%U@!$?L,!,XX/UA!$?v%!+`~%UB!sP-P!xr%!sR+C!$?v+!+aB%UDeSUEQUD!$?v+!$=Y'UF!$?v29!z8/T1O2QR!vB0G!$?g+!$=^'UH!z80T!,%P%T4!z82I!$?g+!$=O'UJ!z81!}^&R!}^2UK!$?g+!$xx'U!%Tq,T:!vQ0M!$?U+!$4z'UN!$?U5!A\_'!s5+!sk,O!$?R/!=#F'UPeSUQQUP!#|DB!,PW1!'nM&!'n?'!$+V'9R!-S[3UR!sf&!s/+!$-N'!'oG'L>!/t23!-o;'!'o|%JO2!$-T;!tM,X!/s|9!u82!-p--!tG'!$-@1!$-D/!-n+~!-n+p!/poD!-ml~!-ml+!-m?~!-m?+L!';2C!/p8-!$/^8Je!#W;@JdQ6C!'7\,!1LP=!#g|~!#g|:EQ41Q!-ll$!$DB'1\f<!'l&$USQ1\f8f=O2SUT!$-=-K3O3SU!2C3&K5!-OR'!s8&1^f=!0{_$!$-U'!#5n'L!,oT%L!'id$!#h}o!s+%!$E7g5QNY!$Dd&UV!$Dd+!Aj?'UWQMz!#Y3%?O!'9%&!sE$r!sR4Xp!,Gy'!t'%!sG+f6fYf_!,Go,!%#+$p!$r2%!&xB$Dp!,H''p+03K!$/F'!vt+!-l|'>O!#S[%UYO2SUZQ1dQUY!w1&!#j4~!#j4~!#j4~!#j418Q4;QTHQ!2Lp%kf0O!-3/&1nQ6<!$-D$!|s$xg04Id!#WS$!#WE0!#W%$!#UP$!#T;$TSQ!#S[/!#SI'TVQTWQTYQ!#R:1T[QT\QT]Q!#Q$1T_QT`QTaQTbQTcQTdQTeQTfQTgQThQTiQTjQTkQTlQTmQTnQ!#KF$TqQTrQTsQTtQTuQTvQTwQTxQTyQTzQ!#H`$T}QT~QU0QU1QU2QU3QU4QU5QU6QU7Q!#E+$U:QU;QU<QU=QU>QU?QU@QUAQUBQUCQ!#B>$UFQUGQUHQUIQUJQUKQULQUMQUNQUOQUQQUPQJfQJlf0QUVQ!|V3!|:Y!|0,K!#bc'UZ!{V~!{V~!{V~!{V4!,NjcCQ8|!&\2'!,Nb:!/d|${!/dw:!|=~!|=~!|=~!|=2!#H0P!$MN@Hz!#F]/!$OL3l!+8x1!/8-4!,rW-!#H~1!$NF9!#G$~!#G$~!#G$~!#G$~!#G$3!#v7@D!'VXA!#Et~!#EtRUSQ!#Ea$!#ET$K6!'V+`!#Dej!#:f5!#D>+!#D+h!/1u1UY!+Vg%!'VI~!'VI~!'VI~!'VI2O5!#oq%TIO2g04K?!#sr%THO3O6!#:+~!#:+~!#:+~!#:+Y!'|UE!#Y<'!'|^$!$`OP!'iz$m!'iI$!'|m$!'|XF!'{_~!'{_+!$0ED!#9VD!0K&~!0K&+!'iFD!'hfJ!-kW%B!$0E~!$0EK!'{I'K1QH;Q!0Hw18!$^u$6gQ1\Q2Wf!/E;d!$0HX!#Lc:!,vm3p+046!#LcQ!uQ$!sd$!#8f~!#8f~!#8f~!#8f2;!$-D$f<!w@%!$,i&4e!s>63NO4!uJ$43!sD&!,Xj&!$-w&!$[~&!<Z^72<O4QQ!<:a,!<<L7!sL$!<<L1LO!6b:/!<u'1<O!;wR3!sW/?hQ@K!$-x2!sx0!;@{3<O!;@{3!sx0!;#Y3!sW$l!sW=!9&k3<!9&k4!sW$SU!;@{<!sZ$q!v7?!:8z1!sW$r!sW@s!sW5s!sW@t!sW5t!sW@u!sW5u!sW<!9@L4<!9@L4!t03w!sW5w!sW6U[O2!s$;!6g/,!s/~!s/@!79vf!A?B+3YO2SU\!'db/!=y5$U]!'de%!6V`7!sg+1R!'`1%p!:bXB!:K,Vp+!:bX/!6WV$A!'dh%U!%fi&3ofQ!6h|6UQU\Q!u>$!9-w+!u5&!8]`6!tnQ!7dF5U!79Fi!$1T$p!3>s%3`!7%L7Y!$80+!&:~+!6h'&WO3O3O!6`@7c!6Xp%!+qc%_!7%L0QO!6Xj0a!s;%!|U%!6Xg6!/Zr%_!6u';b!7%L]S!6tb=RO2SU!1+`%U^!3Xy&!{R%!$?m'!4$Y/S!#8'12QO!6gM@tfp!s{$U!9_01!6Wj'S!6tbGZQ1!3NG%!6`u%QU^!9/%~!9/%~!9/%4!~]%8Q!#=?,3u!$A=2!9BY/!#=e8?!#=e4O!#=e??!#=e4O!#=e0!x]2?O4QOi!#=e=?!#=e4O!#=e??!#=e4!sW+@j!u0,!#=71?!#=74!s],iQ@k!xp3!vXA@!vX5P!vX@@!vX5P!vX1@SQQM!vH>@!vH5P!vH@@!vH5!sW0!#A/3@!#A/4!sW$SU_!vv<@!vv5!v#2!#A/1@!#A/4!sW3s!sW5s!sW@t!sW5t!sW@u!sW5u!sW<!#A/4@!#A/4!t03w!sW5w!sW6U_O!#409!#@a~!#A,~!#A,1!773+3]O2SU`!#A,/g!#A,$a!#A,%Xp+!7$14!#A,+!&+b$!CZTE!6qS[p!#?Q'!#A,$E!#?L%!4ru%DQ3ofU!#A,6YQU`Q!u>$!#A,+!u5&!#A,6!tnQ!#A,5Y!#A,i!wL$fp!27e%3d!#A,7]!#A,+\!#A,3[!#A,<g!#A,%!8E+%c!#A,0U!#A,1e!s;%!|S%!#A,6!23L%c!#A,;f!#A,]W!#A,=VO2SU!1u`%Ub!#A,FW!#;N2U!#A,Axft!s{$Ub!#3N0!#A,'W!#A,G^!#A,'!@AL&Ub!#A,~!#A,~!#A,6f!$Qo$!#=&8B!#=&4R!#=&?C!#=&4S!#=&0!x42C!3{>3!:`{0!#=J3C!#=J4S!#=J?C!#=J4!sW+@!=LK+!#<t2C!#<t4S!#<t?C!#<t4!t6,oQ@q!y03!vc<D!vc5T!vc1@!:Wp2!sG0!vS5D!vS5T!vS@D!vS5!sW0!#@w3D!#@w4!sW$SUc!w%<D!w%5T!w%@D!w%5!sW3s!sW5s!sW@t!sW5t!sW@u!sW5u!sW<!#@w4D!#@w4!t03w!sW5w!sW6Uc!#3v6!#@u~!#@u~!#@u,!7Bo;fY!7Bl@!#>g+!7Bc'!#>g4!#AC2p!#>{?!#>g5]!#>gi!7B62!#>g7aQ!7ARJ!#>I0!7AO%!7A=-BAQBB!#=VG!7?}$!7?U$!7>T;!#<%0!7=pL!s-&!#;I~!#;IX!#7-3F!#7-4V!#7-0!#:k1!47'4!:_:0!#7>3G!#7>4W!#7>?G!#7>4!sW+A!#9H,!#6h1G!#6h4W!#6h?G!#6h4W!#6h?G!#6h4!tg,1QA!#AX3!vc,@!7|x23X!vS@H!vS5X!vS@H!vS5!sW0!#:k3H!#:k4!sW$SUd!w%<H!w%5X!w%@H!w%5X!w%@H!w%5!sW3t!sW5t!sW@u!sW5u!sW<!#:k4H!#:k4!t03w!sW5w!sW6Ud!#3@6!#:E~!#:i~!#:i+1p+!8#N7f]!#:i6!8#K+!#:i+!8#B'!#:i4!7Vs2p!#:}?!#:i5!7~y9!7xGT!s-&!#7[~!#7[7!#7&4J!#7&4Z!#3U?K!#3U4[!#3U?K!#3U4!sW+A:!#3#;K!#3#4[!#3#?K!#3#4[!#3#?K!#3#4[!#3#?K!#3#4!u@,9QA;!#7[9!vc5L!vc5\!vc@L!vc5!sW0!#7:3L!#7:4!sW$SUe!w9<L!w95\!w9@L!w95\!w9@L!w95\!w9@L!w95!sW3u!sW5u!sW<!#7:4L!#7:4!t03w!sW5w!sW6Ue!#78~!#78~!#78=!8bT;fa!#786!8bQ+!#78+!8bH'!#784!8-%7p+!8b3c!8[St!s-&!#Gmt!~z4N!~z5^!~z@O!~z5!<7A'AB!~L<O!~L5_!~L@O!~L5_!~L@O!~L5_!~L@O!~L5_!~L@O!~L5!uq,AQAC!#789!vc5P!vc5`!#6_?P!#6_4!sW$SUf!w9<P!w95`!w9@P!w95`!w9@P!w95`!w9@P!w95`!w9@P!w95`!#6_?P!#6_4`!#6_?P!#6_4!sW%Uf!#6]~!#6]~!#6]<fp+!9G77fe!#6]6!9G4+!#6]+!s?$d!#6]7!$2q'!9Fzq!9@E~!9@E8!s-&!#FoT!~G4R!~G5!#oX'AJ!}q<S!}q5c!}q@S!}q5c!}q@S!}q5c!}q@S!}q5c!}q@S!}q5c!}q@S!}q5!sW+AIQAJ!#6]:!#6+3T!#6+4d!#6+$g!w9<T!w95d!w9@T!w95d!w9@T!w95d!w9@T!w95d!w9@T!w95d!w9@T!w95d!#6+?T!#6+4!sW%Ug!#6&~!#6&~!#6&:!#DC$!#4I%!:-7,fi!#6&6!:-4+!#6&+!,QT$!:--~!:--3!:#N~!:#NX!s-&!#6&0AP!}><W!}>5g!}>@W!}>5g!}>@W!}>5g!}>@W!}>5g!}>@W!}>5g!}>@W!}>5g!}>@W!}>5!sW%!#5f7W!#5f4!sT$!#6M7!wY5X!wY5h!wY@X!wY5h!wY@X!wY5h!wY@X!wY5h!wY@X!wY5h!wY@X!wY5h!wY@X!wY5h!wY=X!wY5h!wY3!#5v~!#6B~!#6B'3ep!&WZ$!$:0%45O2SUh!$:q-4!+:;$Ui!$:q$!8ov+!:\~-!$:q+!6cX$!B}$E!:2<8p!#6tN!$:q$]!#6o$!8bs&\Q3ofm!#8P541QUhQ!u>$!#8P+!u5&!#8P6!tnQ!#8P441!8t0i!w_$>p!'2d%4<!#{0645!&_B+4!$:q2!/0d%!#{N64?!8t0%!$i{%;!#{N0m!$:q04=!s;%!|r%!8g@6!-hZ$4;!9%';>!$:q]o!$:q=nO2SUj!$:q%j!$:qFoQ<V!$:a6EkQUj!#3O0!#}P'o!:'GG6!$:S&4!,D6&Uj!$:S~!$:S~!$:S=!#9}3Z!#9}4j!#9}?[!#9}4k!#9}?[!#9}4k!#9}?[!#9}4k!#9}?[!#9}4k!#9}?[!#9}4k!#9}?[!#9}4k!#9}<[!#9}4k!#9}4!v~:\!v~5l!v~@\!v~5l!v~@\!v~5l!v~@\!v~5l!v~@\!v~5l!v~@\!v~5l!v~=\!v~5l!v~1!#=W~!#={~!#={15!#={+9O2SUk!#={/!%xx$Ul!#={%4p+!9M0,!9;}%!sg+!B:?&!5$5D!#>g3p!#<GS!#={$a!#<B%!9Lp%`Q!C+|0!u]/UkQ!u>$!#={'!u5'!#={6!tnQ!#={55!#={iCp+04Bp!%#W%4@!#={79!#={+8!#={37!#={<C!#={%!,Dw$4?!#={/31!#={1A!s;%!#={<!'>$$4?!#={;B!#={\33!#={<32O2SUm!#={%m!#={E33Q7!=]T7EyQUm!#={833!#={G:!#={'6!#={&m!#={~!#={~!#={@!#9J0^!#9J4n!#9J?!>s=43o!#9J?!>s84!sW4u!sW5u!sW<!#9J4!>s-4!t04w!sW5w!sW6!#9J7!>ww4!sT%!xk,!vK<`!vK440!vK@`!vK4!sW4u!sW5u!sW<!vK5`!vK4!t04w!sW5w!sW6!vK8`!vK4!sT%O!#<m~!#<m~!#<m8!,gE+4=O2SUn!#<m/G!#<m$o!#<m%8p+!:8/,!9}g%!#<m+6!#<m$!5>8D!#=Y3p!#;9S!#<m$!,gN%!:7o%3dQ3ofu!#;7+SUp!u`/UnQ!uA$!#<p+!u8&!#<p5!tqR!#<p59!#<piGp+04Fp!,e+%4D!#<p7=!#<p+<!#<p3;O3O3SUq!#<s8G!#<s%!,dv$4C!#<s05!#<s1!s;&3SUrQ!#<v:!&<5$4C!8[V%Us!#<y5F!8[V3Ut!#<|M7!8Zk$UuQ!#=#76O2SUv!#=#%v!#=#%SUwQ!#=&>7QFk!$gb>!&EM'U!~^$UvO4SUxO3SUyQ!#=D47!#=DG>Q1eO2SUzp+04!,wn%QUvO2SU{!8ZT3U|O!#=M~!#=M~!#=M,!#9O0!>o144!>o1?2!>gY44!>gY?2!>gY44!>gY?2!>gY44!>gY?2!>gY4!sW&!#9O7!>l+4!sT%O!#<r4!up1d!up54!up@d!up54!up@d!up54!up@d!up54!up=d!up54!up,!#;s~!#<?~!#<?1=!#<?+AO2SU}!#<?/K!#<?$~!#<?%<p+!:}P,!:im%!#<?+:!#<?$^p+!A|EA!#='3p!#:`S!#<?$i!#:[%!:}8$3hQ!Az^0SV0!u`/U}Q!uA$!#<?+!u8&!#<?6!tqQ!#<?5=!#<?iKp+04Jp!'tg%4H!#<?7A!#<?+@!#<?3?!#R1<K!#<<%!'lV$4G!#<<09!#<<1I!s;%!|o%!#<96!DHu$4G!#R1;J!#R1];!#R1=:O2SV1!#<0$V1!#R1F;!$Sg29O!9QHC]p!Cd|%2QV1!#3p0!#<7';!#<7GB!#RU'!EJ6&V1!9QKMV!#<1~!#<1s!#8f0!>ea44!>ea?2!>^\44!>^\?2!>^\44!>^\?2!>^\4!sW&!#8f7!>c+4!sT%O!#;V2!u=1h!u=58!u=@h!u=58!u=@h!u=58!u==h!u=58!u='!#:W~!#:{~!#:{1A!#:{+EO2SV!/aA/4OO1O2SV4!#:{%@p!#xs-!;Vp%!#:{+>!#:{$!-uq,p!4:~8!#;g3p!#9DS!#:{$m!#9?%!/b7%lQ3of}!#:{-5!u`/V3Q!uA$!#:{+!u8&!#:{6!tqQ!#:{5A!#:{iOp+04Np!%fZ%4L!#:{7E!#:{+D!#:{3C!#:{<O!#:{%!C+$$4K!#:{0=!#:{1M!s;%!#:{<!@`q$4K!#:{;N!#:{]?!#:{=>O2SV!0QG%V!9UKF3?Q@T!#:k6FEQV!9U,93?!#:WGF!#:W'B!#:W&!9U,MSV!60&%!#:W~!#:Wl!#7g0!>[g44!>[g?2!>U=44!>U=?2!>U=44;!#7g<!>Ye4!sT%!y4-!tb5l!tb5<!tb@l!tb5<!tb=l!tb5!sT$!#9I~!#9I~!#9I3E!#9I+IO2SV8!#9I/S!#9I$9!#9I%Dp!#tA-4Ap+04!EgC,B!#9I$fp!4[OB!#:53p!#7jSOOp!$9Y$mp!#t%+0!4N/%!<6}-V:!uc/V8Q!uD$!#9L+!u;&!#9L6!ttQ!#9L5E!#9LiSp+04Rp!&2i%4P!#9L7I!#9L+H!#9L3G!#9L<S!#9L%!5=-$4O!#9L0A!#9L1Q!s;%!#9L<!%ip$4O!#9L;R!#9L]C!#9L=BO2SV!+%k%V;!#9LFCQNf!#9L7JQV;!#9L9C!#9LGJ!#9L'F!#9L&;!#9LN<!#7d%!#9L~!#9Lg!#774!>Qp44!>Qp2x!#7#2?!#7#-o!#6o2?!#6o&!#7x830!#7x4@!#7x;!sT%n!sT62!#7v~!#7v~!#7v/I!#7v+MO2SV=!#7v/W!#7v$>!#7v%Hp!#oG-4Ep+04!>hs+2F!#7v$jp!0+lB!#8b3p!#6<S!#7v$!#67&!#o%%4!4_#4SV?!uc/V=Q!uD$!#7v+!u;&!#7v6!ttQ!#7v5I!#7viWp+04Vp!%y<%4T!#7v7M!#7v+L!#7v3K!#7v<W!#7v%W!sP%S!#7v0E!#7v1U!s;%!#7v<!%`a$4S!#7v;V!#7v]G!#7v=FO2SV!+~F%V@!#7vFGQIK!#^1Bip!<P6$O2QV@!#829G!#82GN!#82'!DVC%QV@!#82N!#7R&!#JX~!#JXj@<!#6`2B!#6`,@=!#6P2!>Bh$A!<5c~!<5c~!<5c-4!>BU+4PO2SVB!#6P/!>BU$VC!#6P%!#iS'4!}B$!#6_$!#6P+!-/7$!-jhE!#77-p!#6_X!#6P$!>BU%4!-v+$4!>BU&!<5c64LQVBQ!uA$!#6M+!u8&!#6M6!tqQ!#6M5!>BUi4Zp+04Yp!%nW%4!>BU74!>BU+4!>BU34!>BU<4!>BU%4!>BU$4!>BU03!>BU14X!s;%!#6M<!9`x$4!>BU;4!>BU]3!>BU=3IO2SV!9n<%VD!#6MF!>BU23H!#mhDlp!;e7$O2QVD!#6]9!>BXG4!>BX'4!>BX&VD!$A?~!$A?~!$A?4p!}B$A!<5s~!<5s~p+04!>7o+4OO2SVE!#5n/Y!#5n$F!#5n%!#5i2p+04FQ!;{7$!#5_?!;YU$!#5__p+048!#5d$7!#4$%!#xm%6!#5d%!<5s64KQVEQ!u7,!#5g&!u1&!#5g6!ttQ!#5g5K!#5giYp!#49&!t|$V!#5g7O!#5g+N!#5g3M!#5g<Y!#5g%!#DG%U!#5g0G!#5g1W!s;%!#5g<!9qP$4U!#5g;X!#5g]I!#5g4E!'Fq%ES!#5ZFIQNv!#5JBkp!5=3%2QES!#5J9I!#5JGP!#5J'!Fr]&ES!#5J~!#5J~!#5J+p!|x$A!<5V~!<5Vx!#IO&!|1$O2SV!?X|/4!'VL$V!?X|%!#543p!#e4/2GO2SVIp!0YIG!#5A`p+04!E/t$46!#3_%!,2X$45!#5F%!<5V64JQVGQ!uD2!#5I$!uA&!#5I6!twQ!#5I5J!#5IiXp!#3s&!t|$U!#5I7N!#5I+M!#5I3L!#5I<X!#5I%!=rj$4T!#5I0F!#5I1V!s;%!#5I<!#Dy%T!#5I;W!#5I]H!#5I'EU!#51?H!#Ce2F!#CeDjp!;ed$O2QE!<RZ93H!#5AGO!#5A'!<lU&E!<RZ~!<RZ~!<5'$45!#59~!#59-!#50]!#^{8p!#aA;!#_+~!#_+2!#X_~!#X_Pp+02!<I#~2!#:=i!?4j+4LO2SVJ!#:=/!?4j$VK!xO&!xJ3p+04!EQJ,E!#W@$!#fe?!;ZW$!#fe_p+04!?4j$4!?4j%4!/C1$4!?4j&!<5'64HQVJQ!uAB!:H&$i!zm3!t}Q!zm6!?4vi4Vp!#eE&!u#$!?4v74!?4v+4!?4v34!?4v<4!?4v%4!?4v$4!?4v03!?4v14T!s;%!#:@<!#;/%!?4v;4!?4v]3!?4v$SVLQ!#WO7EO2SV!-<c%VM!#HsF!?4y23D!#:hDhp!5`3$O2QVM!#:h9!?4|G4!?4|'!#q2&QVM!#:h~!#:hpp+02!<H]y!#59f!#dj+4KO2SVN!#59/U!#59$O!~v&!#bo7!#59+D!#59$!#54?!7G2$!#54_p+044!#59$3!#3I%!$er%2!#59%!<5-64GQVNQ!uAB!#59$!u7%!#5<0!u$Q!#5<5G!#5<iUp!#3f&!u&$R!#5<7K!#5<+J!#5<3I!#5<<U!#5<%!$,:%Q!#5<0C!#5<1S!s;%!#5<<!#ux%Q!#5<;T!#5<]E!#eb=DO2SVP!#59%P!#59FEQH!:E,7FAQVP!#4m9E!#4mGL!#4m'!GUr&VP!#4m~!#4mhp+02W!#4eo!#4\fF!#4\+JO2SVQ!#4\/!7%N$VR!~A&!#ad7Q!;ux$!#4M?!;[X$!#4M_p+04!Em+$42!~_&!19H%1!#4R%!<4U64FQVQQ!u7B!#4R$!u7-!#4U-!u'Q!#4U5F!#4UiTp!#3#&!u,$Q!#4U7J!#4U+I!#4U3H!#4U<T!#4U%!>a0$4P!#4U0B!#4U1R!s;%!#4U<!#CZ%P!#4U;S!#4U]D!#4U=CO2SV!#d]%V!#d]GD!#Bh2!7k_8QFLQV!#dY:D!#4eGK!#4e'!#_{&V!#dY~!#dYap+02V!#4]f!#UR^!$FG7p!$He;!~#%!#432!$F\~!$F\$!$@K~!$@K0p+02U!w\^!#9%f!$;u+4HO2SVT!#9%/!+A?$VU!wo&!#Yq7!#F_+A!#F_$!#9%:!$`0+!#9%[p!$`0'!#93$!?}j%4!-r6%!?}j&!<4>64DQVTQ!uAB!z2%!u78!z5'!u1Q!z56!?~&i4Rp!$L=&!u3$!?~&74!?~&+4!?~&34!?~&<4!?~&%4!?~&$4!?~&03!?~&14P!s;%!#99<!#:$%!?~&;4!?~&]3!?~&=3AO2SVV!#99%V!#99F!?~&23@!#999IQVV!#999!?}qG4!?}q'!#q]&QVV!#99~!#99Pp+02T!#4KT!#4Bf!#aM+4GO2SV!?oz/4Q!#4B$!?oz%!#_F8!#4B+@!#4B$!#4=?2^p!#4=bp+04!GC&$3o!~F&!/n]%n!65+4!u`/VWQ!uAB!#4B$!u7=!#4E$!u4Q!#4E5C!#4EiQp!~o'!u6$N!#4E7G!#4E+F!#4E3E!#4E<Q!#4E%!$li%M!#4E0?!#4E1!wU$?!#4E=!$[y%M!#4E;P!#4E]A!#4E=@O2SV!?p=%V!?p=F3AQ6h!#457GQV!?ot93A!#45GH!#45'!=ti&V!?ot~!?otIp+02S!#4,K!#3|f!#`8+4FO2SVZ!#3|/!ER~$V[!}a&!#^-7Q!;vB$!#3m?2]p!#3mbp+03o!#3r$n!}s&!/<0%mQ3of~!#3o6BQVZQ!u4B!#3o$!u4t!#3r5B!#3riPp!~D'!u9$M!#3r7F!#3r+E!#3r3D!#3r<P!#3r%!?N&$4L!#3r0>!#3r1N!s;%!#3r<!#B$%L!#3r;O!#3r]@!#3r=?O2SV!=9$%V!=9$F3@Q6!%KP7FFQV!=8\93@!#3rGG!#3r'!#=z%QV\!#3r~!#3r@p+03h!#3jB!#RP^!%+?7p!#\v:!}7&!%-Px!%+`J!$~Olp+03g!v|:!#7Vf!$w_+4DO2SV!?sU/4!/A~$V!?sU%!#V'8!#DT+=!#DT$!w<@2[p!#7V]p!%Fw'!#7`$!@l|%4!@l|$3kQ3of|!#7`6@QV]Q!u>B!yO%!u4~!yR2!@mEi4Np!%1^&!u?$!@mE74!@mE+4!@mE34!@mE<4!@mE%4!@mE$4!@mE03!@mE14L!s;%!#7f<!#8U%!@mE;4!@mE]3>!#7f==O2SV!?sv%V!?svF!8HP33<!#Qy9DQV!?se93!@m1G4!@m1'!%=1&QV!?se~!?se1p+03f!#3h0!#3_f!#]h+4CO2SV!'QA/4M!#3_$!'QA%!#[U8!#3_+<!#3_$!}L@2Zp!#3Zbp+03l!#3_$k!}Z&!->_%jQ3of{!#3_6?QV`Q!u>B!#3_$!u4~!u4$!#3b/?!#3bi!$t#$p!0OC%4J!#3b7C!#3b+B!#3b3A!#3b<M!#3b%!%R~%I!#3b0;!#3b1K!s;%!#3b<!%@_%I!#3b;L!#3b]=!#3b=<O2SV!'Qh%V!'QhF3=Q@N!#3R71QV!'QJ93=!#3RGD!#3R'!Hn8&V!'QJ~!'QJ%p!&vM$!<2[h!#\g,4BO2SV!?sd/4!5{a$V!?sd%!#ZQ8Q!HAq$!||@2Yp!#32bp+03!H+w$3j!}/&!-Mm%iQ3ofz!#376>QVcQ!u4B?!u4~!u44!#3:'>!#3:iLp!}d'!uE$I!#3:7B!#3:+A!#3:3@!#3:<L!#3:%!$tx%H!#3:0:!#3:1J!s;%!#3:<!#@e%H!#3:;K!#3:]<!#3:=;O2SV!?t%%V!?t%F3<Q@L!#3:7<QV!?sc93<!#3:GC!#3:'!AUD&V!?sc}p+03dQAQ!#OrW!%i07p!#YD:!|W&!%kA~!%kA<!#O~7!vLLp+03c!vD$!#6>T!%Z>+4@O2SV!?jP/4!/j{$V!?jP%!#Rd8!#BY+9!#BY$!v\@!+>c$!v\`!vZ$!va%!AZe%!,Ie%3gQ!Dg10!u]/VfQ!u>B!xo%!u4~!u4G!#6N5!sB$!#6QL!$v7'3!uN$!A[=74!-r0+4!A[=34!A[=<4!A[=%!$gE&!A[=03!A[=14H!s;%!#6Q<!#7@%!A[=;4!A[=]3!A[==39O2SV!,6b%V!?k$F3!A[=238!$PAD\p!;bD$O2QV!?k>93!A[CG4!A[C'!%ye&QV!?k>mftQA!<2#M!#Zf,4?O2SV!=;Y0I!#3;$!=9>%!#XP8!#3;+8!#3;$!}$@2Vp!}$cp+03h!},%g!},&!2Dd%fQ3ofw!#3;6;QViQ!u>B!#3;$!u4~!u4R!#3;-f!#3;L!~;$!}e$!uN$Ffw!#3;0wp!#30$!#3;&>!#3;3=!#3;<I!#3;%!%H2%Efw!#3;-7!#3;1G!s;%!#3;<!%&i%E!#3;;H!#3;3!sJ1f{Q!;|^X39!$\w%k!#3\88O2SV!3,i%Vl!#3\F9Q@E!#3LB[p!F[-$O2QVl!#3L99!#3LG@!#3L'!?&U&Vl!#3Ld!;{A$4A!;{A$4!-iV$VmQA!<1fD!#ZW,4>O2SV!&D|0!6LI$V!&D|&!#XA7Q3w!}3D2Up!}3cp+03!13O$3!13O%!-z8%3eQ!FUo0!uS/VnQ!u4B!#3F$!u4~!u4R!#3F-e!#3FL!$rk'3!uN$Efv!y+&C!y+&!&_~$Vp!#3[-vp!#3P$!#3[&=!#3[3<!#3[<H!#3[%!$l{%Dfv!#3[-6!#3[1F!s;%!#3[<!#@_%D!#3[;G!#3[Bz!#3[Z8!#@6=7O2SVq!#3X%q!#3XF8Q@C!#3XBZp!+6r$O2QVq!#3X98Q1ZQVp!#3YB?!#3Y'!<<Y&VqO2SVr!#3\Zp!<Jv'!#390UpQUp!z\/d!z\M!&M$3u!z\&B!z\&!6Zt$Vs!z\/u!zQ%!&LtKu!z>/!&Lt%!&Lb-UsQUt!yK3yQ!<0tX!9F2$d!s0$!y+-!&LM$!&K}$!&K';QVs!xD&!so%3Q!&JFD!xJ&!zV+5O2SVtO2SVuQ!<123!&?x,4<!1>A04FO1!1>A&!#SO8!#DH+!:;/$!8m%E!#5h[p!&kr'!#5r$!BM]%!=u\%3cQ3oft!#5r+SVvQVv!zB/c!zBM!$kf'3!u^$CftQVmO;SVw!z1,t!vP$!#5g+!6a@+QVu!y~%!BK{%SVx!zS7F!zS&!$`%%BftO6SVy!zV,4!#5n1D!s;%3SVzQ!#5q:!#6`%!BKm%SV{!#5t5E!#5t2SV|!{R3x!{RKSV}!{U35!{U+!H|B&SV~Q!#6A'!BKi$SW!0h^-eQVt!#67%t!sZ'W1Q!#6:>6Q>!#O:CXp!G#e$O2QVtO4O3SW2!|w66!|w$mO1SW3!|z$SW!|}$5O3SW5!#6I$QVu!#6J/!4>c$SW!{y$9QVu!#6B2SW7O2SW8O2SW9O2SW:O2SW;O2SW<O2SW=O2SW>O2SW?O2SW@O2SWAO2SWBO!<0U&Vv!<0U-cO1QWBp+03MQ::QVwQWAQ!<0PBQBhQ!</|G!$tB1!{_&!s'+BftQ!0e^64<!/2L$W!sL$<!0ea<!;q&$sO2SWD!s;13JO2SWE!0g;64=!,M@%!3V2$SWF!/rI&WGO3O3SWH!:8+$4AQV!~l$!$2Y0!+I5$bfnfmfjfifqfkQBnQWH!uI+[p!$Jj+]fnfmQ!<05-W!1/0$!u^%!</l%W!0r4$!sI+!5Sh%WE!sG+J!sG/!u4$!sI&F!sI+K!8C/$WLO2SWM!/sl>!-Kc$SWNO!,y}%p+01KQWNO3SWOeSWPQWO!,z$E4FO4SWQO2SWR!,z'1WRO1SWS!,z'$WT!,z'BWRQWS!tt&WSO!3DF2hO4SWUQWTQ4^QVkQ!,y|&3!0qB&SW!3DI;39!sR-!,y|,!Cc4%!3DI0@O4SWWQW!3DL?H!,y|%WXO1SW!,x<,W!%Hn$WZ!,1&$!E9$$!sC$!t@%!>We$W[!/8F?4JO4SW\O2SW]O1SW^!t--!3>8$W_!,z_'4!ECB$W!1Bw,!s>-O2SWa!,z_1!$1H,!{J$!#8&'O3O1SWbO1SW!1C%,W!@RR$Wd!,z_74!8]y'W!E9_'!s>'O!/80,D7O!,wa0Wf!,zg$4!CXD%W!1CK%!v}%!/9l24J!,kz/!sj'h!,zq7!;q>+Wi!#Gt&!s>'O!5ok0!s>%!E&B+!t,1jQ!7NG,4HO2SWk!,rl$W!5rF&WkO!,{=8!9LJ$!,{=4Wm!,{='4!3`o'W!sg+!s>'O!<0s6!3__&SWo!s|3!D>A+4!5jF'W!D>A24!CXa,!<0s,!s}'O2QWo!,mB,W!D>A+!tI-s!3c374!1DK'W!#<a%Wt!,{p0W!D>P+!sS-v!0S\74!0V6'W!,tx%W!,tx1Wx!,|&'!sS-y!,|&44!/>?&Q!,mu,Wz!,|&'!sF+SW{!,|&44!/ya+!s5'!sk,!D>_/!sP+SW}eSW~QW}Q!1BJ,4P!x}&SX0!<0s5QO2SX1!,|A+53QX1!yU&Q1r!s3,!tL+X2Q54!s>'SX3!<0s;RO2SX!8mp$SX!#A{$QX5!,|i0X6Q57Q!sL+7!<0s;SO2SX8!sM&!4cZ%X!4cZ0SX:Q5:Q!sL+;!3\D74TO2SX<!,}63X=Q5;Q!s?&SX>!3\J74UO2SX?!sc%X?!sc,!0M5%Q!sB&SXAeSXBQXA!,}K'4!5k;'XC!,}K1!Hq0$!/>o24!3cE&O!1C6+!s:-!tJ,D!,}i'!sE+SXE!1C674!3c{'X!3`i%XF!,vi0XG!,}{'!sS-H!0U?74!1EY'XI!wX&I!wX2J!,~5'!sS-K!,~55!7I0'!wY/L!,~5+!0XT'XM!,~55!7H~'!s5+!sk,N!,~5/!/C='XOeSXPQXO!<0s%!5l;%XQ!<0s/!4T/24!4T/04!4T/2SXR!<0s%!s@%SXS!<0s5!4T5%X!:@i%X!H\70SXU!<0s%!sN'V!<0s5!1E0%X!,{=%X!,{=1XX!<0s%!sN'Y!/?h14!4S~%!w6/Z!<0s%!0X@%X[!/yo14!/Ba$!s0$!s\,\!,~w'!sF&SX]eSX^QX]!,~w'5!-'='X_!,~w151O!/?o551!{d0!s:3!tL,`!-#='!sE+SXa!3mQ752!sG+!$:d%X!8p41Xc!-#O'!sS-d!0V:753!sG+!6$[%X!6$[1Xf!-#a'!sS-g!/@J454!{d7h!-#p'!sF+SXi!-#p45!/Ck&!s5,!sk,!FrT/!sP+SXkeSXlQXkQDHQ!<,N,m!<,N'mp+03OO!<,N9l!#M=$X!7$&$!s8%!;z/~!;z/~!;z/~!;z/-!,gf&::QWJQWL!#M=0!#Lg$!#K0$!#I}$WYQ!#IE/W[QW^QW_QW`QWaQWcQ!#GA1WeQWfQWgQ!#Eu1WiQWjQWlQWmQWnQWpQWqQWrQWsQWuQWvQWxQWyQWzQW{QW|Q!#?&$X0QX2QX3QX6QX7QX:QX;QX=QX>QX@Q!#:{$XCQXDQXEQXGQXHQXJQXKQXLQXMQXNQ!#6]$XQQXRQXSQXUQXVQXXQXYQXZQX[QX\Q!#3,$X_QX`QXaQXcQXdQXfQXgQXhQXiQXjQ!zg&NQ!<&B257!#Sv&Xn!<&B,5!>4?%5O!<&B;56O!#N|%X!/K?%!s@0!sz%p!{9~!{9~!{9~!{9?K!0J>3!{9~!{9~!{9~!{92!,TE6!,[J0!,nD+c!s+$dQ5bO3!,mk2;mQHyO3!s$%!4aD2Xq!,[a7!7_;-!/=C55!3F+$!7_=;f1QH|O4SXr!04Z`!7^o0!3mu%X!4Sj&SXt!,YjB!0goE!su-u!,\}~!,\}&!7]=f!,\[,!<:j\!,\P'!-fDFDE!-6/9!,\y]!,\g63|QI!,>b$If!#@~$!2zk+XvQ<IQ2JQ3}f9O2SXwQ!5BS$8O2SX!,]&&6Q1^f7f8O2O3SXy!#8''f!4Ad%!5_;$oO2SXz!#7h%!t-%!s+J!,]8B!-4b/m!/Rs2!/vw/4!8{I$4!8{I%!#a+$[O2SX{!#^n+lO1O1SX|!#:[/2;!#Bc&4n!8TW%1jp!+qJ&!t&$5p+02<O=SX!#79$P!#e{/!7C|%!tt+!v-$~!#:p~!#:p~!#:p~!#:p7!8Sy$!#|m$WIQWM!0bJ%WH!<><8!#jy0!<=s$Y0!#jX,V!#jy/!sG&1!sG/p!#jy0!sI&!0cn$SY3O2SY4!#Db~!#Db~!#Db~!#Db>ZQ!<;r,m!<;r'!#LK8VQ!#L>0T!#D'~!#D'~!#D'~!#D'7Y1QY3!zZ~!zZ~!zZ~!zZB\Q!<9O&Xn!<9O,!#L+;VQ!#Kr&Xp!z[~!z[~!z[~!z[?2!#K`~!#K`~!#K`~!#K`R!#Jf,!#IkD!#I-D!#HY~!#HY~!#HYTY!#HYTX!#HY~!#HY2!#HC$XwQXxQ!#Gt+V!#Gt&Xz!#3r%!#GjpQ!#F32V!#F3,X~!#56~!#56~!#56~!#567!#E~-Y0QY4!#E~,!<Gg-Q!<Gb&!$L<$fhQD_!$2W+p!$5=/@p+03`fU!$2^0Dc!#Fc0!<Ef%Y5!#FB+Dc!#Fc-!sG'6!sG/!#Fc0!sI'7!#Fc%8O2SY9!#?/~!#?/~!#?/~!#?/>iQ!<Cm,m!<Cm'!#Fc7Dc!#Fc0!<9m~!<9m~!<9m~!<9m-!#?--6QY8!zZ~!zZ~!zZ~!zZBkQ!<AJ&Xn!<AJ,!#Fc:Dc!#Fc-!z[~!z[~!z[~!z[>7!#Fc~!#Fc~!#Fc~!#Fc~!#Fc~!#Fc~!#Fcwh!#FcTg!#Fc~!#FcGDc!#Fc,!#3r$!#Fc~!#A5&!#Fc+!#56~!#56~!#56~!#566!#Fc/5QY9!#Fc+!<Ob4Do!#E~1!<N`$Y:!#E],o!#E~/!sG&;!sG/!#E~1!sI&<!#E~%=O2SY>!#>J~!#>J~!#>J~!#>J>uQ!<Lg,m!<Lg'!#E~8o!#E~1n!#>I~!#>I~!#>I~!#>I8;QY=!zZ~!zZ~!zZ~!zZBwQ!<JD&Xn!<JD,!#E~;o!#E~/!z[~!z[~!z[~!z[=<!#E~~!#E~~!#E~~!#E~~!#E~~!#E~~!#E~wt!#E~Ts!#E~~!#E~Ho!#E~-n!#E~~!#E~%o!#E~1n!#E~~!#E~~!#E~~!#E~A:QY>!#E~,!<X\3Dz!#E~1!<Wb$Y?!#E],z!#E~/!sG&@!sG/!#E~1!sI&A!#E~%BO2SYC!#>J~!#>J~!#>J~!#>J=E1Q!<Ui,m!<Ui'!#E~8z!#E~1y!#>I~!#>I~!#>I~!#>I8@QYB!zZ~!zZ~!zZ~!zZB3Q!<SF&Xn!<SF,!#E~;z!#E~/!z[~!z[~!z[~!z[=A!#E~~!#E~~!#E~~!#E~~!#E~~!#E~~!#E~v!<_u$!#E~P~!#E~~!#E~Hz!#E~-y!#E~~!#E~%z!#E~1y!#E~~!#E~~!#E~~!#E~A?QYC!#E~,!<a^3E6!#E~0!<`U%YD!#E]+E6!#E~-!sG'!GMM,E6!#E~0!sI'!GMM%YGO2SYH!#>J~!#>J~!#>J~!#>J><Q!<^\,m!<^\'!#E~7E6!#E~0!<T\~!<T\~!<T\~!<T\-!#>I-EQYG!zZ~!zZ~!zZ~!zZB>Q!<\9&Xn!<\9,!#E~:E6!#E~-!z[~!z[~!z[~!z[>F!#E~~!#E~~!#E~~!#E~~!#E~~!#E~~!#E~w;!#E~SE:!#E~~!#E~GE6!#E~,!#3r$!#E~~!#A5&!#E~+!#56~!#56~!#56~!#566!#E~/DQYH!#E~+!<jQ&Q1KQ!LGD+4AO3SYIp+02G!3II$Q!LGM94!3r6%YJ!s3$O4SY!3tV;4!3r/'YL!s;13JO2SYMO4SYN!3@N%!LG\2!#G'+!EBM$2!sB%2O1O!EoU%4?!:jA/4?!sM&!s9$!u56!tO'IO!3B'1!s8$3!3B'+!t=2!tY43!sB%3O1O2SYO!t\&@!t\1@!sP&O!%k,%!sg%YO!tD,JO!0}`7J!0}`&!sf9!wt%!sY&!s3$!%K5$!sT-!3u>&f0!u,04!u,%4!v`-A!u&1A!sM&!v`CL!v`4L!v`55!t=%5!v`76!sB%!IIN$!sk+M!v/9M!v/-6!tk,3K!sp2!t447!sB%!@Y|$YP!uj&D!uj1D!sP&!w-2P!tN,N!te9N!te-!sf6p+04E!wn/E!wn+7!wnA8!u,%8!v;1O!tT9O!tT-8!v;39!sp%!5Xr&KaSYQ!%kj+QO!%kz%p!+CY'O3SYRf:Q?H!~{&:!sR,O3!s:+YRO3Q!sq$!sa,f:Q?Y!sH'!s=$!sW,!t&&f9O3O5O3O5!t+,U!t^1YRO3!tz$L?p,!'9a/p!',L&Np!+t0&!&O/$f;p+03kf0O;!vb,;!up%!Gpv$!LcV-!2Y&-34f<!sN%!AFc$Y!%A\&I!y91I!sP&!xQ2!>=P,S!wc9S!wc-!sf&SYT!si/!v8%!y<-J!y<+!sW+U!#UC%VO2!#F/0!%ex1IO1O1SYWO!%ex,XQYWO3SYXeSYYQYX!%exFSO4O2SYZ!%eu1YZO1SY[Q1sO3SY\!%euBYZQY[!tq&Y[!%eu225O4SY]QY\Q4^QVL!%eu+!%kf'Y^!%eu;F!sR-!%eu-!%xw$!%eu0MO4SY_QY^!%eu>U!%eu%Y`O1SY!IS?'kQY!IY^$Yb!#I|%HO!%eu0!&34$Yc!%eu@WO4SYdO2SYeO1SYf!t--!?1'$Yg!%eu+!6H%$Yh!sK,!s>-O2SYi!%eu2P!%-y/!&V1%!M<V$1SYjO1SY!4$>,Y!4$>$Y!4$>84^!%K1&Y!4$>/4^O!%d92!s>%!6?5&!#D:0SY!4$M%4!EqW$SY!4$M+4U!%f+4!F>m0!sj'!4$W84!8Gs'Y!4$W/4bO!%f+8d!tq:!ul$!%[@&Y!4$f&X?!%ew:W!%ew8Y!4%$+4!0^V'Y!4%$/4!6{Z%!%ew3!K?_&SY!4%$2Y!4%$+4!0^d'Y!4%$2!sg%!%ew3!s}'O2QY!4%$-Y!4%$+!tI-z!%ew8!K@W'Y{O2Q1dQY!5TE$!%S-'Y!4%7+!sS-!4%78!%[O$!sG$!4%7%Y!4%71Z!2\q+!sS,Z!4%75!%[R$!%ew1Z2!%ew+!sF'SZ3!%ew5jO!%ew/j!%S|,Z4!%ew/!sP'SZ5eSZ6QZ5!%ew/]!%ew&Z7!%ew5^O2SZ!6R~&!%ew$Z8!%ew,!s3+!tL,9Q54!s>'SZ:!%ew;_O2SZ;!sM&!4%P%Z!4%P1Z=Q57Q!sL+>!%ew;`O2SZ!{j&Z!1~\%Z!1~\1ZAQ5:Q!sL+B!%ew8aO2SZC!%ew3ZDQ5;Q!s?&SZE!%ew8bO2SZ!2`E%ZF!sc,G!wX&!sB&SZHeSZIQZH!%ew'!%\,+ZJ!%ew1!%[R$!%ew2!%[h'O!%ew+!s:-!tJ,K!%ew'!%\C+ZL!%ew7!%[n+Z!'~S%Z!3<81ZN!%ew'!sS-O!%ew7!%[~+ZP!wX&P!wX2Q!%ew'!sS-R!%ew4!%\S,!wY-S!%ew'!%\I+ZT!%ew45!2\%'!s5+!sk,U!%ew-!sP+SZVeSZWQZV!%ew%!0b3%ZX!%ew/nQ!%ew1n!#Aw'r!s5/!t=,Y!%ew%!H6e%ZZ!%ew5!G7`%Z!4&@%Z!4&@1Z\!%ew%!sN']!%ew45!Fa_%Z!9gv%Z!9gv1Z_!%ew$!sN+`!%ew15!#M2&!w6-a!%ew$!sA&SZb!%ew15!1Zk'5!uh-c!%ew'!sF&SZdeSZeQZd!%ew+!0bC'Zf!%ew2>O!%ew6>!{d0!s:3!tL,g!%ew+!;h~'Zh!%ew8!0Tl'Z!3=3%Z!3=31Zj!%ew+!sS,k!%ew8!;ie&SZ!:>n%Z!:>n0SZm!%ew+!sS,n!%ew5A!{d7o!%ew+!sF'SZp!%ew5B!sd+!s5'!sk,q!%ew/!sP'SZreSZsQZrQ1!#_8'!4&eS!35O\!7lW'!FO=,!s^A;~!0-S07SZ!#e~+Zt!#b>N!ui,!#LM$R}Q1pf2!#Mc+!JH/&!sF&GkQ1pf3!sF-3f1O!#B=-!#ah1f0p+05:Q36fmO1Q34fmO1fh!5;c+!#O@,l!#O@$!?lP$Zu!#O@$59!#O@/59!sP&O!#pE~!#pE~!#pE~!#pE7TQYV!#Q<0!#Pf$!#O2$!#N#$YaQ!#MG/YcQYfQYgQYhQYiQYkQ!#KC1YmQYnQYoQ!#Ih1YqQYrQYsQYtQYuQYwQYxQYyQYzQY|QY}QZ0QZ1QZ2QZ3QZ4Q!#C&$Z7QZ9QZ:QZ=QZ>QZAQZBQZDQZEQZGQ!#>{$ZJQZKQZLQZNQZOQZQQZRQZSQZTQZUQ!#:]$ZXQZYQZZQZ\QZ]QZ_QZ`QZaQZbQZcQ!#7,$ZfQZgQZhQZjQZkQZmQZnQZoQZpQZqQ!~g~!~gCP!7y7&Q<FO7SZ!1V{+Zv!~2bPx!#7<$Py!~+3Pz!s@&{!}~C!#H0$5D!}[%!~'-d!~'2Zu!#YE'5!Kv%&O!#Y\/!s=$!#Y\&!~&~!~&~!~&~!~&?U!#{I3!~&~!~&~!~&~!~&2!;?pN!%m$0!2'i=5eQLQO3SZw!%lx,SZx!si&Zx!2'7J!s+%of<!%ll,<!%m=7<!6\?$!%m10!H-A09^!8mb-!sn+;y!t,/O!;Qm=!tT8!tN&6!t^5w!st&3!t+/!#5vB!s=:!87|V!KWH4K!Lt1%Q!KW4n!%pF+?PO2SZy!#7M&!s}_!633$!sri!#95$!57vK!3WuD!88z^Na!uDF!KT5`!7Ko%!K[Wh!y`$9h!H#c'Mn!s}K!89P`!3Z+$!89Bn!8;n'!8Tx/!H','!xcD!#?V+!#@R9RR!48J:?O6!1+'>!23||!;QM-!;Q2U!89s6<!IpQ$!#PE&Q4!&_m$If7f<O!3ZT%f3f4!5=[%I!IE>$WQ1^f8!8:$-2f!3NT%2I!;P+,!G{B$!1+{+f@!;O\$AO2QH<!t8&=Q1^f>f@O!3[m%<L!G}-+!sZ$!t%%oO2!;P/%q!#C[,!sa$?!7Ob$fK!#hq0!s+n!$28B!6\dE!;O:$!3\b55;!#vQ'!Mxt'!s?%:!%xR15!;#2/!$Ai%58!%xR1!#V[+D!#Uu'!#qZ%59O1O1!#FZ,2=!s0+!;N|3!se+p+02H!s:,!th$!u-%!#GA0!0X'$ap!@,3&\p!&o1&Bp!&sw&Hp!'0#%2Ip!#{r&POL!|-$!#Gy+!t1$!v$2o!#Gg~!#Gg~!#Gg~!#Gg=!$5z&i4N2BBpB214Ni4O3IN!uF$4!#3F$Qi4P2D2pB014P!<cS'!&k%$!<d$44Q2D1!sR$Q!sR?2!sR$R2Hb!sR$RpB0122Q1KQYI!$/&2!$5i,2SZzQYJ!#XK&4>!sF&O!$$e/ZzQY!2cd%YM!sH:p!'<3$!yV+4!5%`%Z{!sW/!$-]&!~D-2e!tt&!$2{'!$8L'YN!&jV5?QZ{!4Rk,Q!MXh7!t$&O?!3^h%WGp+02Rf!3P9%4FO1g04MV!&p%$Z|p+02Pfsfr!2yo%30!s+$P!tN6!5-u%4!5-u/!s}&GO1!<te&2!4=d/!tE,Q2!3g&%!$Yx+!sB+O2SZ}O!%oI~!%oI~!%oI~!%oIC!#=#E!#N;K9V!2R=3!scD9RQ!#Nj/!#N^I!8_A-!&<]'Mi!#N:&!#MC'!#Mf9!#M/,!7vR8!s+/!t-&:!HX$$4!sU1kO4O!3}d~!3}d-!#Ms7K8O2O3!HV1P!7,Ha!#OQ$!7,HK!8yIg!t^??[Q6!HOL,!#M9Y6L!2UbG!>:f,!tzW!HMy$!7r&K!;uyf!28oq!#dvV!wh&!4ql'!7xb$!#K\~!#K\8!#KPO!4#G,!2XY,!7rw'6f:O3!2:7%!#IT$5!;sg$;!#K-%1f@O2QI!<k5$^f?!7qP,!s7&2!7rh%Q<!#v,%f<QL!:Bj,p!s[&!1Q^$>!#K0-?f!3T:+pf@!#K04!;uC'fI!#K1~!#K1\!4$a6n!$2l,5!@&4$X{!#JC+!3^;'X|!#J,%7!#J,87!#J,,;!s:,p!$mp%4n!t1,!#J%$!&DI0_p!&DN-!'UP$;p+!'g`$2<p!+Bo&COJ!zV$P!#@>156!#@>,!$Y%+!sB+!#J4~!#J4~!#J4~!#J48!#HQ/!#D:+30!#D:+!#D$%!$YM&G!sM13!$C<%QZ|O1O1g04N`QVmO1O6O:Q!N+n$!#F[,QVmO4ep!5PQ'!$FQ%E@p!'R8&Q4\Q!>EA&!s8%!>EA8VxQW@fl!s1$yQW?Q!>E<1!'5s,Cp!'3l/BftQ!'43&!zI%!'3t'!>E3,34O1QW>p+02K!t3$zQW=Q!>E-2!&$`+2JQ!>BF&V}QW<Q!'>&$V{QV|fqQ!>BC+pB013!#5~$P!s+$!>B1,V~QW;!#H2U!$Gw'!4$n$Z!Goa2!s>%O2S[!<t_2!++T,p!+<k'!++W%1S[1O1S[2!st,[!sm&!Goa2F=O2S[4O1S[5!sT-!$K0$[6!$u+~!$u+~!$u+U!>Ay3!B4Y%fp!@a^&Z!>Ay7!'yv$!s0$!'B+%!#xg~!#xg~!#xg~!#xg3W0QW:p+02=!s4$1QW!&1QVZ~Q[0Q[2Q[3Q[5Q!zo~!zo~!zoZEQQ!>@F0!zo&?O!>@C<eO2S[!CsH%[7!zn~!zn~!zn~!zn?2QW8Q!>@F64DO4S[8!>@F>37!>@F/Ux!#Zq$!>@A=36Q[8!sY,S[9!sN+1!=ad0EO!=adD7!>@A'!FOA%!>@+04D!$\]5G!=`qJ8O4Q!>@70EZp!+%+$!'Tm$p+0!NH,&4A!=_q$!>?[4W\O3Q!>>F0E`QFD!>-1%fQ!<+_%!+xK,!'Y6%Ee!5|[3!tE'!2L&$!+ki7!sc'lO2O1S[:p!+ku,!+vP=F?!w[/;!+vC/!|t$f;O2S[<O4O3i4S4FRM3pB114Si4T3HC!s3%!>/<-!s2%!=g[@!>/B%pB!>>X,!=~9G[9O!=~--!$Dj%!>9t53!>2M3E!'}]-O!>>^/!=~#4!=}l'!'eJ2WQ!sk/O!=fZ3!'rT2!tS2G!tS1!z,%!ym-V!ym&@!>=tJ3:QF9!ta0!yR3!>=d:3;QE!>=d-E!>=d?3<QW\!v^5!>=dR3?!v03M!v0/S[=!>=dQFCO2QF!$t6%!#8k,QF>O2S[!K0U%[>!'dj&!}/%}!|J8!s_%[=!vc6!}f-!+i'7!wg>@!uh3N!xr1!3|G%!+if+!sd0AQFH!wk-!x8'!>>u0[;!>>uE!,<034R!tW/!>>u6S!#71EE!>>u'!EX3%!>>`/2FO2!#7@/S!#7@5V!#7@JG!>>`7e!|B&O!#71%!>>9E!+w=$!>>9?op+01!12q$!t:,!xe%!<mK&[:!#7K8N!sK&!y='T!y=3[<!xc'S!#7H3f<!'bm722p!/n&$O!=kc%f<O2O!>?<%4S!#7+,!>?HS!s+$!>?BL3IQYd!#3>-!>>y5X!yOFJQ!>>k'3H!wV%p!yP&qp+02K!yP2X!yP6[!yPKLO4Q!>=v4j!yP&T!yP&sO4Q!><%0!>;s4!0Dy$!>;B>!1HY$0!yQ3Rp+04Z!xy3FN!#>'<S!sX&!y^'Y!#3u8!yE$!,Ly$!#3V-X!yq&!><hGV!u]3dO!'j?3f0f!>;R$!x]4e!x]FW!sk&1f!>;#$!xh&UO!><e9!>:b%p+02W!xx2d!xx6g!xxKXO!>D-03!>;H&!y3236!y3&`!><_EBfA!#<j7!#<=-!sR%5!>3r$O!><_TFfEO4S[?!><_SDf!1%'44!/ne+!#;z,!sX%7fE!>$H$S[!-RB%[@!#<,/p!/0n%4e!#<09?!#<0:p!>4s%4!A_}+4d!vy?9fG!>$=+p+04c!#FQ4!sP%:fHfG!'r&9!Aci$>O2O2fGO4S[A!#665!>>IN4U2k!$,J$U!|b=U!w:3c!|b0F3!|W5d!|WFVQF!|L+T!|L3F!'|:%V!|A2!NhT54f!|AKW!|A+F6!|655!|6&_!|6>F8!|'BF:O!>5UU!zf$S[B!{yLF!#>H3i!{n<Q2b!|I%O2S[!54Y%[C!{o4\!{&>[B!{o?]!s`&!{o'c!{o>Q2b!~_%!{p,b!#8-,!6MF1p!AbG&=O2O2S[D!#=n+!z-1n!z-F`!tP,0fG!#7`+!D3}'!{d9!>^d24oO!'|a6f1fH!so+!zl'm!zl550!zlKaO!>>d5IO!#Nl7!sH+3!>16%+02b!xL-3!5Ox%4j!>>dHKO!#N@A!sR+5fL!#7;353!#R23!sV+6fMO!>>aYPO4S[E!>>dZ!2sK$[!'cH%[F!{g4g!xK$!v9B8fO!#;g8!sl'h!sl&!{s'n!|`:E!{g,m!#8Y9Q2bf:fQ!#8Z:Lp+02HO2O2fQ!#Gg7!>@DN4V2!Lyg$4V!|j3m!|jF_!tq,[DfF!|k,]!|kA!1$P24n!|k0[A!|_2l!#8M5o!|_K`O!>@A>!B,z$?!vn$H!|tA!s]0Dp!,O%$O!}S&!}q%!}1-!<S;%4i!>@;Q2Ep!,]G$O2!~3%!}FG!sg0Fp!/+`$O2fK!}[52!}[<!sk0G!v:$!sk$L!}pX!st0J!tf$!st$OO4S[G!>@Sc!9ac$D!sy$M!~B%!4#8%[H!~B4f!}I>!t'8I!wO$!t'$N!~WAg!t%&!~W'm!~W:G!~W,!C3e&!>B?A!LeZ%!tS$PO!>B<%4S!s+$!>?o-!>BHHGf<f8f9f6f7f5f3f4!6X<%@!s|:!>BXH>f9f;f:!,=Y$!<r%%!s|$!#5+3!-&s$O4S[I!ud97p+0!L1t&!vQ%I!#Ux$e!tp4!>BeZ4W2n!#5D$!sP$4!sb$4U!>Be&!>BM;<f;f9!u\$!>F&+2!<+S$!>BQ-!vd6!>B]P35p!#A0%!<lI$9p!1u`%1m!z%'!7<s$^!#Se&1NfpflOAQ>4!>Bg&W5QW7Q!>Bg336O1Q!+=9&[JQ1!4KX'p!+GC$pB0!>Bg136!$+l-S[K!s[+!t#07O!>@p54BO1O!>BF2Q!>BA34AO1Q!>Az&36!>Az8!K}9$W!sa6!t0&Q[K!>Az$!@OD$h!skJ!$0,$!>Az'25!>Az+[J!s7+W4!>Az'36!v`'O6g04OoQ6ZQW6Q?GQ!#9g%JQ!/10$@9!%cX%?GO3!+DN&I!<ym%1S[L!#5?%!s@+!z?$!#F_$!se%!6-k$?!A$-+[MQ[L!sF,3f2!sF0g04PK!tC%!5jh<!>%&'!t}%[!$:P$B!s+$9!%ek$>Q1efyO3!#vh$!#@,$6ZQ?GQW6O3Q46!s4&6!>+P$@QVr!+Cb$!se%;Q!+Rp4!tB$!?Qy$@QU{O2QUz!7JB$!t1%!s$c!ys$!$1s$!>D1C!s+$d!sLHe!sLH!>CtC!s+$g!sLHh!sLHi!sLHj!sLHk!sLHl!sLHm!sLHn!sLHo!sLH!>C0>4X4SZ0!91k$X!z$$q!s+$ri4Y4STA!s@%Y!s+$Si4Z4WM!sT&Zi4[4MU!s4&[QOJ!>CF&!7Vl'6O2S[NfS!>CS,3F!7W<+[NQ!6wrf:Q@AO4!6wen5O1S[Op+03DQOHQOIO6!>Gt$uQFTp+038Q!G~7'4p!6n5\!,m%'3<!6{g+Q3!7Zb,FQ!tV,!7V-+f4!9~+$7p+!6lq,!H#GE!G~m4!>OM$4Ti4\3MI3!s3$\i4]3WM!s3%]i4^3MU!s3%^i4_2m!s2%_Oki4`3RHS!xo$`i4a3RHN!s3$ai4b4SZ!M<i$4bi4c3HNZ!s3$ci4d4FHR!#C,$di4e3HV!s3%!#3P=i4f4FHI!sv%f!#5h$!sZ$fi4g4F!-lX%4g!sh?h3FR!tz%h!sg'!s2+ti4i4FSZ'!s:$ii4j3K0R!s3$j!sG$\i4k3HN!#@I$kf0O!=4$+102!|f$!s'$i4l3PV!t%%!>PB$!#@p$!$hCC!sL$T!xN$7!sR7!zd%p!~4+26!sL=i4m2e!tR%!>;8$!$C?-U!tX?0130!#3Z>213!#CV$Vi4n4HL!MD9$4n!LMn+O!z~/2P!~L,!=$V'@O2!~Vg1D!#G#$p!C2x%!~`lf~O1p+02N!LX[@!LY%%T!6}:J!+c'$!sa$Qp+!L|D-Lp!CP%9Cp!BN6G!AnH3f!7b\OS[P!+f%$!=3_2F!=M3&[!-Du/2!,pX$[!-Bd%!tj/Q!-sf$!/I%'jQ!AUz$!NAO-f!2@^&1c!ss-Sp!Ap`:!=$F%5p!2@L=1!,p\$1n!NAT%mQ3of[!+tt,4e!NL>%K!#Xq42N!#Xq'S[Tf:O!LvZ,OQ!v;/[QQ!ulI[T!ul6!uZ~!uZ&!}P$Wi4o2P!#Nx$oi4p3PVR!s3$p!~WC!s+$2!sLHX!sLH1!#3Q6!#4w23Y!#@SBi4q3SLT!u;$q!sSEr2E!#:s$r!#A->s3F!#9z%si4t3LAD!s3$ti4u4SZ0K!s4$ui4v5VBAN!sC%vi4w4WM0!s^%wi4x4MU!s4&xi4y3MF!#S>$yi4z3DI!s3%zi4{4PCFE!s4${i4|3E!$z%%!66p$Wi4}3ST!sn%}i4~2!#;W%~i503MI!s3$50i512m!s2%1i523y17!s3$2i533y1!~+$53i543y!=ZH$54i553y!J-u$55i563y!J/9$56i573y!J/U$57i583y!J/q$58i593RSS!s3$9i5:3RP!s3%:i5;3RPG!s3$;i5<4EBUF!s4$<i5=3LOA!s3$=i5>4PBLO!s4$>i5?2E!t7%?i5@2E!t6%@i5A4B!sg'Ai5B4SEPv!s4$Bi5C3P!s3&Ci5D5FEP!>i4$5Di5E5PCFE!s5%Ei5F3!sB'Fi5G3VB!s3%Gi5H3V!sk&Hi5I3A!sM&Ii5J4FLOB!s4$Ji5K4PLP'!s4$Ki5L4VIM!uA%Li5M2V!z8$5Mi5N2H!ut%Ni5O3KP!u@%Oi5P3W!xh%5Pi5Q4REL!s4%!#<`$Zi5R2d!s8%!%#7$@i5S4slot!s:$Si5T5FSTKk!s5$Ti5U3FR!tl%Ui5V2AH!s2$Vi5W2AL!s2$Wi5X4FFR!wa%Xi5Y3FF!t'$5Yi5Z3FV!s@%Zi5[2FV!s2$[i5\5FIMG!sA%\i5]4FIM!uI%]i5^!tS$!sC%^i5_4FST!{n$5_i5`3VA!ta%`i5a3VIM!s3$ai5b3TOP!s3$bi5c4FR!#ZU$5ci5d4AB4!zd%di5e3A!si&ei5f3AL!t9%fi5g3A!yE&gi5h3A!sh&hi5i3MO!~8$5ii5j4FRM!s4%ji5k3RA!sN%!vV$4ki5l4SP!so&li5m4SP!{}&mi5n3OS!vZ%ni5o3FSZ!s3$oi5p3FR!uD%pi5q3PL!uD%qi5r3VHU!s3$ri5s3IB!|L%si5t3IB!tK%ti5u3IB!xM%ui5v2kb!s2$vi5w2A!s2%wi5x2p!s2%xi5y2S!tt%yi5z2L!w~%zi5{2H!tJ%{i5|3SC!s?%|i5}2W!|7%}i5~3AO!w]%~i602fcpB0160i612!xp%61i623x3!ta$62i633x!#6j$63i643x29!s3$4i653x28!s3$5i663x2!ws$66i673x2!vZ$67i683x25!s3$8i693x24!s3$9i6:3x2!v3$6:i6;3x2!v3$6;i6<3x2!tP%<i6=3x2!tP%=i6>3x1!tP%>i6?3x1!tP%?i6@2!K\=$6@i6A2!Mkx$6Ai6B2!Ml:$6Bi6C2!MlT$6Ci6D2!Mln$6Di6E2!MmZ$6Ei6F3hv!t=%Fi6G3fhi!s3$Gi6H3flo!s3$Hi6I2sp!s2$IpB013bi6J4errv!s:$Ji6K3LB!yI$6Ki6L2L!~s$6Li6M1!w;%!yL$3yi6N1s!s7$Ni6O1d!s1$Oi6P3RN!|l$6Pi6Q1!x0$6Qo").
Qed.

  Theorem want_def_siteA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.want_def_siteA_stmt.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SF0 SF3 HTR FTR PLP ROOM RSV FRM FSZ OSL SP16 SPLO HNS RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.WD_STACK_A in *. unfold ARM_STACK_A, KILL_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    (* the stack below the arm's frame, and its footprint *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* ==== the model's dsl_hget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsiteS.want_defA, ZArmsGen.want_def.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_hget Lz K_DEF)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA K_DEF));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.dsl_hget_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) K_DEF d c REL WF) as HG.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA K_DEF d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    (* the walk's two word facts, once (the later calls of A_wdwalkA find them by assumption) *)
    assert (ZV : zu64 (V_A F))
      by first [ (unfold zu64; lia) | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) ].
    assert (FLOB : Z.of_nat (cells_size flo) + 8 <= Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)))
      by (rewrite cells_size_app; cbn [cells_size csize]; lia).
    assert (ZH : zu64 hn) by (unfold zu64; destruct HNS as [-> | ->]; lia).
    (* ==== want_def's prologue (A_wdwalkA.wd_enterA), to dsl_hget's entry ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) | idtac ]
         end.
    intros m1 MU1 WM1 MI1 ST1 [j0 FR1] SHB1.
    (* the facts dsl_hget reads, at m1: the prologue wrote only want_def's frame *)
    assert (DJF : forall A n, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DJF.
      unfold VSIZE. lia. }
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    assert (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))).
    { eapply u8ro_transport; [exact PB| exact MU1|]. apply DJF. left.
      unfold to_bytes. rewrite length_map. rewrite E1, E2 in PBLO. unfold zlength in PBLO. lia. }
    (* the shadow facts: the shadow band lies below the run's floor *)
    assert (LOA : 140735332483072 <= sp + -96) by lia.
    assert (SZV1 : shz0 psegs m1 (V_A F) 648).
    { unfold shz0 in *. eapply wd_u8ro_shadow_keep; [exact SZV0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA. lia.
      - rewrite repeat_length. apply wd_nshz_small; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply wd_u8ro_shadow_keep; [exact SZU0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO in RPA. lia.
      - unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (wd_nshz_small (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia)
                      ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA; lia)) as NS. lia. }
    assert (SZOA : shz0 psegs m1 (sp + -88) 8).
    { unfold stk_shz0 in SZ0.
      assert (SZ0' : shz0 psegs m1 (ac_sp F - 131072) 131072).
      { unfold shz0 in *. eapply wd_u8ro_shadow_keep; [exact SZ0| exact MU1| lia| | exact LOA].
        rewrite repeat_length. apply wd_nshz_small; lia. }
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072); try lia.
      exact SZ0'. }
    assert (NC1 : rw_cells psegs m1 (sp + -88) [C8 (wz 0)])
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_frame_n; exact FR1).
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the stack slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + -88)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, K_DEF, &n) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_specA RNG (sp + -96) (V_A F) (sp + -88) (wz 0) c
                (to_bytes (d_prog d)) K_DEF (ac_lo F) m1 FR fc).
      all: first [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact NC1 | exact SHB1 | exact SZP1 | exact SZOA
                 | (unfold VSIZE; exact SZV1) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact FP | exact ST1 | exact RPG | exact RPS | exact RSS | idtac ].
      (*           speed: each goal to its one route (the rng goals, the window, the VSIZE / K_DEF ones, the rest) *)
      all: lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
               eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia_nd| lia_nd]
           | |- amem_rng _ _ => unfold amem_rng, HIGHMEM_LO; lia_nd
           | |- context [VSIZE] => unfold VSIZE; lia_nd
           | |- context [K_DEF] => unfold K_DEF; lia_nd
           | |- _ => lia_nd
           end. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply wd_mfA_u8; exact PCFE).
    (* memory so far: want_def's frame and dsl_hget's below it, V's pc word *)
    assert (MU02 : munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= 2147446784 \/ 17594333495296 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the arm stack's zero shadow rides through writes to the stack and V's pc word *)
    assert (SZ0K : forall m', munch [(sp - 112, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { intros m' MU'. unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU'|].
      rewrite repeat_length. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from [(sp - 112, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* want_def's frame at m2: the local n as dsl_hget left it, the saved registers untouched *)
    assert (FR2 : forall nw, rw_cells psegs m2 (sp + -88) [C8 nw] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw).
    { intros nw NW. exists j0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wdsegA.wd_frameA in *.
      change (CB 8 j0 :: C8 (wz 0) :: ?r) with ([CB 8 j0] ++ [C8 (wz 0)] ++ r) in FR1.
      change (CB 8 j0 :: C8 nw :: ?r) with ([CB 8 j0] ++ [C8 nw] ++ r).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [FJ FR1].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [_ FRr].
      cbn [cells_size csize Nat.add] in FRr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
      - eapply rw_cells_transport; [exact FJ| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
        cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. cbn [cells_size csize Nat.add].
        replace (sp + -96 + Z.of_nat 8) with (sp + -88) by lia. split; [exact NW|].
        replace (sp + -88 + Z.of_nat 8) with (sp + -96 + Z.of_nat 8 + Z.of_nat 8) by lia.
        eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
        cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    destruct g as [[slot e]|].
    - (* ======== hit: a live K_DEF stream in [slot] ======== *)
      exact (wd_hitA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK WF SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU PLP FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk slot e d1 EG REL1 WF1 KP1 HG VT VIMA PLP' FLOB ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2).
    - (* ======== miss: create one ======== *)
      exact (wd_missA F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V SCR HP LR SO pb Ab kb IB1 IB2 IB3 VHU SF0 SF3 HTR FTR PLP ROOM RSV FRM FSZ OSL SP16 SPLO HNS RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP VFK UZ1 VIM VAB FSTK FSTKS FIMG FIMGS FV FVS FFR FFRS AL AH FRB FSTKk d1 EG REL1 WF1 KP1 HG VT RVA VIMA PLP' ZV FLOB ZH ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA EBUF RPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MI2 V2 ST2 NC2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2).
  Qed.
End WdsiteA.
