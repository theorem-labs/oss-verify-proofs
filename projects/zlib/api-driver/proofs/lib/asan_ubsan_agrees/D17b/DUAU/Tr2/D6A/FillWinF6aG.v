From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aSr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aG () := KReplay.lz_vm "#$;6I47Corelib4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!uHD1!t]G!sK>1Z!uH/!vp-4True01C!tP@4BvWfC9!ubZ2E1:SymEx2Expr2zwC:!spZ4D17b3D6U:FillWin6uA3BSI!ti`!sq&Mem5fp_wfC<!tl_4DUAU3Tr23D6A6Segs6a8s6a_segs!t%n!ux+aA6FW_STKI!vt[8ZlibSpec6zmodel<!v0'odel5fw_wf00C!t+lDeflateState9ds_w_size!t-y<ds_hash!t1%!y<i7fp_lookC56Stdlib6ZArith6BinInt1Z2lt!uD}lookahead!t1y=MIN_LOOKAHEADC!yix7wf!v_Ce!#4x?1!|Vn;!th&F6aP8pro_runAI!y@i6fw_pre00!t~yK3FWF!{;_8DSLayout6p_!yi$!srjprev!uin8DKBase6a;rom_local6aI!#9:n6ub!wot!#7G,3SHW!t$y4FWAMI!|:?0!xC_6MemRel:in_frange!#:`y2LF!#Cu73and!w[p!ya+8IMG6A_LO!t'~HI!uK85False00!#F_9x00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!sl29Datatypes6option00!#4{[4LibA5ExecF7mstepsF00!#Fpemkst!#BCt7s6a_rom!z`zRI!}xzCSTL!#DFyLREGSA!y8<4bool!#3#`9!#IN$Tac6reg_in!#=0~clobK!uCA2!tNyG8fw!tM$A!#Dri3zs!#DRl9!#CG%Lz;fill_window!#8Fe9!s7$_outC!#7D7notK!#4,B2C>!wXx3FXG4Walk9loop_runA!tZ<3nat!#R]3!sE21!yp=list01I4!#F+%9micromega:ZM!s1';!#FA$!uV$!#8%3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!yG=!ur%!t[F4!sIE3!wG<8B!um&C!z8@CZ!sT$Checker_sound!#[072eq!{L?bool01!t:A=!t:0C!zf<4find!#OE;3sub!sC=ad!s`=6of_na!#68v@!#68,_loop!#=%~P!#:DxC3fwk!t%yF7hw_runA!v5oCalleeFk6aC!sU$memset_run6aFkI!t8m7TrApi6a3UBT00I!#Y/xd!s3%_state!#^nm!zb:high!#Xs?3!xxz4epiA!#I|[5Hoare6ret_o!zj{9restoredA!#5^9x!#5^3!#P},1C!#MFe=!#MF%_trans!#Eky?!#HA$_true_InA!#76'5Lists4List2In!#Pv8or00!#C\76eq_ind!sB88!sB%_r!s`<sym!udzA!ud&app_falseAC!#CW;app!#LDh:!tC&sub!#OeyFWSA!t%y3FWL!#I{e6mappe!#aRh8dsl_SIZE!stip!#LY&!#?3;mul!#c[jstrm!sr`Z!u,'z!u{'!#M0~alkD!#8~2_wfA!vJ=ltb!#mjyds!tM&ater!t2y>ds!u`'!#sTo6ZIface7arr_len!#u\}!{0%!t-x7ds!#kZ$!t+|!#t?o!w:&3ar!yCz8cs_input!v/}strm!t+}wrap!t+y;!u2%star!v<z>set!~m~!~m%:set!|as!zU&8arr_fill!t#s6wrap32!{YzWIN_INIT!#C@77and!#C{;6or!sB$!#;Bf5zp_in!vXs<!#7D%!w]%!#<D~!#<D7bsA!#:s|block_!}F%!#=Q;pow".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma reg_in_true_InA : forall (r : reg) l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_falseA : forall (r : reg) l1 l2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

Definition fw_clobA : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HINP : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) = 0.
Hypothesis RBUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation BSI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI.
Local Abbreviation moreof := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aB.moreof ds).
Local Abbreviation ILINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aE.ILINV ds).

Local Ltac secp L H :=
  pose proof (L mem S sp p zp ds ra regs0 ROM RNG) as H;
  repeat lazymatch type of H with ?P -> ?Q => specialize (H ltac:(assumption)) end.

Local Ltac open_fw := open_fwpre HFW; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK in *.

Lemma read_buf_bsA : forall s off more,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) more)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) more)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bsA : forall n s str,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_insert n s str) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_insert n s str) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  lazymatch goal with |- context [fill_window_insert n ?s2 (str + 1)] =>
    destruct (IH s2 (str + 1)) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fw_insert_bsA : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_insert s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_insert s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bsA n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fill_window_body_BSIA : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_body s ws in BSI s'.
Proof using HFW.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    {
      subst s7. unfold fw_slide. cbv zeta. unfold slide_hash, set_slid. dsred. destruct (_ <? _); dsred; lia. }
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bsA s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bsA s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

Lemma fill_window_high_wfA : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s).
Proof using .
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bsA : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

Lemma tail_runA : forall regs m s more,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSP regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw more ->
  0 <= more -> more = 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) <> 0 ->
  let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) more in
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_insert (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_lookahead (fst r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (fst r) + snd r)) in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x404)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s')
    /\ (forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs x).
Proof using HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s more HRI HW HK HL H15 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  secp FillWinF6aR.rb_runA RR.
  destruct (RR regs m s more HRI HW HK HL H15 ltac:(lia) Hai) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A10 & Hfr1).
  clear RR.
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - secp FillWinF6aD.lk_bigA LB.
    destruct (LB R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & HIL2 & Hfr2).
    clear LB.
    rewrite EL2, ES2, EI2 in *.
    cbv zeta.
    set (str := ds_strstart s - ds_insert s) in *.
    set (s3 := set_ins_h (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
           (update_hash (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
              (arr_get (ds_window s2) str)
              (arr_get (ds_window s2) (str + 1)))) in *.
    assert (HIV : ILINV s3 str).
    { unfold FillWinF6aE.ILINV. subst s3. dsred. rewrite ?ES2, ?EI2, ?ESH2, ?EHM2, ?EWM2.
      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                    (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh.
      revert Hh. dsred. intros Hh.
      repeat match goal with |- _ /\ _ => split end; try lia.
      - intros i Hi. apply (wf_wb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_pb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_hb _ _ _ HW2). exact Hi. }
    secp FillWinF6aE.il_loopA IL.
    destruct (IL (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B12 & Hfr3).
    clear IL.
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in * by (subst s3; dsred; rewrite EI2; reflexivity).
    destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s3 str ltac:(subst s3; dsred; lia)
                ltac:(subst s3; destruct HW2; constructor; dsred; try assumption; try lia;
                      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                        (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh;
                      revert Hh; dsred; intros Hh; lia)
                ltac:(lia) ltac:(subst s3; dsred; lia) ltac:(subst s3; dsred; lia))
      as (_ & _ & EL3 & _ & _).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in EL3 by (subst s3; dsred; rewrite EI2; reflexivity).
    exists R3, m3.
    split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|].
    split; [rewrite B12, EL3; subst s3; dsred; reflexivity | fw_chain].
  - secp FillWinF6aD.lk_smallA LKS.
    destruct (LKS R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B12 & Hfr2).
    clear LKS.
    rewrite EL2 in *.
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|].
    split; [rewrite B12; dsred; reflexivity | fw_chain].
Qed.

Lemma body_runA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD ->
  let '(s', brk) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_body s ws in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if brk then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s'
    /\ LREGSP R /\ (if brk then True else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s'))
    /\ (forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs x).
Proof using AMEMCPY HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s HRI HW HK HL HBS Hlook. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWinF6aB.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  secp FillWinF6aC.rb_exitA RBX.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  -
    secp FillWinF6aSr.slide_runA SRN.
    destruct (SRN regs m s HRI HW HK HL ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in HBS; lia))
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & A15 & Hfr1).
    clear SRN HX1.
    cbv zeta in HRI1, HK1.
    set (s7 := slide_hash (FillWin6aA.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWinF6aB.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6aA.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWinF6aB.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWinF6aB.moreof; rewrite wrap32_id by lia; lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + destruct (RBX R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A15 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HL2|]. split; [exact I | fw_chain].
    + destruct (tail_runA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A15
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C12 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [exact C12 | fw_chain].
  - secp FillWinF6aB.h_noslideA HNS.
    destruct (HNS regs m s HRI HW HK HL ltac:(lia)) as (R1 & Hms1 & HL1 & A15 & Hfr1).
    clear HNS.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + destruct (RBX R1 m s (moreof s) HRI HW HK HL1 A15 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI|]. split; [exact HK|]. split; [exact HL2|]. split; [exact I | fw_chain].
    + destruct (tail_runA R1 m s (moreof s) HRI HW HK HL1 A15
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C12 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [exact C12 | fw_chain].
Qed.

Lemma loop_runA : forall f regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <= Z.of_nat f ->
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_loop f s ws in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s' /\ BSI s' /\ LREGSP R
    /\ (forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs x).
Proof using AMEMCPY HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_runA regs m s HRI HW HK HL HBS Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSIA s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A12 & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HL1 | exact Hfr1].
  - specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws.
    pose proof (wf_look _ _ _ HW1) as Vlook1. pose proof (wf_sl _ _ _ HW1) as Vsl1.
    pose proof (wf_ins _ _ _ HW1) as Vins1.
    secp FillWinF6aE.condA CND.
    destruct (CND R1 m1 s1 HRI1 HK1 HL1 A12 Vai1 ltac:(lia)) as (R2 & Hms2 & HL2 & Hfr2).
    clear CND.
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 (proj1 HL2) HBB El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|].
      split; [exact HL3 | fw_chain].
    + exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|].
      split; [exact HL2 | fw_chain].
Qed.

Theorem fill_window_correctA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> BSI ds ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs0 ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r fw_clobA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.zstR m' S p zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) /\ BSI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof using Hret HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aG ()) [] "#+>Rp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000JS11g000mS12g001KS13Q!s%1g0020S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g002US1;p,5regs0g003\S1<Q!t&$4?S1=!sy$!sq&>O1S1?g004dS1@!s=$g005BS1Ag005^S1BQ1?Q!sA&O2dO3S1CO2p,2raO3S1DQ10Q1:Q!t@,Q1<!sY'!t6,EQ1AQ!sr&E!sm&FO2g006AS1Gp,2spO1O3S1H!swB!u$$IO1S1J!sz-J!sz$O2Q1Gp,1S!sq%Kg007KS1Lp,2ds!uP$8\g009iS1M!sv'!s%2=!s/-!s%5!sA+!uM&NO1S1OO1S1PO1!s$/S1Q!s71!s;%R!tD:!s{%QO1S!u2$!s\2T!tz=!sT6Ug00;DS1Vp,3memp,1S!v}$p,1pp,2zp!v+$p,3HFWO<g00<aS1Wg00>?S1X!vI,?_S1Y!s5&!s,%3g00ABQ1MQ1RQ1TQ1UQ!t4MBQS1Zg00BmS1[!t4,DPS1\!xw$F4Q!tM+Q!tH1f1O4g00GRS1]g00GnS1^Q!sl+!sd$HLp,2fx!t\B2ra!yl'p,3ROMp,3RNGO;g00Il!uPOO;S1_g00K<!si%!sM;6S1`Q1]Q1Eg00LWS1ap,1pO1O2S1b!s?+McS1c!s?,d!tk+mem!vE$NoS1e!s<%!s6$PO!t?%!t:&O3S1fg00Qe!s=0!ul'sp!sq&6S1gg00S?!sM:O5S1hg00TZS1ig00U8g00VF!uS3dsO4S1jf0!wA$W_S1kQ!w`$X:f1O2Q1Zf1g00YWO2!sH$[4S1lpB1000!s+%i201xpB1120S1mQ1DQ1HQ!}f$[QS1ng00[k!~6$:O2S1oQ1oQ1nQ1:g00\WQ11Q12Q!#5X&pO1S1q!s~%S1rQ1rQ1kg00]9S1sQ1!xQ&g00^GS1t!y<&!#3`,9!|l1!~J2!s>/!~}25O1S1uO1S1vO1S1wO1S1x!}>,y!}Q3!s=%z!#4d&9Q1zO2dO3Q1:e!wf%g00_NS1{O5Q!tx&f1!tr4=!tf4=Q!t;;|!t;-|!t;+S1}f0Q1{O5O4!vJ%`hS1~!|JSf0!{p'20!sm%bAS21!sU'dsO2S22!s@%c\S23!t%+f1O3!x4$?O1S24Q10g00e9S25g00eYS26f0g00ffS27!yW$hFS28O3S29!#8l'f3f1O2S2!#8x-!s8%;O3S2<!z#'11r!z#$1O2O2O2S2=O2i222m1pB0122O2i231R!s3$3O2S2>!ya&2?!s/'@!s/'Ai246HLFimg!sz$4S2Bi253HAM!s6$5S2Ci264HSHW!s7$6S2Di273HUB!s6$7S2Ei289ROM_local!s<$8S2Fi294HRO!sn%9S2Gi2:3PV2!s6$:S2Hi2;3HD!s6%;S2Ii2<2HF!s5$<S2Ji2=3HF!tD%=f0!#6w%1Q2J!wm$HFO1Q2I!s?%D2O1Q2H!s3$PV!s3$Gf0p,!tO$O1Q2Ff0p,!ts,O1Q2E!sa%UBO1Q2D!sT%SH!t0$C!sA%A!sa$Bf0p,!vB&O1Q2Af0fAO1Q2@!s/'?!s/'>!~2$!~;+!}p&Q!}k-Q!}f:zQ1AO3!zn%!{-$S2K!|@5|!sL$S2L!{S,2=O2!xe'S2M!xc%!tUE!t+/!{o$!|M/!zP,1!#@8&E!tH&NO2S2OQ!#@n-2PQ1kQ!{Z$Q25Q!{P&hfS2QO2Q!{K%RQ!z}'!zx%!|Q%jFS2S!#:A-f0!#7l/g00kQS2T!#;\&9!tj$W!#<C6Q!sL,3S2U!t`$!}n%!s@-2S2V!si$L!s;-1S2W!t]%m0S2XQ1j!wL%f0O3!sS$:g00n=S2Y!v5$q!sD+1g00nVS2ZQ1pO1S2[O3O1S2\Q!sP'f2f1O1Q!s?%!ut-!#3s'O!}x&!}~']!s/%i2>2m'!x8$>!xK&3S2^O2S2_f0Q1oQ2M!xGG2Q!y?/1kQ20!s+$2!s+$!#4j,2O3Q24Q!#49-4!#4#$`Q2;O3!x$/!t|'!z2%Q!t`%!tT?4!tTK4!tT56!tT%a!tT<!tF>5Q2Lf1!{;/!#8]T!#DT%;!u#95!u#57!u#%b!u#:!vM&!u#97Q2Lf3!u#a4!u#@8!u#5:!u#%c!u#;!tUY5!tU@9!tU5;!tU%d!tU8!vT&!tUU7!tU@<!tU5>!tU%e!tU9!sl8=!sl5?!sl%f!sl6!uA%!sl5@!sl5B!sl%g!sl7!sd2A!sd5C!sd%h!sd4!tP&!sd-C!sd5F!sd%i!sd4g00o8g010bS2jQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%\g011A!#K~6!s$~!s$~!s$~!s$~!s$~!s$VS2kfEfAp,2dsf9fXf5f1fYfWQ1ig011`g012@S2lO1g012lQ!s0&3LQ1if1O2g013jQ1i!s<$4Hg014lS2m!s8'5WS2ng0166S2oQ2og016VS2pg0176S2qQ!sQ&Q2nQ!sG$Q!sB%ZS2r!tQ%8ES2sQ1iQ1^!t<$8hS2tg019O!s;$4O2S2uO4g01:2S2vO7Q2ZQ2oO1Q!t+9Q!t#':R!s-%;5S2wQ1iQ!s+&!t;%@!#UA&8!vF'xO2!sC-!#bp'2yO2O3!s@-4O1!s8%uO3Q2t!sZ1!s%%7!wD,zO2O4Q2vO7O8g01;X!u&,p!uf$<:f0f!s/$lS2{Q25g01=FS2|O2S2}!#LC$g01=ff0f2O2Q2|O3dg01>R!vS%f1O3O4i2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x!#T_$B!so$]Q1^f0O2Q1]g01?1S2~g01?NS30Q30Q2xQ2yO2!ux,f1O2Q2zO2!#=6,Bf0!#a{+fWO2i2C7__arith!tG$CQ1]Q2~Q1\!#bK01?kQ2kO1O2eO;!#Q{KfGQ1}fCQ!#Z}D=!#\b9!s2%!#\Q%S3!|R;32!#[<+32!#[<+33!#Qm0!#[7Ug01@KQ2k!#P:$!#Ph'O3S34O;S35Q1!#PY+34O2S36Q!#Q=<34O3S37!sH$LQ34O1S38Q1kg01AoS39!#BU+!t1$:!#S>21CLS3;!#S>&3<!#Br%2:Q1;fIf!{`$!#PY-O!#PO,!#P@0O2!x6MHQ2LfD!x69!wB$O3S3=!w2&S3>!w5%!v:%!v,%!ui%!ua$Q!uL%!u22Jf1O2S3?!u5K!#Ik%!u2EJQ2LfF!u2%!thXL!th%@!thE!tZDKQ2LfG!vf12Q!vX+!tkB9!#T@3!tx,`Q1;fM!xnG!#TA:!t^'MQ2LfI!tr14!trW4!tr3aQ1;fO!vl%A!tu=!tg;NQ2LfJ!tg15Q3=!#TscQ34!#Oj$!uFA5O3S3B!uI1bQ1;fP!w=?!#U%4!u2'PQ2LfL!uF17Q3=!#U:c!uFJ8!wf3cQ1;fS!wf%C!uF<!#UHY!tcJ9!tc3dQ1;fT!w$=!#US\!t`J<!t`3eQ1;fW!vE%D!tc:!s|D=!s|3fQ1;fX!u^;!u\%!syA@!sy3gQ1;f[!tw%E!s|8!st>A!st3hQ1;f\!to9!tm&!sq:D!sq3iQ1;f_!tg%F!st6!sl8E!sl21;fG!si%GQ1;f`!s2%H!su3!ti&!su4H!su23?Q1;fc!sl%I!sl4!sd2I!t[5K!sa%JQ1;fd!s2%K!sm1!tY&!sm-K!sm5N!sa%LQ1;fg!s2%M!sm1g01Dgp,!#~9]Q1_Q1`Q1bQ1dQ!#|S+Q1fQ1gQ1hg01FF!t0$O1g01H!#k<'O2Q1mQ1oQ1rg01IIS3N!#6pWf0O;S3O!#A[9f1O3!#B1&f2O2Q3B!#@9L8Q33f7!#EIK!#ER0!#E7<P!#E7,P!#E7,Q!#A''R!#E:_JoS3Sf6O1!#4A$!x}+1Q1FO2Q1GQ30!su$g01LS!#GE,w!tt+2O1S3TO3S3U!#@T22c!yY0!#f;%!#D>2!sH+!s+2i2D1s!s_$Di2E1m!s1$Ei2F4reg!s?%FS3V!s/$4S3Wi2G4HUBT!s7$GS3Xi2H7AMEMSE!s:%HS3Y!s/$5S3Z!s/$6S3[!s/$7S3\!s/$8S3]!s/$:S3^!s/$;S3_!s/$<S3`!s/$!#xD-3`!#xD+3_!#xD,3^!#xD,3]!#x633\!#x6,3[!#x6-3Z!#x6,3Yf0p,!u>'O1Q3X!sR%UB!s4$W!#xU03Vf0fYfUQ34fMfEfIf=O7!{,M[Q33fW!#F4%!yq^Q3S!#K+%aO;S3bQ1kQ!y651;f]!#8$3!y<:!u:M\Q3=fX!#JT9P!#JT%c!|O+d!#E1%b!{g,2OQ!{8%e!u$6^!#5t$f!u'E!#JJK^Q3=fZ!w<&!t^0!tP5!#9a1!tG2!t9D_Q3=f[!#J%3c!#H50b!~k02Q2NO2!v1$!t\1`Q1;fa!x0A!#InBaQ3=f]!#In3!t_@4!t_$S3g!tb6aQ!#<511!#?[+!tN7bQ3=f^!#IU3c!#IUea!#6S15!u,&h!u,6bQ!#=M11O!#I<?dQ3=f`!#I<3c!#I<e!u,38!xm;cQ!#>b11O!#Hx_!tG39!tG;dQ1;fh!z67!#He^!tM3<!tM;eQ1;fk!~e%i!tP4!si/=!si;fQ1;fl!u85!u6&!sf'?!sf;gQ1;fo!tQ%j!si1g01M1!#C-_g01NM!sF$O1!#C:0h!#Bc$Q3NQ3O!tu,3!#>l$!tu$!#7M+!|~95Q3Qf4!zw10!t;$!s<&!zy&!t&'0!#?p&!u:$!#^@$k!sH3!$LV,3l!sC3!$KZ'6O1S3m!$KR+3m!$LN$3nO2!$L4-3nO2O3S3o!sp<uO1S3p!sp-p!sp&q!sp2q!sp%r!sp<vO1S3s!sp-s!sp&t!sp2t!sp%u!sp<=!te$O1S3v!su-v!su&w!su2w!su%x!su<3Q1I!su%y!su-y!su&z!su2z!su%{!tl?!su&|!su-!$@x$S3}!su2}!su%~!tl?=!$Pp$40!s}$41!s},4!$R]%42!s}142!s}$43!tt>!su'4!su-4!su&5!su25!su%6!tt?O!su%7!su-7!su&8!su28!su%9!su<PO1S4:!sp-:!sp&;!sp2;!sp%<!v]BNO1S4=!to%>!s}->!s}&?!s}2?!s}%@!v]?!su&A!su-A!su&B!su2B!su%CQ!#h:2OSS4D!#h:&4E!t:,2f1O2S4FQ2b!#=y6!s$;!#K/912D!s+$E!s+$FS4G!s/$5S4H!s/$:S4I!s/$;S4J!s/$<S4K!s/$=S4Li2I4Hret!s7$I!#Hb$retO1Q4L!#J?,4K!#J?+4J!#J?,4I!#J?,4H!#Ii,4Gf0fHfDQ3af<f8O5!#6SCIQ3QfE!#6S7E!#A}-k!s+$l!s+$!ss$!#4H$!#3\$!~k%!}z%!}1%!|8%!{G%!zV%!yj%!xq%!x$%!wf+4FQ3J!w]W!uTDJQ3c!#ji&!uT2F!#9%82N!#9%14MQ!zs;4O1!#J2$4N!#9<+4O!sV83m!sQ&P!{22PO2S4QO3S4R!s_9p!s_&S!s_2SO2S4TO3S4U!s_9s!s_&V!s_2VO2S4WO3S4X!s_9v!s_&Y!s_2YO2S4ZO3S4[!s_9y!s_&\!s_2\O2S4]O3S4^!s_9!$I=%4_!s_2_O2S4`O3S4a!s_84!wG'b!s_2bO2S4cO3S4d!s_94!s_&e!s_2eO2S4fO3S4g!s_97!s_&h!s_2hO2S4iO3S4j!s_9:!s_&k!s_2kO2S4lO3S4m!s_9>!s_&!#?R14nO2S4oO3S4p!s_9A!s_&!#?A14qO2S4rO3S4s!}>4@!}>U!#Qc+!};9LQ3cfH!};8H!};-!|w%!|M%!{r%!{?%!zd%!z1%!yV%!x{%!xH%!wm%!w:%!v_%!v+%!uQ6L!uQO!uC;MQ3c!#ss2!$P>%I!uC-!$Oi$!wY+1Q!#3%,!s@3PO2Q4Q!s>5SO2Q4T!s>5VO2Q4W!s>5YO2Q4Z!s>5\O2Q4]!s>5_O2Q4`!s>5bO2Q4c!s>5eO2Q4f!s>5hO2Q4i!s>5kO2Q4l!s>5nO2Q4o!s>5qO2Q4r!#Kv$!x#+2:Q!#vy1!x#@!#RU<OQ3cfK!x#13!x#%K!#8Y33g!#8R-!tw04!x9<4!x9:4!x9:4!x9:4!x9:4!x9:4!x9:4!x9:4!x9:4!x9:4!x9:4!x9:4!x9;aQ1;fR!#Bh$t!xBN!w],h!w]<5!w]<5!w]:5!w]:5!w]:5!w]:5!w]:5!w]:5!w]:5!w]:5!w]:5!w]:5!w]:5!w];bQ!#|'1!wT>!#Vd17!#Af3!tA08!w[<8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[;cQ1;fV!|:%u!wdL!t%/9!wC<9!wC:9!wC:9!wC:9!wC:9!wC:9!wC:9!wC:9!wC:9!wC:9!wC:9!wC:9!wC;dQ!$%^1!w:<!{v2;!w:<<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w:;eQ1;fZ!{W%v!wCJ!t#/=!w#:=!w#:=!w#:=!w#:=!w#:=!w#:=!w#:=!w#:=!w#:=!w#:=!w#:=!w#;fQ!$/z1!vv:!#go3!vv9@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv;gQ!#wx8!vv4!st/A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\;hQ!$5g1!v\8!zR2C!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\;iQ1;fb!#63$w!veF!s{/E!vK:E!vK:E!vK:E!vK:E!vK:E!vK:E!vK:E!vK:E!vK:E!vK:3G!#}v9O!z#=G!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB;?Q1;ff!yg%x!vKD!sy/I!v1:I!v1:I!v1:I!v1:I!v1:I!v1:I!v1:I!v1:I!v1;J!$$:7!yK>K!v$:L!v$:L!v$:L!v$:L!v$:L!v$:L!v$:L!v$:L!v$;LQ1;fj!y3%y!v1B!sw/M!uo:M!uo:M!uo:M!uo:M!uo:M!uo:M!uo:M!uo;AQ!$'44!xo>O!uf:P!uf:P!uf:P!uf:P!uf:P!uf:P!uf:P!uf:4tQ1;fn!xW%z!uo@!su/Q!uU:Q!uU:Q!uU:Q!uU:Q!uU:Q!uU:Q!x=;CQ!$-x2!x;>S!uL:T!uL:T!uL:T!uL:T!uL:T!uL:T!w{;uQ1;fr!$;Y:!wv6U!u8:U!u8:U!u8:U!u8:U!u8:U!w^;DQ1;fs!u8?!wb2W!u8:X!u8:X!u8:X!u8:X!u8:X!wJ;vQ1;fv!u8@!sn/Y!tv:Y!tv:Y!tv:Y!tv:Y!w0;EQ1;fw!~?%{!ty9!w12[!ty:\!ty:\!ty:\!ty:\!ty;fQ1;fz!vq=!sl0]!t\:]!t\:]!t\:]!t\;FQ1;f{!vW%|!t_7!vU2_!t_:`!t_:`!t_:`!z0;wQ1;f~!v=;!sj0a!tB:a!tB:a!u{;IQ1;p+01@!u~%}!tH5!u|2c!tH:d!tH:d!ud;x!tH&C!ug9!sk0e!t':e!uM;M!t'&D!uM%~!t-3!uK2g!t-:h!u3;y!t-&G!u37!si0i!tq;i!si&H!tq$50!sl1!to2k!tW;z!sl&K!tW5g01Q4S51Q1oQ2^fmQ51!$O<8!%BE,n!#vD$!%L]7n!#m7724Q2R!sK,pf!v|$!%<F3!%I4%!$O4$p+01Fg01QNS52!tY;m!tY$!sQ$!t\$S53!t_2m!$1X454!tb33j!t\4S5!${>$!%Mt/!t7$!$aa&p,2zpQ!%Mr1!%MO%V!s+$W!s+$!%M#+!se$!yT&:Q!%LV,!xQ'!%LY<!sa%!{[$S56!#5b&S57O2S58O2g01QiS59!vD7p+02PQ2Lp+02!$qD$S5:Q53p+02HQ!sZ/5:!sZ/7Q3=p+02!$ON$S5;!sZ%1o!sZ1;!sZ-1JQ3c!wU,!sW&BfiO7O7O7Q52Q54Q58fe!s1$5Q57!wO&26f1Q!$<z$5Q2{Q25!%+9$!$=D&2!sC$f0O3Q25!s=,4!s=,!xa+sf5O2S5<!$/&,f5O2O3i2J1!$<q$Jf1!sj,3!sj$S5=Q2|O3g01S;!s~$f0!s4$TbQ24!t7%3g01U9S5>!sc$4Q4Nf5O3Q!s6+2!s624P!s62S!s62V!s62Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$1l!yw'!s$5!w,,tf6O!$3--f6O2S5?O3!#4B$!v=%6!vR%SS5@!s8%Q!}-/4{!}-$i2K2H!%_x$K!~[$!wc,!sX$!%XT&g01UoS5AQ1:!~V$!tW$0Q1:f0!$4^/NO2S5BO3i2L1b!sw$Lg01VMS5CQ1:Q5B!#3<&30O4Q1;fv!sZ$fjO6!sT$Kf7f0f6O7i2M1H!s9$Mf0O1!xW06!xW2!s61S!s62V!s62Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!xW@!uc/7!uc2!s61S!s62V!s62Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!uc=Q!{:+vf!$MA0f8O2!{7-2Nf8O3Q!{2%2!{211;fy!#:v-!{262!{2-Q!{,$!#:6+!{2:2!{2$DO3!{,%Q!{$&D!s_,p+031!{,%x!sU$fp!{,+9f0f8O7!{$74P!uA%!x3-!s61V!s62Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!x3>!uQ/9!uQ2!s61V!s62Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!uQ;Q!yv+xf:!z\1:!z\04Pf:O!z\'4PQ!#6h/|!zV>4P!zV,fj!yR&;f0f:!yR:S!t7%!vo-!s61Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!vo<!u?/;!u?2!s61Y!s62\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!u?9Q!y-+zf<!y-1<!y-1Sf<O!y-+SQ!#4d1}!#4dA4S!y4-h!y4&=f0f<!y4:V!t=%!vc-!s61\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!vc:!u,/=!u,2!s61\!s62_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!u,7Q!x&+|f>!xh1>!xh1Vf>O!xh+VQ!~p0}!xb?V!xb-f!xb&?f0f>!xb:Y!t7%!vK-!s61_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!vK8!ts/?!ts2!s61_!s62b!s62e!s62h!s62k!s62n!s62q!s6$!ts5Q!x>+~f@!x>1@!x>1Yf@O!x>+YQ!~$1!#N%$!~'BY!xG-d!xG&Af0f@!xG:\!t@%!vB-!s61b!s62e!s62h!s62k!s62n!s62q!s6$!vB6!ta/A!ta2!s61b!s62e!s62h!s62k!s62n!s62q!s6$!ta3Q!w=/Af!$hA0fB!w~1\fB!w~,\Q!}>0~!wu?\!wu-!#L9$KfCf0fB!wu:_!t7%!v&-!s61e!s62h!s62k!s62n!s62q!s6$!v&4!tO/C!tO2!s61e!s62h!s62k!s62n!s62q!s6$!tO1Q!wQ/CfD!wQ1D!wQ1_fD!wQ,_Q!|Q5F!|QC_!wZ-`!wZ&Ef0fD!wZ:b!t@%!uy-!s61h!s62k!s62n!s62q!s6$!uy2!t=/E!t=2!s61h!s62k!s62n!s62q!s6$!t=/!vM0EfF!w61F!w61bfF!w6,b!w6050!w,?b!w,-^!w,&Gf0fF!w,:e!t7%!u^-!s61k!s62n!s62q!s6$!u^0!t'/G!t'2!s61k!s62n!s62q!s6$!t',!va0GfH!va1H!va1efH!va,eQ!zq5J!zqCe!vj-\!vj&If0fH!vj:h!t@%!uU-!s61n!s62q!s6$!uU-!sq/I!sq2!s61n!s62q!s6$!sq'!u]0IfJ!vF1J!vF1hfJ!vF,h!vF6L!vFCh!vF-Z!vF&Kf0fJ!vF:k!t@%!uC-!s61q!s6$!uC+!s_/K!s_2!s61q!s6$!s_%!u90KfL!uz1L!uz1kfL!uz,k!uz6N!uzCk!uz-X!uz&Mf0fL!uz:n!t@%!u1-L!u1,!sM/M!sM2M!sM&!tm0MfN!uV1N!uV1nfN!uV,n!uV6P!uVCn!uV-V!uV&Of0fN!uV:q!t@$!tw$!s;/O!s;$!tI0Of!$wS0fP!u21qfP!u2,q!u26R!u2Cq!u2-T!u2&Qf0fP!u201l!th3QfR!th1R!th%n010!s#%!se,n20!s<'2110!s3&!sF?1!sF31!sF~!sF~!sF~!sF~!sF'212J!sL$J!yG&5=!#jT&Vif4Q2QQ4Df3f0O!#pN-g01XR!zI$QQ4DO3S5EO!#c$0!|d&5O2S5F!s8$0!#c,$5?!#bu&S5G!sT/2=!sT%HQ!s>2Vf5O2Q5Gp+02Af5g01XoS5If5Q27Q5EQ2}f0O!sI$Hp+01`f5Q!sD$3;!sD,S5JO2O6Q5Ff~f5Q!s4'<f6f5f1O2O6i2N4Hbig!v1$N!v1%n0112L00020101f0O1!vO'212L!sJ$!||+!#xDE3aO9!%tB$Z@S5K!%@C%!%@5-+01FO4!sJ%[[S5L!%@k,2ds!sF0]5S5!#x0$Q2~!sJ$Q1VO2S5NQ1VO3Q1kQ!sF&p,1Sg01^?S5O!s?0g01_MS5Pp,1pO1g01`[S5QQ1E!%w7,2S5R!s[0Q!&[f&Q!s?4!&\@%Q!sj&Y!sj-S!tG3a8S5T!tG+bDS5UO3Q!#zD+!#A&+!vx7G!#|>`GO!#|>9I!#|>CG!&It0f}!tl6H!xf8Q!xa;I!$#d$!x\7!sA'!tI$IQ!xJ4Ip,1SQ!xE1IQ!x@'!wh2I!x%;I!x%-S!sq2!wj&Q!we$!vh5I!vh;K!vhDI!vh1!x_/!vH;J!vH=J!vH/J!vH5J!vH6J!vH;J!vH;J!vH;J!vHDJ!vH;L!vHDJ!vH7Q!|#8K!|#aK!ts;M!tsDK!|#20!x4<L!x4=M!x4/M!x45M!x46M!x4;M!x4;M!x4;M!x4DM!v?;O!v?DM!x4;!v#7N!v#/N!v#5N!v#6N!v#;N!v#;N!v#;N!v#DN!v#;P!v#DN!v#5Q!{38O!{3aO!tq;Q!tqDO!{35!wk6P!wk/Q!wk5Q!wk6Q!wk;Q!wk;Q!wk;Q!wkDQ!ux;S!uxDQ!wk9!tH%R!ub5R!ub6R!ub;R!ub;R!ub;R!ubDR!ub;T!ubDR!ub3Q!zM8S!zMaS!to;U!toDS!zM5!s>$T!wN5U!wN6U!wN;U!wN;U!wN;U!wNDU!u];W!u]DU!wN7!tF%V!uM6V!uM;V!uM;V!uM;V!uMDV!uM;X!uMDV!uM1Q!ys8W!ysaW!tm;Y!tmDW!ys:X!w96Y!w9;Y!w9;Y!w9;Y!w9DY!uJ;[!uJDY!w95!tD%Z!u7;Z!u7;Z!u7;Z!u7DZ!u7;\!u7DZ!u7/Q!yH8[!yHa[!tk;]!tkD[!yH:\!v{;]!v{;]!v{;]!v{D]!u6;_!u6D]!v{3!tB%^!tt;^!tt;^!ttD^!tt;`!ttD^!tt,!xo9_!xoa_!ti;a!tiD_!xo:`!v`;a!v`;a!v`Da!tu;c!tuDa!v`1!t@%b!tY;b!tYDb!tY;d!tYDb!tY'!x99c!x9ac!tg;e!tgDc!x9:d!vE;e!vEDe!t\;g!t\De!vE/!t>%f!t>Df!t>;h!t>Df!t>%!w[9g!w[ag!te;i!teDg!w[:h!v&Di!tC;k!tCDi!v&-!s{1j!s{;l!s{DjO1!v};k!v}ak!tc;m!tcDk!v}4!t&2l!t&;o!t&Dm!ug'!sc420!scDnO!#gp9o!vJao!uF:21!taDo!vJ4!sl52!slC21O1Q52!uO522p!#dY3S5!'1d$!&`89aO3S5!u[%!&`m&aO2S5!%m=$LQ3aO1S5Y!u|522O3S5Z!v#94!u9:S5[!u<,2O1O2S5\O2S5]O2S5^O2S5_O2S5`fYQ52Q5WQ5_g01cRQ34p+02OO2!s>$XQ5^g01eGS5ag01edS5b!&>@$5cg01gH!s3&dO2S5eQ25Q25!tx$0!&kT$hmS5f!s1%jES5g!sU&hO2S5iQ5RO3S5!%lA'iQ!sR'keS5k!sR$O2!&dT/5l!sS5mCS5m!sS+Y!sS-n!sS%g01naS5og0205S5pg021TS5q!sZ%1Q5pQ5q!s]'1S5rO3S5s!u=-232S5t!sU$Q5t!t/-!&'}'iQ1X!sF%!t|0v!sC'Y!sC&!tl/wO2S5xO2S5yO2S5zO2S5{O2S5|O2S5}!u_2Q5gQ25Q3Nf1!s-%Q5aQ5cQ30g024PS5~!vz%60Q1[!v+&S6!s'$2g0262S63g027WS64Q34g0298S65!t$$hQ61g02:QS66!x/$iQ5ag02;hS67Q2~Q5dQ!sq%8O2Q67Q68!#|;'20001S69O1S6:Q1^O5S6;O2Q30Q61Q69O2O2S6<!u&2!sB$7O2S6=O2S6>Q63Q!tf$Q!ta+5cQ!t\-!tT&5cO2S6?Q2~Q6=!s4&@O2Q6?Q6@!tb-101S6AO1S6B!tb&CO2S6DQ30Q5bQ6DO1Q6A!tj%EQ34!sa3F!s73G!sK6H!z0$!#D`&!wr0kQ!sD&!x}-!sK4m!sK+Y!sK35o!zT%!sH%1Q5r!sf0t!s>$!zJ/!zG0!sC$!tH0!zD'!s@%!t=,!#5z-i2O3HK!'F_$Of0Q6!$mu$5Q!zJ@6<Q!vL5I!v8@I!v8GI!v8DI!v8:I!v8?I!v8<I!v8=!v1+5A!t3$i!s+$!v4,f!#JV%5|!sR'i2P1zpB012PS6JQ5}g02=GS6KQ5jQ5|Q5}!s/&6KQ5lQ5{!s8$!s/$6KQ5nQ5z!s8$!s/$6KQ5sQ5y!s8$!s/$6KQ5uQ5x!s8$!s/$6KQ5vQ5w!s8$vQ5wg02=dQ1ZQ1^g02>@p,2z!'X+$6L!w31rO2Q1^O3S6MQ5}Q6LQ52!tl%f<!s1$lQ5{f:!s1$nQ5zf8!s1$sQ5yf6!s1$uQ5xf4!s1$vQ5wf2f1O4!s$,S6Ni2Q2H!$1,$QQ6MQ6!$$9$Qp,4HINPO6i2R2H8!s;$Ri2S2H!$em$Sf0O5!sQ%i2T2H!s2%T!s<+Si2U2H4!s2$U!s<+Ti2V2H!$+u$V!s<+Ui2W2H!$'L$W!s<+!$5+$M!s6+OS6O!v8&6;O2g02?KS6P!vH$hQ61Q!#5<%O6!{~96<!{b@<!{bG<!{bD<!{b:<!{b?<!{b<<!{bCeQ6>!~lH!#6K6Q!v0@Q!v0GQ!v0DQ!v0:Q!v0?Q!v0<Q!~lO6JQ!yK,CO2Q!yF+5cQ!#9x%!yF<E!v<@E!v<GE!v<DE!v<:E!v<?E!v<<E!yFFO!$3M%1!xu%!$3C$!s:7!sQ:!z#>Q5eQ!#=$7R!vj@R!vjGR!vjDR!vj:R!vj?R!vj<R!vjE36Q5X!s3&p+02S!#K]$5YQ5]g02@h!#E4%!t?&g02B]S6S!#Jr$6TQ6!&`D%6UO3S6V!u&'~!sG&WQ60O3S6X!#Oh$6VQ6!#K\$]Q2~Q6Wg02DBQ1E!&E:,!s%+4O!&iQ-2S6YO2S6ZQ6TO2Q1ZQ6TQ6YO!#N@$!t#%!|D%6U!uv$!t3$6Z!%-=$Zf0!sS&!#<$$!sQ'0!sQ,2~!sJ&Q6U!t/&U!sZ0p+02PQ6Wf0O6Q6Tf1O6i2X2E!sE%Xi2Y2E!'4v$Yf1f0O2n21!$>`$1012!yd&i2Z1a!zD$ZQ5Y!%0M$ZQ5\f5!s1$!#Mq0!sm$!#;4,Q1kQ5VQ5`O2eQ!#Rt6!#PK2!#Rt@5!%7O%O2ei2[5Hrom!#:a$[i2\4Hgr!s4%\!uD+0!uD3!#;#$i2]4Hag!sT%]!sT'01!sT;^3_!#<r%^!sSE_3_!#=1%_!sSE`3_!#=H%`!sSEa3_!#=I%a!sSEb3_H!xW%b!sSEc3_H!xx%c!sSEd3_!#?6%d!sSEe2_!%//$e!sREf3Hz!uV%f!zN=!ys,i2g4Hfr!v]%gi2h3C2!#B5$h!xoEi3C2!xA%i!t:=!sS'j3C2!xA%j!sSEk3C2!tb%k!sSEl3C2!ui%l!sSEm3C2!xA%m!sSEn3C2!xA%n!sSEo3C2!s3%o!sSEp3C19!s3$p!sSEq3C1!#FI$q!sSEr2C!t#%r!yCEs2C!s~%s!sREt2C!v%%t!sREu2C!w&%u!sREv4Hms!xZ%v!uTEw2R!sR%w!t$7120000i2x1epB212xi2y3EPI!s3$y!s+Gi2z4Hf!#5Z%zi2{2B!u@%{!t>+!{u<|4HRI!s`%|!u@E}4Hms!sT%}!sTE~2!#7L%~!un=!sR&302R!sR$30!sR?!v=$313HWRpB2131!s+ei324Hfr!vO$32i333HL!s3%3!v\D343H!w1%34!v,+!sS<53HW!sS%5!vZC!s+$O!w$D364HRI!sz%6!sTE74Hms!sT%7!sTE82m!sR%8!x+E92R!sR%9!x+E:4Hfr!}L$3:i3;3HL!s3%;!w5E<3HK!sS%<!sSE=4HRI!sT%=!sTE>4Hms!sT%>!wdH2!v4E?2R!sx%?!sR=i3@3PRO!zJ$@!s+qi3A5Vlook!s5$Ai3B5H!s5+Bi3C2HW!s2$Ci3D3HBS!tz$Di3E3H1!u;$3Ei3F2!#?4$3Fi3G2!#>k$3Go").
Qed.

End Walk.
End FXG.
