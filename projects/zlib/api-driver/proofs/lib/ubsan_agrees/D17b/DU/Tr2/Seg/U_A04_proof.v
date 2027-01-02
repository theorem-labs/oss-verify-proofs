(*                        (api r2          UBSAN, pin                     , lps         ): segment U_A04 = ARM 4 (def_params)
   of target_run on the r2 UBSan pin, the proof of                's U_A04_stmt (D17b/DU/Tr2/Seg/U_A04). Route (       ,
   UBSan section): dsl_step is inlined in the r2 UBSan target_run, so the walk has the PLAIN shape;                 11-15
   plain proof (w2 plain-tactic sources D17b/DP/Sp/P_dparams.v, edition t15, and P_dparams_head.v) with the r2 UBSan values,
   the UBSan callees of the 11-15 UBSan arm 4 (D17b/DU/Sp/A4_head.v: dsl_u8 and dsl_hset CALLED), and the shared r2 sites
   (        R3, R5, R7,    ,    ,    ) in place of the 11-15 closure over the concrete librepP.
   PART 1: the machine pieces u4_s0 .. u4_s11 (target_run+0x780 .. +0x92c, +0x18a8 .. +0x18bc), from my built
   U_A04_head.v, inlined here so the file needs only       
   PART 2: the small pure facts below are restated under their 11-15 names (RULING    ) from          's built
   src/U_A07_proof.v (its     block, each with its 11-15 source), word for word.
   PART 3: the arm: Section ArmU4, Hypotheses = the 11-15 Section Arm4O's carried to r2 (listed in the INDEX line).
   Template of the site calls:          's U_A07_core (the same DU sites).
   The TAIL of U_A04_core after the deflatePending post (u4_s8 .. u4_s11: note, report, note_msg, the accounting post) and
   its helper lemmas before Section ArmU4 were written by           (session         ; the     's assignment       ) and
   integrated here by me. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU ZdRdiBlkDefU ZdHdrpApiU.   (* the guard-is-false laws; used_set (image free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ArmKitP ZArmsGen BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.   (* dsl_choice_run (image free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BlkDef.   (* dblk (image free), qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepC BlkKeepC BlkSite.   (* PSd; WK; want_def_site_blk_pre (image free, built) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.   (*       's DU frame library, built in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_lib.   (*       's DU P_fr_lib (   ): bound-parametric frame lemmas, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2 ArmBudP_r2 want_def_site_stmtO_r2 hset_siteA_r2
     deflateParams_siteO_r2 deflatePending_siteO_r2 note_siteG_r2 report_siteGP_r2 note_msg_siteO_r2 minvc_reframe_r2
     minvc_reframe_h_r2 acct_tailK_r2 acct_post_r2 LibRepCurDef_r2 LibRepDef2_r2 LibRepBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A04.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A04_proof () := KReplay.lz_vm "#$mGI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2DU2Sp6USpTac:byte_cases!uF<3eqb!sC<6moduloC45stdpp9bitvector;definitions8bv_swrap!v6>N02!t3=shiftl!tp=mulK!xR72eq01!xl29Datatypes4bool00K!sFA1I!t$;0!wEd8zforallb!tR<3nat!x{/!sE7!zI=6eqb_eqC!u878eq_ind_r!vu=su!xg=3lor!wwBr!{&G1!yQA7bv_wrap!tV=add!x0=list02I4!sc&9micromega:ZM!s1';!sx%!x-$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!tLN!sRO1!tOK5!sOK7!w:B!}+>!sF$!w-76VarMap1t!vx8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!u{C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w~8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!ydF3Op2!x38!sp2!#5/<!v>%!t8J5!sm<6option!yI8!tZ2!t}F5!x\<8B!v^&!sH6!}K-CZ!sT$Checker_sound!sXA=!sX0!sR6!{A&4find!#5{<div!sC=pow!sC<7div_mod!y{F7!wsI!#<>85False!#Bn==mod_pos_bound!t9D!#4U%4!xC>3Pol01!#C1?3!w769SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW3!v+63not!v$Aneg!v$%!sM+5!t;$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!xSF!|4F4!u0<9mod_small!#F7dswrap32_i!{\=>pow!yI$!w0%!z684Tru!z5?:pow!sf&!upE6!sIE7!}==opp!#E#dlor_pow!#Gr<?!#Gr$_mul!sOGr!zp$!sO$<!tjU4D17b2DU3Tr23Seg;U_A04_proof@!#C`%32!y%%U!t/s9lor_u16_4I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I!#F$?2bv!#Px3!#:#40C!tZ:5!tJ$7Prelude5bvmap!#K@8or00C9!vJU3Lib3Mem7mem_inv!z'W!w6'5DUImg5psegs!tZ[4Step8rw_cellsI!slZ5Cells4cell00K!skf1!skg2!#LDAZ_to_b!wIf<PDSL_STATICS!wP[5Frame5munch!#F0<prod!#S4>!sF$1!tRbwmono!yh\Exec3evt!sg[6MState2M!vib3mkR!#4}r<P_U4_RET_U8C!t's7!t'$U8!um[8PropExec7seg_rom!v^a:!zI$_refl!sob!yf$!so`!uQ+6v_andi!~8A9bv_signedK!#8|C!#XIAD!#3'%_obligation_!#[1<4land!swA;bv_un!tl%!v+[7ZBridgeBinr64!su+_lit!syc6zr!sm$!#;g?3Sem5alu64K!sN@5Instr5aluop0:!#<cH4sext!y=d8alu!y?%!sp[StepFast;sf_evt_step!udHinstr08K!udItree02!sSO1!#SnC1C!#BIX:fetch_word!#eeA2!t0Z8is_ecallI!vhM!#C3BDecodeC:d!s-$_any!xbd8sf_congTK!u]Y>!#F2&result01!yON5!sRG;branch_cond!x]=!yT16bv_eqb!v;l1!#3&D2w0!#5c@6bv_add!tbd<sf_!v1&pc!#9Zgd!#3A\4StepD!#7;'!#97&!u^^!#AH%6w0_lit!#6rM1!#6Gi!v+^!sp+5v_mul!#:>b;zr_land!#:CH7mul_div!vQHmul!vQh5m_mul!~QNB!zpgsrli!v{cA!#?0-!w,$!z&N7!#=vIz!#=vksrli!w,N9!w,hubw!w,c9zr_!#Zv$!#BEH32!wMN2!szFlow32!v+ew!v+$!wHN=!wHhl!xdJ!v-%3!z&jll!#5Yg!#8T]4StepF!#9N6_r!tid7!#86%!x<N:!sRN7!#7$Hsize04!#E3Y<write_to_me!#RY[3Mem2wa!$&3<of_nat!tqK6BvBase=!ws$le_byte!#`:[!#@}'@sf_install_storeI!~RD4core00K!sOJ1!trdAsf!tj%8_direct!#em<3nat!#d|\!t@+=sf_addr_ztobv!$0=;trans!|>d9b_addsext!t787f_equa!$5D<7add_0!}o^!ul'6!ul$4!snd7sf!#Z@_4Step>!#go&!#um%!srZ!#fC$:!sp%size!tc`D!#k1%!zM%_c!}:$K!#t6<1!t<`A!uy+!t=%ok!u|a5c!uw_!sj%7cell_at!sla6c!#4l_!y72writ!uMb8!uM$up!y~\3TacA!wm%lb_of!zt&!#YV;length!t<fu!t<-!st^5dfact!$$|5;ZifyClasses7rew_iff!sMB5mkrel!#648if!~z&!siA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB9and_morph!u1Ceq!vB$!#7U14Znat5Nat2Z9is!$#i<!$'#26!xD\Mem3le8!sf_:!ze%_!sm_Tac?!#6,%tx_introK!sr^4ib!$;O$!$056a!#]Z$!sA66eq_sym!$-I<add_assoc!|T`ib!#7L]3Tac9!vI+!sl_B!#5r'frame!#l<^3Tac@!su2!#4f_6wds_okI!w,_wdesc!#~]\!sj-1!uA_>!#u,$!#JK$w!#@2\Frame;!#u1$!#:k$!#K}X8!#>fb!#3:%4C3!#eA$7tactics<!#EZ%_help!#=L_=wa_of!#Q$&!}a<in!#R:`D!#Aq3!#@B]!#?U$!so%bytes_4'!sr[!#K%/!sy%goal!#R2M3!#7wh4!#SyM6!udd?!#Pu,loa!#zwA:bv_extrac!$^x>N!#tLL!#SB%@!#S=&_to_word!#bFH9bvmap_set!u~hload!#R$&!swd!#Nr$!#Sjd@!#Sj2!sx[!#mw%;lit_add!#m|K!z$%3!u?d:sf!#TF$MR!srd7sf_btgt!$gt=N0!#tFA5bv_eq!$1Vr=checkZ4!$PA%!$2\r!t+&!#7E79False_!$Pm>7eqb_neq!$ILdland7_mod8!v`t!$6='HSET".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MEM := (word -> option byte).

Definition P_U4_ENTRY : Z := (addr! (AddrU.f_target_run + 0x780)).        (** = P_ARM_ENTRY 4 *)
Definition P_U4_RET_WD : Z := (addr! (AddrU.f_target_run + 0x790)).       (** ra of the jal want_def *)
Definition P_U4_RET_U8A : Z := (addr! (AddrU.f_target_run + 0x79c)).      (** ra of the 1st jal dsl_u8 (level byte) *)
Definition P_U4_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x7a8)).      (** ra of the 2nd jal dsl_u8 (strategy byte) *)
Definition P_U4_RET_HSET : Z := (addr! (AddrU.f_target_run + 0x7e8)).     (** ra of the jal dsl_hset *)
Definition P_U4_RET_U8C : Z := (addr! (AddrU.f_target_run + 0x868)).      (** ra of the 3rd jal dsl_u8 (u16 low byte) *)
Definition P_U4_RET_U8D : Z := (addr! (AddrU.f_target_run + 0x874)).      (** ra of the 4th jal dsl_u8 (u16 high byte) *)
Definition P_U4_RET_PARAMS : Z := (addr! (AddrU.f_target_run + 0x8b8)).   (** ra of the jal deflateParams *)
Definition P_U4_RET_PEND : Z := (addr! (AddrU.f_target_run + 0x8cc)).     (** ra of the jal deflatePending *)
Definition P_U4_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x8f0)).     (** ra of the jal dsl_note *)
Definition P_U4_MSG : Z := (addr! (AddrU.f_target_run + 0x914)).          (** the note_msg call = ra of the jal dsl_report *)
Definition P_U4_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x920)).      (** ra of the jal note_msg *)
Definition P_U4_WANT_DEF : Z := AddrU.f_want_def.
Definition P_U4_U8 : Z := AddrU.f_dsl_u8.
Definition P_U4_HSET : Z := AddrU.f_dsl_hset.
Definition P_U4_PARAMSF : Z := AddrU.f_deflateParams.
Definition P_U4_PENDING : Z := AddrU.f_deflatePending.
Definition P_U4_NOTE : Z := AddrU.f_dsl_note.
Definition P_U4_REPORT : Z := AddrU.f_dsl_report.
Definition P_U4_NOTE_MSG : Z := AddrU.f_note_msg.
Definition P_U4_FMT : Z := AddrU.a_target_run_19.   (** "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n" *)
Definition P_U4_OUT : Z := AddrU.a_target_run_20.   (** "  out" *)

Lemma P_U4_ENTRY_arm : P_U4_ENTRY = P_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** small image-free facts (the 11-15 P_dparams_head's, restated)      *)
(* ===================================================================== *)

(** brute-force check of an identity on [i, i + k) (11-15 P_dparams_head.checkFrom4 / checkFrom4_sound) *)
Fixpoint checkFrom4 (k : nat) (i : Z) (f : Z -> bool) : bool := match k with O => true | S k' => f i && checkFrom4 k' (i + 1) f end.
Lemma checkFrom4_sound : forall k i f, checkFrom4 k i f = true -> forall b, i <= b < i + Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros i f H b Hb; [lia|]. cbn [checkFrom4] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b i) as [->|NE]; [exact H1|]. apply (IH (i + 1) f H2). lia.
Qed.
(** the same on [0, k) with a Z bound *)
Definition checkZ4 (k : Z) (f : Z -> bool) : bool := checkFrom4 (Z.to_nat k) 0 f.
Lemma checkZ4_sound : forall k f, checkZ4 k f = true -> forall b, 0 <= b < k -> f b = true.
Proof. intros k f H b Hb. apply (checkFrom4_sound (Z.to_nat k) 0 f H). rewrite Z2Nat.id by lia. lia. Qed.

(** a goal [l = r] over Z, both functions of [x] with [0 <= x < k] in context, by enumeration (the 11-15 byte_fun_eq4,
    generalised to any bound) *)
Ltac enum_eq4 x k :=
  match goal with |- ?l = ?r =>
    let L := (eval pattern x in l) in let R := (eval pattern x in r) in
    lazymatch L with ?gl _ => lazymatch R with ?gr _ =>
      let E := fresh "EB" in
      pose proof (checkZ4_sound k (fun y => Z.eqb (gl y) (gr y)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; exact E
    end end
  end.
(** the same for two words [Z_to_bv 64 _ = Z_to_bv 64 _] (any word terms): compare the unsigned values *)
Ltac enum_bv4 x k := apply bv_eq; enum_eq4 x k.

(** two variables: [0 <= x < kx], [0 <= y < ky] *)
Lemma checkZ2_sound : forall kx ky (f : Z -> Z -> bool), checkZ4 kx (fun x => checkZ4 ky (fun y => f x y)) = true ->
  forall x y, 0 <= x < kx -> 0 <= y < ky -> f x y = true.
Proof.
  intros kx ky f H x y Hx Hy. apply (checkZ4_sound ky (fun y => f x y)); [| exact Hy]. exact (checkZ4_sound kx _ H x Hx).
Qed.
Ltac enum2_eq4 x y kx ky :=
  match goal with |- ?l = ?r =>
    let L := (eval pattern x, y in l) in let R := (eval pattern x, y in r) in
    lazymatch L with ?gl _ _ => lazymatch R with ?gr _ _ =>
      let E := fresh "EB" in
      pose proof (checkZ2_sound kx ky (fun a b => Z.eqb (gl a b) (gr a b)) ltac:(vm_compute; reflexivity) x y ltac:(lia) ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; exact E
    end end
  end.
Ltac enum2_bv4 x y kx ky := apply bv_eq; enum2_eq4 x y kx ky.

(** the machine's u16: (hi << 8) | lo (11-15 P_dparams_head.lor_u16_4) *)
Lemma lor_u16_4 : forall b0 b1, 0 <= b0 < 256 -> Z.lor (256 * b1) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0.
  assert (L : Z.land (256 * b1) b0 = 0).
  { replace b0 with (Z.land (Z.ones 8) b0) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; cbn; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. replace (256 * b1) with (b1 * 2^8) by (cbn; lia).
    rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.

(** clang's inlined dsl_bounded(V, 16384) on the u16 (lui ; addw -3 ; mul ; srlw 30 ; srl 30 ; sll 14 ; or ; subw ; zext16), in
    the exact form the walk leaves: q = (x * 65533) >> 30 = x / 16385 <= 3, so (q << 14) | q = 16385 q. A pure lemma (   ),
    restated from          's src/U_A02_proof.v (mod16385_clang, bv_wrap32_smallU; the same clang sequence in arm 2), with
    lor_u16_4 for its lor_bytes. *)
Lemma bv_wrap32_smallU : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof.
  intros z H. unfold bv_wrap. replace (bv_modulus 32) with (2^32) by reflexivity. apply Z.mod_small; exact H.
Qed.
Lemma mod16385_clang : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  (bv_swrap 32
     (Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a -
      Z.lor (Z.shiftl (Z.shiftr ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                   mod 18446744073709551616) 30) 14 mod 18446744073709551616)
            (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                                  mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536
  = (a + 256 * b) mod 16385.
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A04_proof ()) [] "#%}>p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002]S17Q!s%7g003BS18O1O1S19O1S1:!s2%;O1!s/%<O1S1=O2O2S1>Q1>g003g!tW%53S1?g005PS1@g0060S1Ag006WS1BQ1;O1S1Cg0075S1Df0Q16Q1:O1S1EO2O2!s5$7!s%~!s%o<!v,%!v1%FO1S1G!s2%H!s?,!s$5S1I!sE?!s$MS1JO2g007US1KQ1=f0O2O2i201cpB0120S1Lg0082S1Mg008LS1Ng008lS1OO2S1Pg009LS1QQ!s>$9fg00;0S1RQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg00;OS1S!|p%TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1!s$~!s$~!s$~!s$~!s$~!s$HQ13Q1LO3Q1OO3df2f0O4Q1QQ1NQ1Lf2O1!s?$Q10!s%$1!sA'?f1f0O2!sC&QQ10f2f1O3pB1000S1\!s;&1f0!sG&!s[$2f1!s[&S1]!sR%Q1]!sR&3f2!sg'g00;n!t1%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2!tu'\pB1121!s+$2f0Q1@Q1AQ1CQ1Df4Q!#=1&JO2S1^Q!#9c$4O2S1_f1!uE'Q1^Q1_O3g00<NS1`!s9$!sP$5O2S1a!s6$!sO%@!t-+g00<lS1bg00=IS1cf0f7O2S1dQ1c!sK$Dg00=fS1e!s4$KQ1dQ16g00>FS1fQ17Q1f!s%I!#@\%gO1S1hO1S1i!xE1S1j!s1,kO1S1l!ui+m!#?|&h!sE%n!#@6+!sv$oO1S1p!sU&!vZ-eg00>kS1q!s4$mO2Q1n!vh+!s$%!sY&6Q1HO1S1r!sf$g00?QS1sf7!v`&6!#AQ'fQ!#?O$tO1S1uO2S1vO3i231z!x?$3Q!w?&sf6Q1aO2S1w!w?8Q1bf0!w'+Q!v~'f0Q!un-x!t~$Q!uQ8Q!uL&x!uL>!uD$vO3!ti'w!z,'0g00?nS1yg00@NS1zg00A:S1{g00AfS1|!sI%BOS1}!sW$TO2S1~Q!s4&SO2S20!z%$C8S21Q!sW$Q20!sG'WO2S22!sG%dS23!tb%yQ1zQ!sT'g00DPS24!s1%E9S25!sa$=O2!sl'UO2S26O3!t,&!s<&RQ1SO1O2S27Q20O3O3Q23O2g00EbS28Q1zO1O3!tJ$FBS29!s7$g00FbS2:!t<%G@S2;!~`$O2S2<f1g00G^S2=Q10O1O4g00H<S2>!s5$g00HZS2?g00I>S2@!s;'IiS2Ag00JHS2BQ2Bg00JhS2Cg00KHS2DQ!sQ&Q2AQ!sG$Q!sB%lS2E!sB:LPS2F!tq%M;S2G!uf$3O2S2Hg00M^S2Ig00NES2J!sA$7!|e%2S2K!u'$NhS2LO7S2MQ!t29Q!t,$Q2Kg00OHS2NQ!t3&=O2S2OO4Q2LO7O7g00OoS2PQ2BO1Q2?!sr9!uY8!tHBHQ2IQ!u5&8O2S2Q!tC&S2R!saBQQ2NQ!ts-S2SQ!tq+!tZ[g00PQS2T!t0%g00Q4S2U!s4$OQ2KO3O3S2V!tB&!svBVQ!vo,rO2S2W!tz+O8O8g00QW!sf,CO2S2Xg00R9f0f2Q1PQ!#J$&Rkf!zZ$!#;%$g00SW!xy%f1O3O4S2Yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!~g$7i284__x2!s4$8Q!~r&>!s%$1Q12Q13Q1sf2!#5S%!}t$S2ZO2Q15Q2Z!uS$O2!#;>$!s++127!s+$8f0f7f8f5f6O4i297__arith!tW$9!t/+f0O2S2[Q15f!vL%O2S2\!#6<&Kf1Q1lO2S2]!s6$!#6<62!#6<-f0Q1nO2S2^!#6+>!#>?$!#6'>@f2Q1uO2S2_!#65+!tb$!tXKQ1Kf2!u3&`!#7f;2^!tQ;!tG3g00T6S2aQ2]g00TSS2b!#;B&!#<A$2c!uI+!tnDf0!t[$S2d!t^1!wT%e!t`&S2f!tc<g00U0S2g!v-$6Q1IO1S2hQ!#6v%Q!#6m%Q!#6I%Q!#6B+UQS2i!}[V!|]$2hO2S2jg00V5S2kQ2H!|h'6S2lQ2XQ2Y!{q%!{e%!{\%!v+&2hQ1!}}$mg00V\S2n!#Cz%2of0!zU%!#Az'2]Q1sQ1KQ2hQ!w:$!tI&!x0$@!s6'O!#:y$W9S2qQ2`Q!uwE!#48DNQ2j!#5a'r!uI=5Q13!tc&s!u5/!}o+@!t`%O2S2tO!}i%t!u+&Q2gf3Q1u!t|E!wp\!|K%uQ!wk3v!wkB1u!wk&wQ!wf,x!uW'S2y!#I+'3!wh&1uQ2a!uE$!zk%@!s2&S2zO2O3Q2qf4!ubH!w`Fu!w`+{!w`B!tP%|!u/,}!wc1!tb$O2S2~!wb&~!u7'2aQ1Kf5!#3A$3!{Z%!~''Kf6!s>&1!s>+2af7!sr%3!sN&f8!s6&!#Ll'!s%/!#B\/!#B'&ZO2S34!#Bp'W`S35!s1%XIS36!s1&jS3!#?Q'38!sb'XO2S39!#B}'27Q24!s/$!#CO$!tX$:Q20O3S3;O3!#C0'!tY&1{!tY1YO2S3<!s:&39Q1~!sX%!#E4,27!si&!sk<VO2S3=!sX'6!t`1!v_$>!t#&!t%0!sL/!#I[$7Q!#KV$S3?!um%@!u@$!sW03>!tE'[O2S3A!sE+!vb$Q!v]$Q37Q1kO1O2Q3<!sf,2!sP'=!tK:!#MiF!#cl?!tA$27!ua%!wD-O!#HW2!tO02hO2S3B!tz0!ub%BQ39O3S3C!s=1:Q22!un<t!vY%DQ!#I<,!s^&@!tj$S3E!uv47!s%|t!vNB!s$@S3F!vq%0!vq4Q!#K<,!s;%!#3q&:!uQ$!s+%!#3}$f2Q!#KA$4O2S3GO4f!sM+!s=$3O2S3Hf5!s5&5O2S3IO4O4!#4^+!#H\ygO2S3J!#5?&3K!saA3J!#5o/O7Q!#JLB!tW@!tQ%!{a%8!w7$2S3LQ2kQ!#Hi%!#Ha$uQ2KO3S3MQ3JO3!#Hd'!#Kn~!#M}$f!te-N!vB+O!vBBN!#=m/!vBc!uy$3L!#<W&lO2S3PO3!vC4jQ2QO3Q3N!v@~!v@'3L!#M1G3L!v$$W!v$6!tIWQ!uj$K!tI+!sj:!#RdC!xR$!vl%6!xR,S3QO2S3R!#N{+7O8!s$'!#>=:!#Mp$!#Mh$i2:4__x!#GX$:i2;4__x4!s4$;i2<4__x5!s4$<!tI$!s%/!#M4&!~|$SQ15!#>n%O2!#A43f2O2f5O2!#?F,f5O2Q15f5!#Cv%S3T!#B=%30!#FV'f3O2f6!s^16O2S3UQ15f6!#NK&3V!#dk&0f5f6!sT%3UQ12f6Q3Q!#K~$!#Oj1!s+5!#O|'!s+$:!s+$;!s+$<f0f1f3f:f2f4f5f6f7f8f9O:!#Ao$i2=2r2!s2$=i2>2q!s2%>i2?2r1!s2$?i2@2q!s2%@i2A2M!sJ%Ai2B2D!s2%Bi2C2M!sJ%Ci2D2D!s2%D!uS+Q2pQ2af1!#@?%W!#C5-3WO2Q12Q3W!uh+!s^-a!#H7&Q2a!#PE&3X!sf0X!sf&X!sf&!#N^83!#PN+!#D3$3!~<&Y!#<~%Z!#PQ63ZO!#PQ:zO3f0!tu,1Kf4!#b5$!t|'!yk&!ty-2af5!u9&[!u'&[!u'+!#R_$af6!sH&\!u;$!uA77Q!#PJ31@!#E~']!#R9'!si&`Q10f0!st<8!#Qo+1!uy,S3^Q1@f0!s3&_!uv433!#SI0!t0C3^!#}P$!sk@!#es$2bQ2c!#SJ$3`O2S3a!t%B_f1!t%E!slBf0!skG1sf0Q3aO!#U^<8!u]%!sk92g!wm$Q!#N$,7!#N$+32O2Q3]!#Mo&8!sP$!#LI/33O2Q15Q3!#NP+!te%bf9!#\<&f!#jb$GO1S3b!uH%S3c!t~03_!yL+:!yL&d!vL3!sX0!#\,%Q!sM?f0!sE0MQ!{5%9!t/&eO!#6\&2Q3eO3S3feS3gQ3fg00YH!tW+h!#6+%:O2S3i!#O9&!sA$j!#OG+<!uv&!#5`-S3kg00Z9S3lf;!sY&m!st&;O2Q!sf+2af=!sf8nQ3lQ1Kf<!~y&o!~y&p!wE'oO2!sj'!s?$q!sx+Q1Kf>!s]&r!sD&s!t-3tQ2g!tI&g00ZjS3uQ2wO1S3v!v:&>!#S~/>!xT+@!s2+!#ub&Q2q!s:&Q2|!#R[/?!ur&w!yB&w!ub0g00[CS3x!sM&Q15!#Um%2S3y!sn$!s7%@f@!sn&z!uk%3z!sL$!sn/jS3{!sM&Q2w!#5b'fA!t%&3!#w_,\PS3|!s@'!sS+1@fB!t5&}fB!uR,a!s=+~!sM&C!s6%40!t2$gQ1KfD!w6%4!#T]%3uQ2mO1S4!#8P'KfE!sI&3!#\`/43!#ZJ&1@!s3'S44!v{0!s>'Q2s!#[>/1KfF!s{&!#>@$S46!ve%46!s|&!sj&3xQ!sI&Q15!#^_%2S47!w'&2h!su&G!su&8!su&9!w6%49!w60Q3{Q!sI&Q2m!#9n/H!sg&:!t;&!w=+Q3|Q!s<'!sZ+!tC%I!sZ&;!sD%4;!wB-Q!s<'!sT+J!#:x,10p-0p-!#XG?!#QZ%8Q1~O3!#U&$!#O&0!#N|2<!#N`+!#O%%3Q3G!#NQG!s=:{!#nud!#MH,!#Z5$4<!#F,%g00]6S4=!sh7f6O6O7O8!#J-C!s=:R!#L/`!u/%u!#K[23K!#H#$!t%_KQ2kQ!#Qt+4>!suaQ!#Mk+3MQ4<!#M`cRQ!wX:7O6!s|/!td>g00]Z!tl'T!ul'U!s/'G!t{$bO2!#W&$S4?Q2kQ!y,+!#L0P!#L$$!#Kx&E4__p!#sB$Ei2F4__p!#sB$F!|}6!#8@,f3!#Kh$!}t&14Q3jQ3U!#9o-!#9R%3f5O3S4@!s5'!#LS+4!#LS-3Sf9!#=B&Q1bf5!$&F%Kf6Q!#?7'4Af7!#38&!s+>!#K`<E!s+$Ff0Q15fL!#?u%5!#e3%f9f8fEfLf=f@fBfDfKO;!#Kx&G2r!#fu$G!#KZ&H2H8!s2$Hi2I2H7!s2$Ii2J2H6!s2$Ji2K2H!wH%Ki2L2H!wZ%Li2M1r!s1$Mi2N2q!t#%Ni2O2H3!s2$Oi2P2H!#LU$Pi2Q2H!#LI$Qi2R2H!sV%Ri2S1H!s1$Si2T6__sat!se%Ti2U!s6%!t@%Ui2V!s6%!t\%Vi2W5heq_q!s5$WQ1@Q3c!v+$g00^=S4B!s6%Q3gQ3fQ3hQ3kQ3mQ3nQ3pQ3t!#;P%=!#7t%C!#99%DQ!#;K'3r!#;A+3s!#;9$!#@0&4E!#;9+S4FQ2q!sA,G!#;?5?!t5&H!sJ&I!#;?%I!#;?/S4JQ3xQ!sL+KQ!#;:4@!sp&L!sJ&M!#;:%M!#;:/S4NQ3{Q!sL+O!#;@2A!sm&P!sG&Q!#;C,S4RQ3|Q!sB+S!#;I2B!sc&T!sG&UQ4T!sc,VQ2aQ!sB+W!s],C!s]&X!sA&Y!t]$gfD!#@/%ZQ!#CT'E!#CT/E!sG&[!wK$!s5+\!wJ/]Q2q!s@+^!#C`2F!s?&_!w>&_!#C`/S4`Q3x!sK+aQ!#CV1G!s?&b!w2&b!w22cQ3{!sK+d!#CW/H!s<&e!v~0fQ3|!sA+g!#C[/I!s<&hfI!sV,iQ2a!s@+j!sP&J!s6&k!#??$!#5=/!#?B-!#nC'!#n}/!#j06!#mc%4l!#jT-!#k#'26O3!#mq+!#h7$S4mO!#nl73B!#pi$4n!t9'4!tT4C!#l13=!t006!t0%oO!#m7F3:Q34!#lY2DQ!#r`,!uc3!#jO%!#lj+3EQ4n!tB%p!#j\7S4q!#j[8!#j@,6O2S4rf6!#Bm&O4f2Q!#jh/3Hf6Q3IO4S4sO4S4t!#C/{3O!#=n:8O6S4uO7O8S4v!#BNZr!#DWl:O2S4w!#f'G4w!#i,1O8S4x!u:[l!#@kG!#@W&QQ3PO3S4y!#iL53LO3S4zQ4w!#Bm'O8S4{!thC!#D;p!#ju,S4|!t$`!#oG%!#i>&S4}!#E5\!u9D!#kE/S4~!yqf4?!u0'50!yiB?!tO2!#Ee+!#EiV!s+$<i2X4__x!sL%X!#Eu$!#7M8!#:J$3Sf7!#9I'51!#?'-f7O2S52Q15f7!#>o053Q2o!#@>&Y!#jc+5O2f8!#;e,5!$PR$0f4f7O3S55!s5'!#FI+5O2!t6%6O3S57!sG&7f!s5$8Q!#k7%!#<?$bf7Q1sf8Q1Kf8!#FZ+59O2S5:Q15Q59!#kp%!#F\7!#kVU!s+$X!#G$$!#Fz$!#j2$f8f2f1f9fEfLf6f=f>fBfDfGfKO>S5!#F{%!s+$!#Fu%!s+$!#EK$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$WO3O6!#Ed&JO2Q!#E_%J!#E_;4DQ4FQ4GQ4JQ4KQ4NQ4OQ4RQ4SQ4VQ!#Aw$!#Ab$4ZQ4]Q4^Q4`Q4aQ4cQ4dQ4fQ4gQ4iQ!#>W$!#>M=!#:\,!#9kD!#8eD!#6sD!#5Sf!#4sD!#4FD!#3UD!#3$I!#w3$JO2S5<!#33o!#3'D51Q53Q54Q55Q57Q!}H+!|},J!|}{Q!|U~!|UB!#sQ$c!#O;$`S5=Q3c!|W5g00_lS5>Q2cQ16Q1iO1S5?O2S5@!$:V%2cO2S5A!#4n%5?!#I}$13!#p@%!sS%B!#hD15C!#hs&!sd$Dg00`TS5Eg00a0S5F!s`%!$_L$!$^B$Y2Ha!x3$YS5GQ5DQ5E!tA'!t'/!sF$HQ3l!#PC&!sK&3rO2Q!#j9-!#N~&5I!ti1Q2g!#P4&!#Qf+4L!#Qf+5IO2Q4M!#en1!st%!#QU2!#ON&5J!v4%5J!#9Z/Q3x!sI'!#QE/4U!#L|%U!#eD4!#Oc$!#Q&/!#O\%!#e:2X!sP21@Q!#hd&41!#e0/!$>Y+4!$6Q$g!#No%!#PD+G!#PD/!#NO%5KO2Q4b!#ln0!sB%!#P42!#NP%5L!v#&L!#P4/Q3x!sH&!#P-/4!x-&4h!u~3!#Np%!#Ov/!#Ns$!u|1!s;'!#Om-K!#:{$K!uy-!s:&!sG&L!s3,!s%2!#O[1!#OR&!$='+5!vc$l!#N,$!#O#4!#Nq+!#P>3!#OB+2O3Q!#NXM<!#NX422O3S5MQ!#N&9!#N#=3If5!#Mu/!s2,!#Mz,5!#i}I!#:e~!#:e,!#:Ce!#eUAaT!s-%b7S5N!vL$!$Pk$cO2S5OQ1BQ1iO1O3S5PO2S5Q!#GJ/!#;EF5P!#;:5!#;6XQ!zs22sQ3T!{P'!#FO&2`!#FO+4!$24&!sK&!#ec'5f4!#eT&!$3V%rO!$//&2g00bZQ5BO1S5RQ4A!#[D%AQ5B!#;sG!$2>@8f2f9fGfNf=f>fDfIfM!$2>&!s+$!#;p~B!#d2$Z!#dB$!#f+$Zi2[!s6%!#fH$[!s+$WO2O!sF%A!s+$BQ1cQ3af0O2g00c7Q1pf0f0!$PWd!$9c'pO2!yl+!$P\:!#6q$pO2S5S!$P\'5T!$%4%3!$3S'f!s3$3S5UeS5VQ5UQ!#=}%!sa$WQ5AQ5S!#=b%3`!#=W2X!#<r%!#=B$1p!#=B+!#=<&Y!#=</!sh0!sF$ZQ3l!$&@&5[Q3i!$%C/!$&'75\!$%C%;!#cv$5!$Y\%5^!#>J&]!#=}2!#hL%5_!sq3`Q2gQ!$&+&5a!#>',C!#>',_O!#|~$!sm'!#;3,S5cQ2q!sA,d!#></4E!{x&E!#>1/S5eQ3x!#iH'5f!#>70I!#;7%I!#d505gQ3{!#i3'5h!#=k+5I!#d+-5iQ3|!#@i+j!sN-JQ4P!sN,kQ4!ub%!#YY$g!$$X&5l!#>1+D!#>1/!#gp$!v+$!#g|&5m!v'/nQ2q!s@+o!#>>/4\!v&&\!xC0S5pQ3x!#h$&5q!#>:0_!v%&_!v%2rQ3{!#gv&5s!#=p+5K!v$0tQ3|!#@6'u!sM-LfH!sL,vQ4e!u~$h!#6+&!}a3;Q10f1O2S5w!$M_Z!#ZBEIQ!$Dd,S5x!#:NC!#[>G!#:J$!#:?%o!#:?$y!#9_,!#9W@!v0$1Q2[Q12f0!$=i%S5z!wj$4!#U}$3`!}Z0127f0fDfEO2S5{!#4%$!s+$!#7Vqi2\!#74$!#55$\i2]!s6%!#u_$]i2^!s6%!#u{$^!s+$!#8-$WQ!#5B$3l!$^3&5|!ze%f8!$6N1:!#417}!#41%9!#41%~!|{%60!#41&~!#411!#4S&61!sq262!#v$%:!$-H+S63!#48+5!$gz,61!#48$5!$go+!sm'4Q2q!t4,5!#KK2!#5:&6!$21%6!$210S67Q3x!sL,8!#4@/5!#qO%5!#qO169Q3{!#5R'6:!#3p+3s!}>/6;Q3|!#5E'6<!sN,4IQ4!}@,6=Q2a!#58'6>!sH$!$<]$g!$6_%S6?!#4K+B!$?H,!w7$}!v0/@Q2q!$6k&6A!#4:00!#4:%0!#4:06BQ3x!#5]&6C!#4:/5m!u{&m!u{2DQ3{!#5J&6E!#3k+4[!uz0FQ3|!#5=&6G!sM-_fF!sL,HQ2a!#5/&6I!sF$b!#\_+!#4G2!#4=^!#nx93!$,h0R!#EXG!#YJ'1Q2[!%4a$4!~n/!#X6$f0Q12fBQ3QO2fBfCO!$#q$!#CS|\!s+$]!s+$WO6!#an%a!#an+aQ1J!~i&5WQ5XQ5YQ5ZQ5[Q5\Q5^Q5`Q5aQ5cQ5dQ5eQ5fQ5gQ5hQ5iQ5jQ!#</15lQ5nQ5oQ5pQ5qQ5rQ5sQ5tQ5uQ!#9Y0!$9\6!#Pi,!$9b+!#y=18!$d[>I!#vl2!#x6+7!#xD'!$dU%rO!$bg0!$jv120!tR-;!s/'A!s/'!#y_&5M!#y9%!#QX-!#PpH4r!#Pd/6!#wg&4sO!$;]|4u!#uOGu!#;b/!#Pb@!s=;!#fZ,!#=7?!#wC$9O2S6J!$c453NO3!#uF0!t_[!#yAC3K!~o;9!$>3`!#xOO6JQ!$br04z!$f%-!$=}bQQ2kQ!$eW'!sr`!#wc%Q!srK!#vd[6J!#V@G6J!$dQo!#P}$!#}'&5yO3S6K!tWIKQ2NQ!#l,~B!$>y9!#I2%|Q11f7!$bk%!#b=-2x!#>u%3Q56!#a-+sQ11Q52f:!sO,!#x@'!$c},6!#x@0Q!#x1'7f5!#Xo$!#y7&!#Xo-Q13Q1Kf7Q3`O2S6!#d#%6L!#md}!s+$!$?e%!$Ml%14f1!#YD%KfDf6f7f=f>fCfFfJO?!wG$!#<s~!#<s+!#HR/O3O6Q2dg00dAf0Q1pQ5T!s:$3_Q4Bf0!#=2,|Q5}Q60Q62Q63Q64Q65Q67Q68Q69Q6:Q6;Q6<Q6=Q!#Db-6?Q6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ!#B;,Q!#B8W!#N^k<!#NKO!#N90!y]2!#N9$BfCO!#Lb$!#B9~!#B9-!x8$eQ5=f0!wy05@Q5CQ5GQ5H!#B,|!x,|!x&?!#f]$!#8N,!xWFP!xWW2Q5R!#Gx$5f1!#e-2127Q!#Si~!s+$!}w=2O6i2_1!$IY$_Q2aQ!%3#%f1O6i2`2QR!uF$`i2a1Q!s1$a!%WK$n211100001012!s/$0!#Tt$aQ1eQ2]Q1nO2g00dj!s3%!#dlmn!#dlKnO2!%;%+O6!%RQ%2]!th$eSQ2]Q!#{Z+;O1S6MO2Q!#{L'!s4$!#{L-6MO2S6N!#8E0!#dp/6M!#dp2!#dm/!sb012YQ10!#I+820!$]6%!%4[1!sJ2!$D`$!#I/3S6O!|WN!$8Zh!#]$&S6P!#HtAy!#]k0C!#DL+!|eH2\!#=0+2]O2S6QQ15Q2]!v|$!#6J34f3!#6J/!{s&O2!#P[$2]!#P['!s1$Q10Q!v\r!v/J<!u|V!uq+!#9=72f1!uq'O3O6i2b2X!~v%bi2c1X!s1$cQ1cQ1af6!{{$g4f6f5!#77X!%SU-S!#buM5f!%V?$O2Q1>!u927!$\-$!}x,!$t}'Df5!%c^-f0O6i2d2E!#ar$d!s+$!#5U$di2e2Hb!tF$e!}K%i2f1!s7%fi2g1!$,i$go").
Qed.

(** the same identity in the form arm 4's walk leaves in s4 (the stepper's masks: Z.land _ (2^64 - 1) for each mod 2^64, and
    Z.land _ 65535 for the zext16 of [sll 48 ; srl 48]) *)
Lemma mod16385_clang4 : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  Z.land (Z.land (bv_swrap 32 (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a -
     Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a * 65533)
                                               18446744073709551615) 30) 14) 18446744073709551615)
           (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a * 65533)
                                                              18446744073709551615)) 30)) 18446744073709551615)))
     18446744073709551615) 65535
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb. rewrite <- (mod16385_clang a b Ha Hb).
  change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16).
  rewrite !Z.land_ones by lia. reflexivity.
Qed.

(** [snez] of a signed int (11-15 P_dparams_head.snez_mod4 / snez_land4) *)
Lemma snez_mod4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? rcv mod 18446744073709551616) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551616 with (2 ^ 64).
  destruct (Z.eqb_spec rcv 0) as [->|NE]; [reflexivity|].
  assert (0 < rcv mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcv 0).
    - rewrite <- (Z.mod_add rcv 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  replace (0 <? rcv mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma snez_land4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? Z.land rcv 18446744073709551615) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. exact (snez_mod4 rcv R).
Qed.

(* ===================================================================== *)
(** ** the pieces                                                          *)
(* ===================================================================== *)

(** +0x780: hn := 0 (the line band's word at SP + 264) ; want_def(V, &hn)  (11-15 dp_s0) *)
Lemma u4_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall m', munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold P_U4_ENTRY, P_U4_WANT_DEF, P_U4_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 264) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(** +0x790: back from want_def (a0 = the stream word): s0 := it ; dsl_u8(V) (the level byte) *)
Lemma u4_s1 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x10 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_WD, P_U4_RET_U8A, P_U4_U8 in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x79c: back from dsl_u8 (a0 = the level byte): s1 := it ; dsl_u8(V) (the strategy byte) *)
Lemma u4_s2 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8A) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_U8A, P_U4_RET_U8B, P_U4_U8 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x7a8: pend := 0 ; bits := 0 (the locals at SP + 1152 / SP + 1204) ; s10 := 2 ; s == NULL or sc_out == NULL -> the
    shared tail | dsl_hset(V, K_DEF, s, s, hn | DEF_USED)  (11-15 dp_s2, the scan now a call) *)
Lemma u4_s3 : forall (Q : machine_state -> Prop) (SP pv sout hnv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 -> 0 <= sout < 2^64 -> 0 <= hnv < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C4 j1] -> rw_cells psegs m (SP + 1204) [C4 j2] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (* s = NULL or sc_out = NULL: the shared tail with s10 = 2 (DSL_SKIP) *)
  (forall m' (z10 z18 : word), pv = 0 \/ sout = 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 z10 x11 x12 x13 x14 x15 x16 x17
                      z18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* both there: the dsl_hset call *)
  (forall m', pv <> 0 -> sout <> 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3)
                      (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.lor hnv 256)) x15 x16 x17
                      x10 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_HSET) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8B) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR SOR HNR MI F1 F2 SO HN KS KC.
  unfold P_U4_RET_U8B, P_U4_RET_HSET, P_U4_HSET, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,1152(sp) ; sw zero,1204(sp) ; li s10,2 ; bnez s0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2944 *) zstep.
    eapply (KS _ _ _); [left; reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
    (* mv s2,a0 ; ld a0,16(s8) ; bnez a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec sout 0) as [SZ|SNZ].
    + subst sout. br_f B1. try clear B1. (* j +0x2944 *) zstep.
      eapply (KS _ _ _); [right; reflexivity| exact MU| exact WM| | |]; assumption.
    + br_t B1. try clear B1.
      (* ld a0,264(sp) ; or a4,a0,256 ; add a0,sp,504 ; li a1,3 ; mv a2,s0 ; mv a3,s0 ; jal dsl_hset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (KC _); [exact PNZ| exact SNZ| exact MU| exact WM| | |]; assumption.
Qed.

(** +0x7e8: back from dsl_hset: the UBSan alignment check of s (8-aligned: not taken) ; level = b0 % 11 - 1 into s3 ;
    strategy = b1 % 5 into s2 ; next_in := 0 ; avail_in := 0 ; s8 := band A's statics cell ; next_out := sc_out ;
    dsl_u8(V) (the u16's low byte)  (11-15 dp_s3a with the operand arithmetic of dp_s1) *)
Lemma u4_s4 : forall (Q : machine_state -> Prop) (SP pv sout b0 b1 : Z) (w0 w8 w24 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 < pv -> pv mod 8 = 0 -> pv + 112 <= SP -> 0 <= sout < 2^64 ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->   (* the stream is outside the image (11-15 DU A4_head.a4_s4's premise) *)
  0 <= b0 < 256 -> 0 <= b1 < 256 -> mem_inv psegs m ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (forall m' (z9 z11 z12 w18 w19 : word), w19 = Z_to_bv 64 (b0 mod 11 - 1) -> w18 = Z_to_bv 64 (b1 mod 5) ->
     munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) z9 (Z_to_bv 64 (SP + 504)) z11 z12 x13 x14 x15 x16 x17
                      w18 w19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_U8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b0) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_HSET) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A04_proof ()) [] "#6x$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3g00hNS10p-0pB1000g0000S11Q!s%-g00iUS12g006WS13g002]S14Q!s%1g003BS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%'g00j8S1=Q12Q13Q17!se%>O1!t_%S1?g00jZQ!tF$>FS1@!t=$!t5&AO1S1BQ1<O2!sh'!t9$CO1S1DQ!t7-!s%eg000iS1Eg002?S1FQ!uy4!s%C@!s%$!u1&GO1S1HO1S1IO1S1JO1S1KO1!s$;S1LfTO2Q!tN$?QS1MfUQ!tS6@!s/'!v9$NO1S1O!sf%P!ss/QO2g00TS!si'!tc&R!s6$!wo$SO2S1T!sM$9LS1U!xx%5PS1VfV!sM$!xM$W!sH$1ES1XO3g001cS1YQ1XfVO2Q!s\$Q1VfWQ1WO2Q1XO3Q1EQ1MfX!si$KO1S1ZO2fY!sm$0NS1[!sG$XfXO2Q1YfXQ1TO2!sD$kFS1\!se&ZQ1ZO2Q!wLE:!uO%]!vp7^!vn$Q1LfZO2O2Q!tJ+Y!tJ%Y!t-$]O1S1_O2O2S1`Q1`g00k`S1ag00ldS1bfV!tl$mlS1cQ1bfWf^g00?nS1dg00o2S1eg0107S1ffZO1g00EbS1gQ1eO1O3S1hO4Q!s`%XQ1Mf_!vI&dQ!s^$1<S1ifZO1Q!sY+!sV+YQ1Mf`!u{1!yw,jO1S1kO1S1lO1S1mO2Q!t:-ZQ1Mfb!sb47!v<,nO1S1o!tY'Q1fg012AS1pQ1;g012gS1qO2S1r!tj8[Q1MQ1q!t/$!~a$s!sp-Q!sk$faO2S1t!se3?!}14UQ1<f0!s[%g00<lS1uQ1Vfg!t+$@!{R&vO1S1w!y'&5O1O2O2O3!sd&2!sd%!s\,!sY$x!sJ%g0146S1yQ1dg015:S1z!#5Q$O2S1{g015ZS1|!s9%fkQ1Mfk!wk$S1}O4!uK${Q!sF'Q1}!sG&FQ!wD%~O2!sL6!sI$!wZ$!sS'9O1S20!sS%gQ1{O1S21O3O3O3fdf7!tu$6:S22Q1bfef8O3Q1aQ1bf9O2!w;&:fn!w&2Q1XO2S23O1S24!w-,S25!wp+;Q1Mfo!z4-Q1iQ!sX%6!sX/7!sX+<Q1Mfp!u5&!xA1oO2S28!xA1g017>S29Q1bfsg018?S2:g019AS2;!xD'1:CO!wk&frO2S2<fffefdfcfb!s=&qO2S2=f<!uP'Mfr!z~4!s%%G!{&&2>!s/'?O1S2@O2O2f;f:f^f]f\f[fZf9f8fXfWfVfUQ1rfTfSfRfQfPfOfNOOfi!tn+;`O2fhg00OoS2AQ1<O1S2Bf=g01=8S2CQ1bO1O7O3!#:W$!s+Mi203w19pB1120i213w18!s3$1i223z12!s3$2i233z11!s3$3i242z!sY%4i252m'!s2$5g0082S2D!yy%!v<4!s+/@!s21!s/+6O1S2EO1S2FO1S2G!#61/2H!s,%I!s<1JQ1sO2S2KO!#8B'!w^4!sZ3LQ2KO3g00<NS2MQ11Q2K!s`$!yy$_f0!yq3eO2S2N!yq1i261zpB0126f2Q2Lf0O6!sh&^Q2L!si3dO2S2O!z\4>A!}U2ffQ1Mff!~C%2P!}u52P!sG&!~;;f!~;+fQ!~3&!~''S2Qf_O2Q1yQ2Qf_f_!~8$?JQ1bf`O2Q!~?%`f`O3Q2MQ1<g01@SS2R!u;&hO2S2Sg01A[S2TQ13!#3n$2Ug01BCS2VQ2!#>X$GO1S2Wg01BfS2XQ2UQ2WO2O3S2YO2S2ZO2S2[!#6_51CYS2\fi!sU$S2]O2S2^O3i271b!w2$7!tf$1fh!uc$U!si$!}I$2\f0!t3%2Q2^O3!w`%Q2D!sI0h!sI&S2_O2g01D7S2`!sB$SO2S2ag01DaS2bfhg01F4S2c!}-$YHS2dfi!#4W%EQ1Xfi!s0'!wp&e!s4'V!#7H%O2!|x/g00_lQ1RQ1!t7$fQ1Y!sT$R!sm,SO2!s<'T!sc1S2g!sK'RO2S2hg00`TS2ig00a0!s|%f1!uj$!~3$82Ha!uv$8S2jQ2hQ2i!sf'!t$/!sF$kQ2d!u$&!uP&kO2Q!uE/m!uX&l!uH4U0S2mflQ!#Bh%ZjS2n!};'WQ1XO3S2oO1S2p!s<%fmQ1Mg007US2qQ1Wg00T6S2r!t1&O2Q2lO2!#4u&g00W9S2s!sD&!v:'!tZ$t!#Ag'Q1Vfn!s<&uO2S2vQ1YQ2u!wJ0g00[CS2w!sP&!sq$W!#:>%x!sq$!s7%V!#:'%S2y!v,%2y!sL$!sn/jS2z!#:R&2o!ue&2rfp!t%&X!u6-\PS2{!s@'!sS+1Vfq!s9$fq!sR'Q2r!s:&S2!~%%Vfr!s6&}!t/$mft!s6&~Q!vn+uQ1MQ!vi$Q2rf!uj'Q1V!s2&S30!vn,S31Q2s!s@+2Q!vd2v!s?&3!v?%33!va0S34Q2w!sK+5Q!vW2w!s?&6!vW%36!vW0S37Q2z!sK+8!vX0x!vX3S39Q2{!s>&S3:!vY0y!s<&;fy!sV,<Q2r!s@+=!sP&z!s6&>!v_&xQ1wO2Q!zb,w!zb%3?O1S3@!vr&y!vr'w!sz&w!vr'!s2'!w{,s!s:&!zZ'wO2S3A!vt0z!s<&B!vt&B!sk&!si'w!sH&!si$!t_$2S3C!vy'wQ1Vf{!si&D!vy&D!vy0Q2z!sH&Q3?!vs,|!s|&!vs+Q2{!s;'!sN+1Vf}!s9$f}!zH/!s:%S3E!sJ&~!s6&F!vg&~Q1x!vg0x!vg&GO1S3H!s<%p+01@!vj'xQ2r!s7&x!vm&!s5/!vp-!s=,!vs'xO2S3I!vs/p+01A!s?&J!vv&J!sq&!vv+!sK,!so$x!vy&K!vy'x!so&B!so&L!v|&L!v|3!sK,Q3G!w#+p+01C!t,&!w&/!s>-!sT+!t7%D!s<$!s0$!w3-!s@,S3M!sS,E!s9&NQ1!#X]'dg00@NS3Og00C8g00AfS3P!#R{$BOS3Q!s1%;0S3RQ!s%'g00;OS3SO1O1S3T!s,%UO2Q!s`$Q!s[$Q3TO2!s1'SO2O3O3g00CdO2Q1gQ3OO1!s7$FBS3V!s5$g00FbS3W!t@%G@S3XQ11f2O2f!s7$^S3YQ11O1O4S3Zg00H<S3[!s8$g00HZS3\g00I>S3]!s;'IiS3^g00JHS3_Q3_g00JhS3`g00KlS3aQ!sQ&Q3^Q!sG$Q!sB$LPS3b!tU%PQS3c!s1%NES3d!vS$5O2S3eg00M;S3f!s9$ZO2S3gO3S3hg00M^S3iQ!sT&!#W5%2S3jO4g00NhS3kO7Q2AQ3_O1Q3\!tU7Q!tl9Q!tg$Q!tD&!z<$lg00OHS3mQ3eO4Q3kO7S3n!t,ac!s+$j!t6'QO2O3Q3ig00b7!tN-RO2Q1;O3S3o!tH&!uLgLO2S3pQ3iQ3j!uG+q!t$'g00KHS3r!t,Vl!sz$!vC,s!sVBeQ3mQ!uQ+O7S3tO8!s$%g00QW!sb,`O2S3ug00R9f0f2Q2Dg008LS3vg008lS3wO2S3xQ1UQ!s9$Rkf0f2O2Q3wO3dg00SW!x?%f1O3O4S3yi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x2!s4$!#:Y$1Q!#\X$0!zj&zf1!#5e&!s0%!sD$3!xZ$Q1!#`%$Q1Lf4O2S3{!#\:+4!s\$f4!#]^%!#3z$!s+812<!s+$=f0p+01Kp+01Jf`fbfdfeO6i2>7__arith!u9$>i2?2r2!s2$?i2@2q!s2%@i2A3H18!s3$Ai2B3H17!s3$Bi2C3H16!s3$Ci2D3H15!s3$Di2E3H14!s3$Ei2F2r1!s2$Fi2G2q!s2%Gi2H3H13!s3$Hi2I3H1!tA%Ii2J3H1!sM%Ji2K3H10!s3$Ki2L2H9!s2$Li2M2r!s>%Mi2N2q!s2%Ni2O2H!t~%Oi2P2H!t}%Pi2Q2H!t|%Qi2R2H!t{%Ri2S2H!tz%Si2T1r!s1$Ti2U1q!s1$Ui2V2H!tw%Vi2W2H!tv%Wi2X2H!tu%Xi2Y2H!tP%Yi2Z1H!s1$Zi2[8__sat13!tU%[i2\!s8'!ts%\i2]!s8'!uQ%]i2^!s8&4!sy%^O2O2O6Q!#M50Q2a!#M6'_O3e!sE5g00>kS3|!s7$Z!sk$!sR12[!s5%g01G;S3}g01GcS3~Q2Sg01HOS40Q2U!se$YO3S41O3S42g01I:S43Q2SQ2U!sA$!tk+42Q2_Q1<eO3g01JDS44Q1bfkQ2;f_!#Q'%jO2S45!#Y-+!s=&iO2S46!s3&gO2S47fY!#YF&!#YC$!sC&fO2S48!#YP&fM!uj'JO2S49fLfKfJfIfHfGfFOOfa!#['&!#Z~4!#Ww4!s%%v!#V\,4:O1S4;O1S4<!s9'=!sF+2S4>f`Q2BfbQ!#ZW%Q2VQ1C!#b-&@!t11!#Y6@!sD+!#Xj$4?!s,%@!t],!tP'A!s95BQ2XQ1CQ4BO2O3S4Cg01KQS4DQ3~!tb$B!tb$NO1S4E!sR$!s7$!sq$2O3!sI'W!sA-@!sA'YO4S4F!sf$6O1S4GQ2:g01L=S4H!xf$!s+?g01Lj!#]|$4Ig01MWS4JQ1<fFO2Q4IO4Q!s5%TO2S4K!s8/ZO2S4L!sr'I!s<&M!s]&S4M!sP+^O2S4N!tJ1!sV'Q!sV+O!s8&XO2S4P!sN3J!sN+QO4S4R!t'+_O2S4S!uU7!sa'R!sa+T!s8%Q47O2S4U!sO3L!sO+V!t,+\O2S4W!t#9O!sV+X!s8&VO2S4Y!sN3H!sN&O4S4Z!s,%[Q2B!w_=!s_'S!t/+\!u0'6O2S4]!sO2Q49!sP+^!u1+]O2S4_!t$9P!sV+`!s8&WO2S4a!sN3I!sN+bO4S4cO4S4d!tC'5O2S4e!u7>Q48!sf+f!s9&2^O2!t43K!sL+g!u4+[O2S4h!u49N!sV+i!s8&UO2S4j!sN3G!sN+kO4S4lO4O4O4!#3{5@Q!#3=+S4mO2S4n!#3@1O7Q2DQ1=Q1DO1S4o!t1$DQ4CO2S4pO2Q1UQ4og01N9S4qQ1bQ4>O2Q4pO3dQ2DQ3vg01O;S4rO2S4s!#A$&1O[S4tQ4CO1Q4r!sR&1=Q1zg01P[S4u!#n^$4vO1S4wQ4JQ4vQ1|Q!s?$Q4FQ4GO4O2S4x!tR&wg01QGS4y!s{&xO3dg01R8S4zQ!#{$%1SBS4{Q10Q2:!zE=!s+%kQ4j!~V&hQ4iO4Q!|},!|_&fYO2S4|Q4gO4S4}!x2+`O2S4~!su1!{0'2!{C$MO4Q4_Q4c!{}$50!{}C!#40$S51Q4eQ!{R%NQ4RO4S52!t#&!#9~$kO2O2S53!sn:U!sn&!tx'0O2S55Q!~W%WQ!}]%O4fbQ4nfaQ2Bfc!xw,O2i2_1tpB012_Q3}Q3~Q46Q41O3Q2^f0O5!#dg$Q1XQ11Q!#ox$l!w1,!u]/52Q!ts2!tb'!u?&0O2O2!tgK!#e`&!#=p&!s~&!#3t-dQ!}i3!}P+3O2S56!x4$!xZ$!|>&S57faQ!{w4!#<99!#=V:!s%%O!#;a2!s$1S58!#;o%58O2O3S59g01TJg01U6!#;K%!#;f'4E!sI%:!#;d&X!#;d&X!s?%;!s?$3!tP$jO1S5<O1S5=!#<5%!s/$!sO%>O4S5?Q4GQ2:Q!ud$3v!|6%UhS5@Q1;Q23Q23O3S5A!#3C5!#3L+!t0$BO1S5CO1S5D!uO,EO2S5F!#@}5!sK/GO2S5Hn010!s#$20000S5I!#497!#41'59O2S5J!#41&Q!#4+%nO2Q5JO3dQ!#3t&Q4tQ59!#3o-!#3W4!u}$O4O2S5!#rD%4wQ4y!s^%5K!#3R$VUS5L!yR$!#3J0!{?D56!{06f0!|p8`1y!{4$`!wS%Q!wN'g01W_S5MO3g01XDS5NQ1;Q4nQ40!xB$;Q5>O3O3Q!s?+!w:%4!v{$OO3!v}-101Q5Ig01XiQ5AQ4mQ5EQ5GQ4GQ5=Q5>Q!#va$5EO2!s1'GO2O9O4Q5AQ3v!#8#$f0!vH%3vQ5Af0O3S5P!s3$P!~Z&o!#6eEQQ4P!#6e%NQ4O!#6B'bO2S5Q!sR1I!#79&S5R!vj$iO4!sW+cO2S5!#AG:Y!s]&T!wc$`O4Q!#7F+\Q4L!we$S5U!sv$!#72Aa!sr&V!#4^/m!#6w$WQ!#?p,aO2S5X!xu'1Q4hQ4MO4S5YO!#5C0nO2S5ZO2S5[!tC:e!vB%56Q4X!#:%%}!y_&e!y?%f1Q5FQ!|T3fdQ2Bff!#6&-i2a2K!#T?$af1!x/+Q3wO3!x\&1XO2S5\!#b9&XQ!#to%3O2S5]O3S5^dS5_Q5^!#8@%5]!sO$!#Wt%53S5`f0!#9T$a!t#$!#zc%1Q1X!#zc$!tD%`Q1X!t<&b!tO%!#WB%[!sH+f1!sn%c!sF&UQ11f2f1O3S5d!#kb%5!#PL$1!sR$3S5f!sd,2f1O2S5g!sd$S5h!#dC%5h!sX&3f2O3S5i!s>%g00;n!t@%f1n20!vj'1!vk$000i2b1m!uC$bi2c1n!s1$cS5j!u/&5e!vw$b!s+$cS5kf0!uY%!u#%l!vq,1XO3S5m!#{J$Q2RQ5ZQ2TQ2UQ!#{%+!$#@$>!#5{$nO1S5oQ!#{1$5o!#7i$pO2S5qO2S5rQ!#{12Q2\fo!sP%2S5s!wK&!#z|&n!wx&!#z|05oO2S5tO2S5uQ!sZ+!#{&3n!s}+vO2!y4&!{#%wQ2bfnQ2cfnQ2d!#sw&5x!#[u%q!#xG1s!sF&y!#z+15zQ2fQ2gQ2jQ!#y6$!sP'{!sp&s!sp/30!sf3|Q2~Q31Q32Q34Q35Q37Q38Q39Q3:Q3<Q!#qx$!#qn'|!t+&}!#uO+}!#uO/}!#tX%!#o6%!sS$~!#uO,60Q2s!s@'61!#uO2~!s?&2O2S63Q1YQ62!sx&!sg'4Q2w!sN+!#uR2!#nq%!sB$!#uU%6!#uU167!#m_%!sN'!#uX/!#ni%!s?$9!#u^-6:!#mh%!sD';!#ua-!#nW%!s?$<!s3$!s_,=!s}&!sF'>!sY,C!s9&?!v}%!t,&wO2S6@Q!#u]&!sb&!#u`+!s7&!#uc&!s5/!tD,A!#qw%!s@%S6BQ!#ud0!tM&!sB$C!#cY$6C!#ug/S6D!#qr%!sN'EQ!#ue0p!#p?$!sB$F!w4&F!w42G!w4&!sN'H!#uq-p!#pm$!#ut0S6I!w1&!sA%S6J!#u}-p+01F!s?&K!s3$!s_,L!sz&!sF'!#q|,G!s9&N!w1,G!#r7$6OQ!#v#-H!#v#2H!#v#0H!#v#1S6P!w1&!s@%S6QQ!#uz4I!sB&R!w1&R!#uz/S6S!w1&!sN'TQ!#uu4!#vV$S6U!w1&U!w12V!w1&!sN'W!#u{2K!#u{2S6X!w1&!sA%S6Y!#v%2L!s?&Z!s3$!s_,[!sz&!sF'\!sY,M!s9&!#;3$1!#tf&Q!#t_%Q!#tO$1O2S6^Q!#t9%!#o_;!#no9!#nBH!#p#$_O2!#nJ+6_!#pz+tO8Q3uQ3ypB212!#fB$:!s+$;!#m#$S6`Q!#<U%E!#=%$2Q1Yf0!sz%2S6a!sB,!uF$bQ1Yf1!#lS2!sp$c!#l>$PfeO!#hU$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#ht$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#iR95w!#;;%Q5v!#iR55wQ!#iM$5qO2S6d!sP45r!s5&!#S@$5ZQ!#iA'5pO3S6eO3S6fQ43Q5ZQ2U!s<$!tU+6fQ5v!#i<$!#RE%s!#E|<!s+%iQ4W!#De%QQ5!#aq+fO2S6g!#E93|!#FV$6hQ4~Q4TO4S6i!sZ+gO2S6j!#Es9L!s`&k!#SX&8O2S6lQ51!sf+dO2S6m!#G1&VQ4NQ4`O4S6nO4O4S6o!#HDBh!t2&p!t2'=O2S6q!#H=-eO2S6r!s`4!#J}$S6sQ4SQ4OO4S6tO4S6u!sp'<O2S6v!tF95[!sd&wQ56Q4\O4Q!#K''5TQ4_Q4XO4S6x!#H[%iQ5FfhQ2Bfj!#kBb!sP15nO1O1S6y!#S:%6z!s/'{!#VF,6|O!#VY26}!#VY%6}O2O3S6~Q!#kE-!#k=-!sd$!#k=,FQ2EO1S70!sI-z!sI%S71Q5pO4S72!#V>%!v2%!x7/6uQ!vu26w!w:&5sO2!vl+!v[-!#o|75CO1S73!uJ+2S74!w&2!#Uq16~O2S75!#Uq15FO2Q75!#Uq26~!#Uq@!uX$O4O2S76!#Uq-!s^$76!su$!#b@%Q!#b;JX!yP$!}Q$SQ5TO4S77Q!|n+6kQ5X!v=$S78!{E+hO2S79!vn1p!#PU/pO2S7:O2S7;!~N%6rQ!{R$7<O4S7=!|rC!#34$S7>!w~$^O4Q6gQ6iO4S7?!t70sO2O2S7@!sn96l!sn&AQ55!~c%6mQ!~H%O4fjQ74fiQ2Bfk!#XH-!#b5/28Q6eO3S7BQ5s!#b8'<g01Z7S7CQ5M!#MB54?O1S7DO1S7E!#M=%7!#^j$7FO2S7GO2Q!#M:37EO2S7H!#M3&S7I!#NP&3!sS+Q7Cf0Q!sf$!sP,!sM&!zp&MQ1X!sH$O2Q7I!#ME%7HO!$YO'MQ5]!sG&S7Jg01[?S7K!s\+!#85&7J!t1$!#9&&7CQ23!tH,eQ5Mg01\QS7LO6Q3}g01]WS7MQ5M!#9D+7FO3O3S7Ng01^CS7O!vM$U!s>%!t7+NQ7H!#9F/t!x0&!y>/7?Q!xT27A!xx/Q2\fp!#Or&7PO2S7Q!x`2S7R!xc9!#5nB@!#5n0!s%:7D!#5B,7S!#5U37T!s95U!#5h%7U!y4%VQ4DQ7M!#5M&w!#5E+!sd$!#5h,X!sA-S!sA&7FO4S7W!#5]/!vP0!~81!v\%7HO2S7!~C%O4Q79Q7<!#\i$!vM&!#5`2@Q!#5X0Y!|Q4!#5X/7VO2S7Z!#5X174O2Q7Z!#5X27V!#5XAW!#5X'[!#5X-!s^$7[!#5XW`Q4N!#5X$6mQ5VO4S7\Q!#55'6p!#3A&S7]!#5X'iO2S7^!v{1>Q6qQ5T!#4Z-_!#`RD!#6{$S7`!{E$^O4S7aQ6jQ!#6m+!#5@%t!{@%b!sn97;!#cA%!{x1q!#Y=$7cO2S7dO2S7e!#761fO4S7gO4fkQ7YfjQ2Bfl!#5c5!}[$!#5U+Q2RQ28!#E7$7hQ!#4z,7P!#Z|1oQ!#Z|'5u!sE,!#Zg&5s!#ZU'28O2S7iQ2bfoQ2cfoQ5{Q5|!#Yu2!$NQ$!#J1%u!#Yr/6O2S7j!#J3'000Q2m!$ND%!#YE+w!#YE/w!#YE&36O!$Ks/!s?%!#Y52!$M}%7k!#Pt$7!$We0Q2w!$N_&!#Y+-3;!u#%3;!$GU2!$NE%!$OH/!$NH%7l!$GR0!s>&!$OE/{!sQ&mf{!sP,r!s=&!sJ&|!s3+!$KS$!v&/p!$K=-W!$K=+!v0%6!v01!sB,!v32p!#ZR+7nO2S7o!v9$n!v93!sN,!v<06<!#St%<!$Jk9!v?2p!#Zu'!$Jk7!vB2p!#Xh$W!$Jk;!u,$p!sS,E!s9&qQ!#Wm'!#Z<$!#[u/D!#[u2D!#[u&6F!vT4!sB%!#[e5!#Yu%7r!yd&r!#[e/!vQ&!#Z]%!#[_-6K!vQ&K!vQ7!#Z:$!#[L2G!#[L2!vQ&G!sT2!#Yz'w!vQ%H!vQ2!s@%!sP,I!s6+!vK%!#YV$!#[7/J!#[72!$Q6&Q6U!vK4!sB%!#[#5!#Y7%7s!vK&s!#[#/!vK&!#Yw%!#Zy-6Z!vK&Z!vK7!#YT$!#Zf2M!#Zf2!vK&M!sT2!th%N!s<$!s0$!vK2!s@%!sP,O!s6+6`Q!#WW&Qff!#WW~!#WW~!#WWH7i!#WW's!#WW57iQ!#WL&!sE-7h!s5&7BQ43Q28!#W037BQ5s!#Dh/u!#;d5!#=d17XQ51!#@y$^Q7_O4S7tQ2BQ!#;K:!#S;E!#DQ1!#D]4@Q5nO1S7u!#D$+v!#D;4w!s95x!#DN&x!#DN$y!#S8/1~!#D3,w!#S8214!#S;%zO1S7{!sQ-v!sQ&!#S=$|!#D^/!v'%!v^0a!#Dd/7Q!#DY'bQ7fO4!vU$!#S55!un%BO1S7}O1S7~!uO+2S80!#?Q3!#Dc0yO2S81O!#Dc1YO2Q81!#Dc3y!#DcA|!#Dc&82O!#Dc-yO1Q82!#DcWOQ4S!#Dc%rQ6s!yd%!vN&>!yz$R!#~P,jO2S8!$&j07`Q6vQ5VO4!#Ct&O4S8!#D]C!#F$$S85Q7b!#D]$86Q79Q!#Er+!#D]%uO2S87O2S88!sq96q!sq&9!#Dc2r!#Dc$8:O2S8;O2S8<!#FV08=!xd$lQ80fkQ2Bfm!#SE;7:Q6eO3Q7P!#SB/_MS8>Q7d!#KD$8!%+x$!#Rl/2qQ8:!#S<$2S8@!#E'0Q7cQ1!#y&1qf0!sU&Q!sU+!#x|1qQ7c!sy+A!#EN'7dO2S8BQ2bQ7cg01`TS8CfqQ5o!#EQ/!#k&3!$`B$!#j}+!$ZW\fQ11!w;&D!$\]&!s^@8D!$Z_1!#k':!#<2+5o!#;}$5o!#jZ%f!$R^$>i2d6__sat!s6%di2e!s6%!$T,$eS8EO3!#7|4qQ8B!w7+A!#7|3!sE$!v~&HO2!sM48?!s5%g01a`S8F!$zo$bJS8G!y-&4S8Hg01c6S8I!yA'!tS+8HQ8A!#8I/!#`n&!|R5!|0%!s2%6pQ7e!#8O%S8JQ88Q!{4=!#8I<!#8U1!#Un4@!s+1@!$P$$8KO1S8LO1O1S8M!#83%8N!#8F38!$<T3S8P!#8Y%8PO2O3S8Qg01d=S8RQ8G!#dp5!si$!#8^+!sA0N!#8y0!#Vd,!tj$!t,$SO4S8T!#8i/!vx/!vY%!w+0!#3N&8@O2!#36/!v}&!#VF5!#8a/U!#3R3!#8a/8QO2S8VO2S8W!#8d/80O2Q8V!#8d28Q!#8d&S8X!#8g8!uV$!#8g$Y!#8g-!sa$8Y!sa$Z!#8jTTQ4~!#8j%gQ6hO4S8[Q!#8M'7`Q7X!v>$!#8m'kO2S8\!vl15Q7@!#9O%!#W1-!#]j$S8]O4S8^O4S8_!#9%B!#:F$S8`!wx$^!#:I18<!#:I%S8a!#97/vO2S8bO2S8c!t#96v!t#&dQ55!#:h1O4fmQ8UflQ2Bfn!#8l5!~O$Q8GQ8!~~$4Q8@!#V\,!#e-:!|\,k!|#,eO1S8f!#e=%8f!z}%gO2S8hO!#e=58fO2S8i!#9G&S8j!#e=:!sf$!sP,!#e=58h!#5-$j!#9^%8iO!#e=0!sG%S8kQ!#e8$!s6$!#4r'k!t+$!#e80!tC+eQ5MQ!#e3%Q!#e-18gO3O3S8lQ!#e%'!s9$!t$+lQ8i!#5t/w!yn'!yE-8aQ!xJ28d!#>J0qQ2\fs!#:8%m!#8<%O2!#@E3n!x^9!#e-h8e!#5]-oO!#5p3p!s95q!#6'&q!x}%r!#e-;!sd$!#e-8!t:$2O3Q8gO4S8s!#e-;!~=2!#5]%iO2S8t!~H'8\Q8^!#aE$!vM&!#GY5@Q7}O1S8!#JF'O2S8v!|T4!#5n0rO2S8w!#GQ18UO2Q8w!#5k3r!#GQ@!u[$!#5h$x!#5h/rO1Q8x!#GQW\Q5X!#5e%jQ6kO4S8yQ!#5E'85!#3D&!#5e'lO2S8z!w$1`Q7bQ6h!#4k15SQ5RO4S8{O4S8|!#eDD!#7>$S8}!{`$^O4!x#6!#3,%mO2S8~!#:i%!#H'1w!~4$90!t497@!#eb5!|Y$t!|Y%91!#rK$9!sl$3O2!#87'8]!|_$94O4fnQ8vfmQ2Bfo!#6?6lQ8i!#61,8>Q8;!z3%95Q!#Gu7m!#5t$2S96!#Gu18:!#Gu7!sU%Q!sU+!#Gu38:!sy+7!#Gu'8;O2S98Q2b!sF$CfrQ5oQ!#Ds:98!t5+7!#Ds598!s|'i!#4&%!sM/95!s5&!#9E-8iO4S99Q8I!v0'!tD+99Q97!#5n/x!x16!z]28t!z]'8zQ!y{'!wh;!#DaB!#5I@@Q!#DD'9:!#5+39;!s95<!#5?%9<O2O3S9=Q!#D?-!#5?-!sd$!#5?,!#V:,!t:$2O3Q8SO4S9>!#5?<!v81!{G%96!#8`%!v@8!#C|4!#54/9?!{I4!#54/9=O2S9@!#542vO2Q9@!#5429=!#54@!uP$O4O2S9A!#54-!s^$9A!#54V51Q5Q!~M%79Q6pO4S9BQ!#4l'8`Q55!~<$!#54'mO2S9C!vu1}Q88Q6k!#4=16m!$&o$9DO4S9E!#54C!#6e%S9FQ90!#54%!wt4!wV%91!#=^'O4S9G!#54/x!~0%H!t497b!t4&I!#575u!#57%J!#57%KO2S9LO2!#7a'8{!t@%MO4foQ9?fnQ2Bfp!#DP?~!~1$Q96!#VA/diS9NQ93!~~$3!$aV$9OQ2VQ9O!$aW%!s/$!{~%PO2S9QO2S9RQ1!%\X4=fS9SQ2\Q9K!}r-!s%~!s%f!#b+&S9TO1S9U!~{3!s${S9VO!$OX&S9W!#9A12\Q92Q9VO2S9X!#9L29Sf0!#sc&!s`+!#9L09SQ9X!t++Y!#9L'93O2S9Zg01f1S9[Q92O1!#9D19SQ9Z!t,+Y!#9D2!sE%9Q!sE49R!s5&3}g01gCS9\Q93g01goS9]!y\$;Q9PO3S9^O3S9_g01hZS9`Q93Q9P!#9V-_Q9Y!#9V/y!|S6!#3#1!|T291!#Ki$9aO2S9b!#>[%O4Q9CQ9EO4S9cQ2BQ!|P;!#h}E@!s+C8O1S9dO1S9e!x_%f!xr5g!s95h!#:&&h!}&%ig01idS9jQ9\!#W,5!si$!#WH8!t?$2O!v|$4S9k!#://!uv%!s2&GQ!#4V1!#4E'9W!#3}3!vP$!#:/2!#<n04;O1S9lO1S9mO1S9nO1S9!#K:+2S9p!#4a3!#:O0iO2S9q!#:O19?O2Q9q!#:O3i!#:OAk!#:O'r!#:O/iO1Q9r!#:OWRQ5!#i0%7^Q7>O4S9sQ!#:/'8}!zN4J!zN&tO2S9u!vs&!#:m'nO2S9!$AR09FQ8cQ6p!#9v16r!$0+$9wO4S9xO4S9y!#:pB!#<I$S9z!xU$^!#?H$!sx&!|H19J!~6$!|:%S9{!#:p/yO2S9|O2S9}!t7988!t7&~Q55!#<x'9D!yL&pQ9pfoQ2Bfq!#i`89\Q9LQ9^O3Q9W!#Hd,9NQ9bQ2`Q!#:8'!{M%!s/$!|4$:0O2S:1O2S:!#WS5!#:3%t!#6O$:3!s\$S:4O2S:5!#6x5a!sO&6!#6x7!tA$2Q!s`+!#6x3:6!sJ&S:!#IF+9bO2S:8Q9[Q9a!#6s6:8!t$+7!#6s5:8Q:1!sE4:!s5'!v\&bQ!#6i':0O3S:9O3S::Q9`Q9bQ:0!#6d,::Q:!#I<0!y&'!yg/9{Q!x\29~!yH1!vz$!#@F$v!#@F$:!$A|$Q!#;$,O2!x}2S:<!y$9!#X<Q!#J--@Q!%}K$S:=!#6U3:>!s95?!#6h%:?!yZ%@Q!#6c-!#Il-!sd$!#fj8!t:$!se$AQ:0O4S:B!#Io;!#3%7:5!~k,9vQ9x!#Ex$!v>&!#6f2@Q!#6F/:C!|_4!#6F/:@O2S:D!#6F2pO2Q:D!#6F2:@!#6F@!uP$O!|D$E!#6F-!s^$:E!#6FWTQ6m!#6F$83Q7`O4S:FQ!#5`'9F!#3O&S:G!#6''!yz$!#:N1zQ90Q7>!#5116gQ6sO4S:IO4S:J!#IrD!#fd%:K!{\$^O4S:L!#7};:;!{?%h!#X$3zO2S:MO2S:N!t798c!#X'4!|X/!$\I$S:O!|X8!#8b%9wO4S:PO4S:QO4fqQ:CfpQ2Bfr!#6]<uQ:9O3Q:5!#I|/jPS:RQ87!zK$S:SQ1!#IS460S:T!}Q$ufv!t{,:!#g2%:U!#63%V!#6\%!t|&S:X!#6`0fu!#6T2!s}+0!#6&%!s=&WO2S:YO2S:!%IO&!sr+6!#7T%:4!ss<v!%2Q$!s\2D!sP6uQ:4!t{'[!#7W'!v%%\Q2bQ:4g01kXS:]Q:3Q4EQ8C!#9D$!#zx~!#zx3!v}%^!#zxG:^!#zxS!yz%YQ9V!#zx1!#zn$!#zd%:_O3!u`E!uIK4E!$i$'!to=!tl$4E!t_,S:`O4O2O6!#]k&7O2S:aQ2bfuQ2cfuQ2d!$CX&!$Ev$y!$Ev-7mO!$xj/!$FX2{!s`/{!s`/5~!s`25}Q60Q61Q64Q65Q67Q68Q6:Q6;Q6=Q!$uW$!$uJ-!$@c$!$C~/F!$C~2F!#N:&!$r`'!{n$bO!$=82!s@%!$D35G!sY&c!x?%:c!sx&!$=8/!sK%!$yL5H!sd&d!uz%:d!$=E6!sK%!$D=2I!sa&e!$=H4I!sW2!$rG'!sW$f!s3$!$=K1!sC%!sS,K!sS&gQ!$@s-!$D@2J!$D@2J!$D@&!tA+!%ow2!s=,!$DJ5K!$DJ$:h!vk&h!$DJ6K!$DJ4!sd%L!sd&!%|h%:i!$A29!$DW5M!sa&j!$A57!$DZ5N!sW&kp!$A88!$D]/O!sS&l!vk,O!$D`4P!$D`2P!$D`&!sl%!s5'!vk2P!$Dj:Q!$Dj$:m!vk&m!$Dj6Q!$Dj4!sd%!$yA$S:n!vk&n!vk7R!$Dw7S!sa&o!vk5S!$Dz7T!sW&p!s3$!vk2T!$D}1U!sS&qQ!$E$0Wfl!$E$~!$E$~!$E$E!#<-&Q:aQ:\!#</$Q:[O3S:reQ:r!#Kj'S!s<$eQ40!sW$;g01lbS:sg01mJS:tg01n6S:uQ87O1Q:uQ:5O1O3O3S:vg01n^S:w!#@'&!#L,+vQ:[!#L,/{!#BI5!#D{1!#H@%Y!#KU%O4Q:HQ:JO4S:xQ2BQ!#A~:!#K[6@!#Kg04!s54!#L#7!sb+!#nW%S:yO1S:z!#K^-{!#Kq4!$q}4:!$q}&:!$q}$:~g01ofS;0Q:t!#n\5:!$r&0!$E`-!t?$!#LL9!$r=&;1O4S;!$r:0!vR%!w50!#GS6:X!#GK+:NQ:PO4!w+$!#LI2!#LL$nO1S;!$c`-;4!#FS3!#LQ0~O2S;!$r:2:CO2Q;!$r:3:!$r:A;!$r:';!$r:/!s^$;!$r:W5VQ6r!#LQ%\Q85O4S;7Q!#L-'9z!#I{8:OQ8f!#Iq&4EO2S;8O2S;9!#Iw%!#L|'pO2S;!tS1:KQ9HQ7`!#cu$!wU+6j!$5^$;;O4S;<O4S;!$raB!#N[%S;>Q:N!#M#$;?Q9vQ!#NM+!#La%{O2O2S;!$ra990!#L^@x!#L^$;A!#L^6!#O=&:!tX$B!yU$rQ;4fqQ2Bfs!#L[5!#3p&Q:sQ:tQ:uQ8b!#3a%Y!#3a$Q:X!#Lp-20RS;CQ:Y!#\T/1R!#of&R!{k%DO2S;!wR$FQ!#M9575S;GQ;8!&:Q$;HO2S;I!#\N1:!%w/$!#6F,;Gf0!t0%2Q!sU+!#Kq0;G!s^$!sJ$S;JO2Q:ZQ2bQ:WQ:]Q:V!#KZ%:UQ9VQ:_O3Q!#GI'!t81Q:Z!t9+J!#\T2!sE%;E!sE4;F!s5&3}g021ZS;KQ:Y!#\Y+;DO3S;LO3S;Mg022FS;NQ:YQ;D!tQ-;MQ;J!#7W/|!y6&!zD5!yz%!|/&F!#S{0!#Nt&wQ;8!v-%OO2S;P!#7z+;@Q;BO4S;Q!y?9!#\QW!s>'7zO1O1S;R!#783;!$ss4;T!#7K%;T!yW%UQ9jQ;K!#6h5;S!#7';!t:$2O3Q;DO4S;V!#\N;!#3^7;I!#38+;:Q;!$s]%!v;&!#7'2@Q!#6{0W!|s4!#6{/;UO2S;X!#6{1;4O2Q;X!#6{2;U!#6{AV!#6{'!$D7/!s^$;Y!#6{V6sQ6g!#6{%zQ8`O4S;ZQ!#6,':KQ55!#l,$;[!#6P'qO2S;!$D70;>Q9}Q85!#`2$!zW+79!#]3$;]O4S;^!#\NC!#8W%S;_Q;!$sn%;`!#8Z;!{Q+x!#6&+;A!#8e3a!{l%bO2S;c!#8l1!#7C%|!sI%d!td99H!#7C@y!#7C%e!$#u$;f!#W1$;g!#NO$;hO2S;iO2!#9h'!#9W$jO4S;kO4fsQ;WfrQ2Bft!#]/8;KQ;9Q;LO3Q;I!#lf,:RQ;P!{#$S;lQ!#6o2!#EW+2\Q;b!tc&m!s4$GQ;a!#7+%n!s?$!s$%S;o!#l]4;O!sa&pQ!#]/H;nO2S;q!s{'Q!s{+6!s{-H!s{&r!s{;Q;m!#]8'!sh/!#]85Q;pQ;r!u9'!$wQ+!v8%tQ9[Q;HO1!#X_';PO2S;u!s>$O!#n&3!s|,uQ;t!tP'sO3S;veQ;v!#8D'l!s<$e!#<<5;P!#<<$;I!#Hw%;wQ:w!ws'!#8A+wQ;!$g@0!#s?6!}G2!#4d%q!#>7%O4Q;\Q;!|9$xQ2BQ!yi;!#Hr]!s>-!#HX/;y!#7x4z!s95{!#83&{!#83$|Q!#HS:;z!$8L;!t:$2O3Q!#H8$}!#83/;!#H83!#3=7;o!#89,dQ;jO4!vJ$!#832!#H;'mO1S;~O1S<0!uG+2S<1!}d4!#8C0|O2S<2!#8C2WO2Q<2!#8C3|!#8CA}!#8C&<3!#8C/|O1Q<3!#8CWhQ6!%vi%9CQ8}O4S<!y\$!vY&>!#5@/;G!#6\,e!#6\2<5!#3M$<6!|5$7`!#HH,rO2S<7!w]1_Q:NQ8`!#Ph$!we+7^!$:3$<8O4S<9O4S<:!#8yB!#:U$S<;Q;d!#8y$<<Q;:Q!#:G+!#8'%}!~u$<=!sn99}!#8'@z!#8'$<>!#HH1S<?O2S<@O2!#;=';]O4S<A!yk$tQ<1fsQ2Bfu!#HNG;c!#38%q!#HN%;o!#8709|Q;iO2S<BQ!#87;fzQ<?!ud%CO2S<D!#7s0fy!#7gC<@!#7\'!sd+!#7\&;h!se<z!#7P'!s\/!#mb6yQ;h!#7O%<E!#7O+!uP$FQ2bQ;hQ:]Q;gQ1WQ8CQ;f!#I%'!#jtk!x,%G!&Du&<H!#jz;2e!#jr&!#jo/9!~?$IQ2bfyQ2cfyQ2d!%-?'EQ1Xf|!#j5$6!#^V%!#^\&!#jg0~!sX/~!sX%7o!sX1mp!%-M,!#j5,A!#j5+69O2Q7n!#bD3!%-B&!#iv,!%-B$YQ6<!#PL%!#b7/!%-B&!%-s-?!to%6?!#b&6!%-E27p!#au4D!sJ3qp+01E!#ah1E!#iB':!wu$!un%H!un5I!un,:eO!#e>&I!#Rk&!ux1I!ux5:f!ux%:f!ux7J!ux5:g!ux%:g!ux7K!uT2!uD%L!uD&!v&3L!sT2!u3%M!s<$!s0$!v42M!v4+!#i8'!s6&!v>%L!#lM4M!#lM+:j!v>+M!#lC8M!#lC4:!%8@%:k!#l66N!#l64:l!v>&l!v>7O!#l%7P!#k3%!v>3P!#k~7Q!s<$!s0$!v>2Q!#k{1R!s6+!v>%R!#kx4S!#kx+:o!v>+S!#kn8S!#kn4:p!v>&p!#ka6T!#ka4:q!v>&q!v>7U!#kT7V!#j^%!v>3V!#kQ7W!s<$!s0$!v>2W!#kN1X!s6+!#kK,[fp!#kK~!#kK~!#kKN<IQ<F!#:C&EO3S<JeQ<J!#IC&<B!s<$!#IC69|!#=1%i!#IC%<KQ:w!#=#&!t>+<KQ<E!#IC/!&%$&!#@Z4!#@8$!s2%!#II'!#Ns4!#;|,<5!u0$9VO2Q2\Q<6!#Nt,!#J$+<=Q<AO4S<L!#?i8!#IzB!#Zx1!#It-!s/1:yO1S<M!#I\,<!$xn/S<!'7L$<!'7L,!s@'Q!#J,%<QO2O3S<R!#J,0!#Zw,!sd$!#kZ,!%^V,<!$xl%S<S!sD&!$Hh-!th$!sD$TO4S<U!#[X;!#Fv7<D!#FH+<7Q<9!#W^$!vs&!#JK2@Q!#J;0V!#C}3!#J;/<RO2S<WO!#J;0<1O2Q<W!#J;2<R!#J;@!uP$!#J;$!#\R&wQ4y!s^%<X!#J;WkQ79!#J;%vQ9FO4S<YQ!#I=';_Q55Q85!#I],sO2S<Z!vu1;Q;@Q8}!#_9$!{N+83!#\:$<[O4S<\!#[UD!&3D%<]Q<=!$H#$!#Kl:!|E8z!#I@+<>!#L$3^!|`0;GQ<^!&d@$!|h1`!#[t3~O2O2S<_!u'9:N!#Jo@{!#Jo%`!#Jo3a!t?$!#M3&<!$td$<bO4fuQ<VftQ2Bfv!#JlG:M!#4a$<@!#Jl%<D!#Jl,;CQ<D!#l70FQ1JO1S<c!#l?%<c!|M%dO2S<eO2S<fQ!#K=3;G!w40{Q!u8%S<g!uL%<cO2S<hO2S<!$z=01Q2\Q<C!#[H$<!&1A$!#k-/f0!tP%2Q!s`+!#l_3<j!sJ&S<k!#Jg'<DO2S<lQ9[Q<C!#Zx3;GQ<l!t$+k!#lN5<lQ<e!sE4<f!s5&!#_r$<D!#lI+<dO3S<mO3S<nQ;NQ<DQ<d!#8d-nQ<k!#8d-p+01!#rc6!|s2!yT/<gO2S<o!#Px%O4Q<ZQ!|L'!y5;!#l2_!s/&!'I5'S<!$z[4<q!s95r!#8$&r!yT%s!#l<;!sd$!#l<8<!${1&<dO4S<t!#7b<!vP7<i!vE?!#7b2!u^$!#[#$!$l]-<v!|{4!#7j0sO2S<!$zk2<!{Z$!$zk3<s!#7jAt!#7j'!$zk/!s^$<!$zkW6pQ7^!#44$:HQ9zO4S<yQ!#7J'<;Q55Q8!#ZI-tO2S<!$zk0<]Q;dQ9F!#6s18\!$Je$<{O4S<!$zkD!#9C%S<}Q<_!#7j$!{N;!#7j7{!#7j,`!#7j3~!#7j3~!#7j5!#:M-!t:%!}<$O2O2S=!${e9;@!#7m@|!#7m$=1!#7m2=!s|$3O2!#;F'<[O4O4S=4O4fvQ<vfuQ2Bfw!#lZ;<oQ<mO3Q<i!$ZB0<i!#7[3@Q1IO1S=5O1S=6!#7c%=6!}5$=7O2S=8O2S=9Q1!$ZR8!#7i1|Q=2!vp,<cO2S=:!s3%=6O2S=;O2S=<!#7s5h!#7s$==!#7s29Sf0!t`%2Q!s`+!$Zq3==!sJ&S=>!#7s+iO2S=?Q9[Q<h!$Zq6=?!t$+>!$Zq5=?Q=8!sE4=9!s5&!$Np$<i!#7s+=7O3S=@O3S=AQ9`Q<iQ=7!#7s,=AQ=>!#7s2A!yV6!||2!yZ/=:O2S=B!#>#%O4Q<zQ!|U'!y8;!#7sW!#IN14Q=5!#7R,=C!#7e3=D!s95!#Gz$CQ=!$a=$=F!$Za;!sd$!#7x8!t:$2O3Q=7O4S=G!#7x<!vU7=<!vJ?!#7x2@Q!#7p/=H!|{4!#7p/=FO2S=I!#7p2vO2Q=I!#7p2=F!#7p@!uP$O4O2S=J!#7p-!s^$=J!#7pV7>Q83!#47$;:Q:KO4S=KQ!#7P'<]Q55Q8}!#7p,uO2S=L!vu1}Q<=Q9z!#6y18z!$6+$=MO4S=N!#7pD!#9I$S=OQ=!$}O%!{K;!#7p7|!#6>+=1!#7p2=P!#7p2=P!#7p6!xv$S=Q!#7s2AO2S=RO2S=!&VQ9;d!u4&T!#7y;}!#7y%U!#7y3VO2S=WO2!#;U'<!$~_$=XO4fwQ=HfvQ2Bfx!#7y89\Q=BQ=@O3Q=<!$5l/3PQ=<Q=3O2S=YQ!#7J31M!#7M8}Q=V!#7M0!#7J-Z!sD&S=[!#7O&S=\!#9=%!t#+=;!#6d%!tL%]!sX%^Q!sP8!#8d$S=_!sE$DQ1<Q=_!{I%!s1$Q=_O3eQ=^g024WQ=2Q=;!#66$!sk'!t:&<O2Q!t:'`Q7K!t'$]!#6a-`!sr&!s5&Y!s5&!%DL$!vK%3S=ag025k!v['!sd,aQ=_!#7G2!{;7!|S2!#7G/ZO2S=b!#=V%O4Q=LQ=NO4S=cQ2BQ!xa;!#7J<!#7V1!s5+!#Y?$!$ji4=d!s95e!#7-&e!#7-$fg0274!%Cr+!#XK-!sf$2O3Q:AQ5:O4S=g!#6p/=!$z8,=QQ!|?2!|-+=[!{V4!up$!#6p2!#Gp,9lO1S=hO1S=iO1S=jO!#70,k!|24!#700fO2S=l!#701=HO2Q=l!#703f!#70Ag!#70'm!#70/fO1Q=m!#70W`Q8\!#70%\Q;>O4S=nQ!#6h'<}!#3]5!}m2~!#3t/~!#3t%o!#3t3p!~:=q!sA%F!#8?,vO2S=!&A|0=OQ<_Q:K!#7H19C!$7H$=sO4S=tO4S=u!#8BA!#9s%S=v!y>$^!#<r$!sx&]!#8BD}!#8B,U!#8B3w!#8B3w!#8B6!}=$S=x!#8B2B!#3N$y!u19<=!u1&zQ55!#;D'=M!{/&xQ=kfwQ2Bfy!#7\87MQ=bQ=WO3Q=[!%Td@wQ!%TE$1w!}T%{O2S=|O!${p51wO2S=}!#7>+~!s|&!%TE3!sf$!sP,!#7;21X!sH$O2Q=~!#78&}O!%TE0!sG%S>0!%TE%!s6$!#6%&>0!t+$!#6g&!%TE$!tC+!%TE>={O3O3S>1!%TE+!s9$!t$+1Q=}!#7'2!$M=&!z0/=xQ!x'2=!$=701MQ=qQ!{v%O2!x22S>2!x59!#GTQ!s%;vO1S>!$C2'S>4!#7<3>5!s956!#7O%>!#NB$>7!%TA;!sd$2!%TA7!t:$2O3Q={O4S>8!#GW;!#407=}O2S>9!#3+&=rQ=t!#Cc$>2O4S>:fx!#7k3@Q!#7S/>;!|%4!#7S/>7O2S><!#7S2kO2Q><!#7S2>7!#7S@!uV$O4O2S>=!#7S-!s^$>=!#7SV85Q8z!#7S$<7Q;_O4S>>Q!#5|'=O!~q'!#6D'wO2S>?!v{1vQ=0Q;>!#5J19v!#4@&>@!#GZC!#9%&=y!#6;$!#8~:!#6;7!#8~,=o!#6;2>A!#6;2>A!#6;5!#8y-!#68+C!sB$!u$8<_!#XF4!#E^9!#cQ$!#:r,!s7%5oO2!#:r2>BO!#:r9Q!sA%O2!#:N'=!%53$>CO4fyQ>;fxQ2Bfz!#7L5>1Q=}f0O5!#3n-!{F$!{#4!~s:!~d;@Q9!#Bd'S>DO1S>E!~K3O1S>F!~M'F!~M%Gg027`S>Hg028LS>I!~<'!'@`'!%Hx$>JQ!''}$2U!~X&2!&ds%3S>KO4S>L!~S&!}e8!}h%iO1S>M!}m/N!ul$g0298S>Ofyg02:<S>PQ1Mp+01Ag02;;S>QQ3S!sW%RO1g02;[S>SQ!'[#,Q3!%H6'S>T!tg+U!wJ,S>V!~p1GO2S>!#u,2>;O2Q>!#u,3>G!~pBL!~p+!#u,/!s^$>XO3dg02<XS>YQ1!',D'fy!'&$%=R!#:J+>K!#:J$ZQ>TQ>SQ>T!#KP%5M!z2$>UQ1?Q4{Q1zg02=jS>[Q1?O2S>\Q1|Q!s4$g02>SS>]!|>6!#3[1>9!#3[&>?Q!~|'!{-&!tj%>;Q5OO3!{9$O5f0O4O2i2f1x!{8$f!#56%>VO2S>^g02?<Q1bfy!#\V$!'xL&f|!'xA-S>_Q3S!s='>ZfQQ2!'<I$eO1!wd$!sZ'!uh$2Dg02@OS>`Q>TO2S>ag02@nS>bQ>Z!t6%>Rg02B=S>c!uZ$Z!~d+!tU&XO2S>dO2S>eQ=RQ!sM4!#OS&RO2!$-r%Q>eg02B[S>fQ=RQ2U!w_$Q7K!sx,O6g02CfS>gQ11!#4%'O1Q>d!zy'DCS>h!#UC$1O6!sW$DdS>i!sk%3SQ5\O3O5O;g02ElS>jQ>^O1!s5$G5S>k!vi->_fQO5!$1M'!s{%!$<9$!u\&>Qg02HAS>lQ>_!|n%!+6y'2IJS>m!%=%$!|k+BQ!|f+O1S>nQ24fSg02J\S>og02K8S>p!sZ$!sT%!x<+}!x<1q!x<&}!}Q$LGS>rQ24O1fR!xF8}!~#%s!#T<%!sE%g02MKS>tQ!st$O2Q>sO3eQ2DQ>`Q>r!s^'1O2O:O7!+0F$Q>OfzQ>ng02NQS>u!tC$S>vO3!ui$OVS>wQ1bf!&Do&!u5'~!u51x!u5&~O1!ux$!u'8~!u'%y!u'0Q>tQ!se$O2Q>y!t~3!%|3$2Q>oO;!+%I$Q>Of{!wF,C!wF/Q>vO3!s<$g02PbS>z!t%%Q24!+%[$2QiS>!$?G%>QQ>TO1S>|!si'!xl%S7S>}Q1>Q>vO2S>~O1S?0f2Q3xO6!$|e&M!si+!tI&2g02SWS?1p+01EQ!sz-?0f3!sb,M!sb&E!sb,Q?0!y{&!vS$1!sH&F!sH,S?!t/%TeS?!'0%%Q?2!sN+!#7N$!w/&!+'e-L!#T^64Q1@Q!+/$$!#:s/?4O4O2S?5!w_${O1S?6Q2M!wQ$TQ>`Q!+?\&!tF&I!tn/7Q>Qf0!uD$2!'od%?4Q?7O2S?8!#=O%cg02UgS?9!sm0H!sm/:!v&$S?;!'bi+!sN,1X!vJ/S?<g02VNS?!'co-1f0!#6Q%!s4$Q11g02W3Q1E!'2L$O!'dX$`!sK%S?>Q?;!t20!sg-XO1S??O2S?@!s>/?0O1S?A!wW$WQS?B!tM'!s%/M!sp0!s19M!wm'D!tu%X7!u$+XZQ1M!u$&4!v]&!+-3$cS?CQ?:Q?@Q!tH_?C!uf$!uk%!tO$!s1$O2!zu,?g02Y>S?!}C$!t-+>QQ>Q!s~:>`!{#&!xz'!w+'E!~{$XQ5\O<S?FOBQ?0Q?A!sT&?!%h}%11!s=%O3eS?GOBQ1TQ1T!{z'T!sK+!s=$!sK$HO<f2O4Q?<Q!yl&X!z2$!}\0I!#:X$?IO2S?JQ!yE=?>!s[$XQ5\Q?7!sd+??O2!w2fI!st%!w2+I!w20Q?FOBO<f4O4Q?J!uD$!#:B,JO2S?K!#:E+JQ>|O2S?L!{p&MO2Q1[Q!sI1!$Ij$TO2O2S?Ng02YcS?OQ?KQ?M!sQ3!t~-WO1S?PO2S?Q!sd$g02ZLS?R!s_$KQ2Dp-0Q?!'Gc$!s1%Q?KO3eO3!vyA?LQ?Q!vffJ!u%%!vf+JO2Q>|Q?PQ!zhN?EQ>TQ1W!ys'WO2O<S?S!z3+?HO<O6f8O4Q!vZ$[2S?TQ!#8Z$U!z$'0O2S?VQ2dp!$N3,!wz'MO2S?W!';K-p!$LG$!$PM,!$HD&!$U6/!sM,!ss,OO2S?X!ss3Q!#M{$?Y!sv3mp!$M+$!$Rd2QQ!%@c1!sh%O2Q?YO!$L42!sB%!%@V5R!tE&ZO2S?[Q1YQ?Z!uM0!$LD%!sN%!%@Y5S!sg&\!#8w%\!$LQ6!sK%!$S%2T!sa&]!$LT4T!sW2!%8R'!sW$^!s3$!$LW1!sC'_!sV,V!s9&!y_$!vg%X!vg5Y!vg3Y!s]&aO!$P&&!s8'!%DO4Y!vw;!vd%S?!%DO%?!%DO7Z!vt;[!sd&!%DO%?!%DO7[!vt8\!sa&!%DO5\!vt8]!sW&f!s3$!vt2!sC'g!sV,^!s9&h!vt,\!$W'4]Q!%DR1]!$VK%!tD,!$W56]!$W54!tD+wO2S?i!vn&i!$WB6^!$WB4!sd%_!sd&j!vn&j!vn7_!$WO7`!sa&k!vn5`!$WR7a!sW&l!s3$!vn2!sC'm!sV,b!s9&n!vn,b!$W[4cQ!%DU1c!$V{%!sl&c!$We8c!$We4!sV%d!%B-$?!&MB%?o!$Wr6d!$Wr4!sd%e!sd&p!vn&p!vn7e!$X#7f!sa&q!vn5f!$X&7g!sW&!sd$g!vn2!sC's!sV,h!s9&tQ!#95%!$gZ1!'=~Cg02[WS?u!%VIUh!$h0,^!%S~,!s[@p!+-Q/O7S?v!'>U'!tTXc!s+-eQ3lO3S?wQ<GO3S?x!tp,2LO2S?y!tsI!sX$?4O2S?zQ3iQ?w!t~+!'@GC?{!v/$\Q1EQ3zQ!+c',0!#@`$|!#KV-f!'Wr%?!'NW$!#KJ/}!#<^/!t&$~!$]Y$!|F$BO!$]\~!$]\~!$]\1i2g4cst!++t$gi2h3HB!$nD$hi2i4dHa!s4%ii2j4dHl!s4%j!ve,?:Q>|!v[2:O2S@0O2eQ>}Q1>g02\;S@1Q23O1O2S@2g02];S@3!+^i$@4O6!sw&?;!so%@0O2S@5eQ?3Q@5O1S@6eQ@6g02^BS@7Q?7Q?!wT$Ig02_NS@8Q4J!xj$XO2S@9!s4'WO2S@:Q2A!z,%!s-'?5O5S@;f4f3g02`QS@<!#Jj&7Q?IO3Q1[!~y'M!t;%O2S@=!#J;+!#ep$@>Q1[Q2i!s+'!u:$@=!u:%?8O2S@?O2S@@O2S@AO2f2Q@<Q@>Q@AQ>c!t,,!z=$1MQ?!%Yk%@B!t8,MQ!#?2%S@CO2S@DQ!#^4%!#G+%!&+m%S@E!{k$_S@F!u<%f!#^e$`lS@GQ11Q@DQ@Bg02aHS@H!t'&!t$$3O4O6Q@<Q2iQ@@Q>o!s2'?Q>of0!#{J$O4g02akS@!#KY%?7Q@=Q@;O4eO7g02bmS@J!w^-!sA$g02d3S@K!#k6'!#KP'!#Tl'@LQ>v!s;%@;!+\e4!sr$O2!#[}/@Mf0fSQ3x!#Z{,!t,%>PQ@L!#Zo%Q2LQ@M!tR$eBS@N!tR&D!tR&K!tR/O!tR&KQ@!#cA&LQ1oO2S@P!t_,49O1S@Q!tX/Rf1fX!#X>>M!sm&S!|4%!t&'!tJ-!#WY+@T!#X^+@S!#4/$012c!#Q]&MQ@O!zH&U!#X94K!#X92@V!#Mr@@U!sc/?!zg$W!#S^$!#N/`Q@OQ@W!#NteK!ti%!#Nt'K!#R\4!#Uj%!#UP,?HO<f5O4Q@V!#U6+!w++X!xM,XO2S@!s'$Y!#U6I@T!sd+!vM%Z!u[fL!sw%!u[+L!u[5S@[O<f7O4Q@Y!#U<%?W!xk%!yz%>|O2S@\!xf&]O2!sI5!#3&$^!#U2&@_Q?OQ?WQ@]!sO2?PO2S@`!yw%?RQ?WQ?W!#Tp&!#qj$!s1%Q?W!#TpE@\Q@`!vEf!tl&!vE+MO2S@a!#Ts&!#T23;O4Q@_Q?UQ!#Sr'!#R9%1!#R}&PO2Q2eQ?[!#=}'00!#S]6!#Qp%@b!sa,RO2!#S]2!#Pr%@c!#S]0S@d!#H9%!#QQ&!#Ow,TQ!#Ow'?]O2Q@c!#G}3!#QV&!#O],?^O2S@eQ1YQ?!#M9$!#Gs1!#QW$!#OS/?`!#=4%`!#Gf6!#Qu$!#OF2!,#^,!#Gc/W!sT2!uv%!#:B&f!s3$!#Gc1!sC'gQ11Q?!%&S,[!v35\!v3-!%&S+!#P{%@h!v@4\!v@6!%&V%?!%&V7]!v=6h!v=&h!v=7^!v=8!,#R$S@i!v@5_!v@8`!sW&j!s3$!v@2!sC'k!sV,a!s9&!%lD,_!#R]4`!vM'wQ?k!vM+`!#RS8`!#RS4?l!vJ&l!#RF6a!#RF4?!%kx%?!%kx7b!#R97c!s<%!vG4c!#R67d!#Q^$@!ui$d!vG2!sC'n!sV,e!s9&o!vG,e!#R64f!vG'xQ?q!vG+f!#R+8f!#R+4?!'8_%?r!#Qw6g!#Qw4?t!vG&t!vG7h!#Qj7i!s<%!vG4i!#Qg7j!#Q7$@p!s3$!vG2!sC'q!sV,k!s9&rQ11p-0Q!#7,%!%:I2Z!'hmC!+ZmHgO3!+XR0@s!#P}Ag00]6S@t!sB7f4O6S@u!#QHMjQ3lO3Q<G!tV&!#Q^'!#S=$!'{k$@v!#PmK!s+$=i2k4__p!#rq$k!ve-E!#Pa%ZO2f0O2S@wQ1\f!,6r%Q1Mf!$$o$!#6T%!sQ$oO2S@x!#Py2!+Wo$!s+$kf0!sf+p+02!sZ%!si'p+020!ys'+020!sI$p+01GO!+U9$!#QV~!#QV~!#QV'!s+$g!s+$!+ZX$i!s+$!#Q7,@P!#H%$@OO!#Go'O!s9&PO2O2eQ@2Q!#Pr,!sZ&QQ>lQ@RO1O1S@y!sg-@U!s_'!#J~1DQ>PQ@O!#J~&@PQ@RO4Q!#Jy'EQ@T!#Jg%L!#Jg/mO2S@z!#Jg'p+01F!#L@0{f2fZ!#JfA!sl$|!#Jf-M!#Jf-}!uu,}!#Jf,|!#Jf7T!#Jf%~!#Jf-@X!#J\,A0!#C^A~!sY$Z!#JOhTQ@ZQ@[!#ID96O4QA0!#ID,!ub'X!v<,XO2SA1O2SA2!#IDJ}!#Fr+?O2SA3!#E}l@a!#I:3A4O<f8O4QA2!#wP2NO2SA5!wL%!s6$!#IG$A6!wQ&7O2Q1[Q!sI11WO2SA8!#IG&A9Q?OQA5QA7!sO2?PO2SA:!#IG'A5QA5!#IG%A!%vi$!s1%QA5!#IGEA6QA:!vHfN!tl%!#IG'!u{$;!#IG;<O4QA9!#IG/!#sr%!ve+Q!#Hd-?\!#HW0!#IO5S!sf2S!sf%@e!s^1mp!#HV,!#F#,UQ!#F#+_O2Q?^!#?,3U!#Er5`O2SA<Q1YQ?`!#Eu6V!#Eu4!#=T$!#HF$SA=!u&%A=!#?=6!#Hk2@g!#?34X!sJ2?bp+01Y!sL+?a!s<$cQ!#q,-!ut3]!ut-gO2Q?f!#pq6!ut4!&68%?h!uq7^!uq;!#H:%A>!uq&>Q!#pd8!uq1!#pW8!sJ1!#pJ:!t=$?!{;$!tP$b!s9&@!v3,`!#H[4aQ!#H[+mO2Q?l!v34a!#HQ5n!v3&n!#HQ6b!#HQ4!ta%!#Gc$SA!$?2%AA!v37!#H02@n!v35d!sJ3op+01e!v32!#H4%AB!v3,f!s9&C!v3,f!#HG4gQ!#HG+sO2Q?r!v34g!#H=5t!v3&t!#H=6h!#H=4!ta%!#GO$SA!,,A%AD!v37!#Gt2@!#s%5j!sJ3!u{$k!v32!#Gx%AE!v3,l!s9&FQ!#5k%!#rt<!#q&f!#FJ$mO2SAGO3SAH!#q5$AI!#pJ/!szA!#qb$AH!&J?C!#G-$!t@$!#pU,0!tN&!&CG%AK!s;&XO2SAL!#?E'A!%VP$SAMQAJ!wZ&12<f!#F4$O!'FY$!#F/~!#F/~!#F/Nz!#Et%!#fx0!s9$z!#F/:z!#F/&!&8^$!sd,@~!s\'!#F+1EQ>PQ@T!#F+'zQ@{!#F+-FQ@}!#F+%MQ@;Q@^!,Q8'p+01H!#Ew/ANf3f\!#Ew8A8Q>QQ3UO1SAOO2!#@R+!#Er'AP!xs,P!#Er+A8!#Er7}!#Er$AQ!#Er-A1!#Er-R!#@1AQ!sY$3!#Erh}QA3QA4!#Er97O4QAR!#Er+APO2SAS!s4&!#C3'X!#C'$T!#ErIAP!#CE+!$>Hh!#BM%A;!$>>59O4QAT!#h$&X!w9%p+01!#M^$SA!#n,$SAVO2!sI51WO!$>1'AWQ?OQ?XQAV!sL2!#E\$X!#g}+XQ?X!#g}&!$Yo$!s1%Q?X!#E\FUQAX!v5f!|9$O!#E\+O!$=o+!#EY3=O4QAW!#EY%@bQ@d!#E'5!#DW%1!#E'&!vV$YQ2eQA<!#91$!#97&mp!#DP,!#B8,VQ!$851!#D@$O2Q?`!#<$3V!#BB4!#DO$YQA=!#BB6W!#BB4@f!#3Q%f!#;s6!#D\3a!#;s4Y!sJ3cp+01Z!#;s1!$9;%11Q?dQ!#>p']!ux5^!ux3!$7p%AZO2Q?!#g%4^!u{6>!u{&>!u{7_!u{6!$6p%@!$6p7!#Df2A?!u{5a!sJ3@p+01b!u{2b!u{+!#CL'!uQ$[!v0,a!#E/4bQ!$:C1!#DD$O2Q?!%pZ4b!#E94!#DS$YQAA!#E96c!#E94@m!v,&m!v,7!#D`2AB!v,5e!sJ3!|~$f!v,2!#Dq$!v,,g!#E%%\!v,,g!#E%4hQ!$9Z1!#D>$O2Q?t!v,4h!#E34!#DM$YQAD!#E36i!#E34@!$96%@!$967!#DZ2AE!v,5k!sJ3Fp+01l!v,2!#Dk$!v,,!&Xb$SA]Q!#52%!#D{~!#Dh%^!&ef&GO2SA_O3SA`!#D{T^!#D{V@E!tD&aQ!#Dg&AMQ@EO!#D\12!#D\~!#D\~!#D\U^QAOO2Q!#`n1|O2Q@^O!#D\9^!#D\%AN!#D\&!sd&AQ!s\'!#D\1FQ>PQ@}!#D\'^QANO4Q!$c<$N!$b81<!$b8$ASQ!$bX$O!sF2=!$bX4O!#D=+!$bX9P!#D_-bO2Q!$bS'Ab!sI+!}3$3O1Q?5Q!$a_@S!su/c!$a_7AcO2SAd!#EY4!sh%R!sh/e!#Ek%f!$0G4R!td$!#Eu-g!#@JAf!sc/!#bZ$h!#F&gAeQAh!#ALeR!ti%!#AL'R!$0GK2O4QAg!#G5,c!vL&!#G2&S!#O~%iO2SAj!#G5Jc!sd+!#G5iS!st%!uX+S!$^W;Aj!#G?%AY!xe%p+01!#Nn$SAk!x`&lO2!sI5!#=o$m!#GB'nQ?OQAYQAl!sO2!#GB$o!#ex+YQAY!#ex&!&Ll$!s1%QAY!#GBFkQAo!vBfT!tl%!vB+T!#GB=BO4QAn!#eu/!$+n&!#G0&WO!#eu-b!#<2&!#;F&!#Gp3Y!sf2Y!sf0d!sf3mp!$WN,!#D{,[Q!#D{1!$,J$O2!sj$!#>j1[!#Dx4@!#c9%@!#c97\!#Dx4!$,T$EQ?!#Gu7]!#DT2Z!#>j4!$,G2A>p+01_!sL+@iQ11Q@jQ!$T6-!un3c!un3!$Zw&QA[O!$T+5!un3!$&j'!{+$!&+x%Ap!u{7d!u{5!$&x'!sd$!&,,%A!&,,7e!ud2!#DG'!xl$!$T%5!sT0!#De'!&3]%!$S~5!#H>/!x4%SArQ!#c:-!#H>2!#c:'w!sm,!#H>$A\!#cD6!#H>2!t:+wO2SA!+:|%As!#HK6h!#HK4!#cQ'!sd$!$+u%A!$+u7i!#H41!t|%j!#G|%!#c[5!sT0!t7%!&5T$p!#ce8!#Hl/l!s6+!vX%l!#Hi4mQ!#Hi1!&w}&QA]!vX4m!#Hi4!t7%n!#Fv%u!vX&u!#Hv6n!#Hv4!sd%!$[i$SAv!vX&v!vX7o!#H_1!t|$20!#HO%!vX2!s>'!$0O021!s<$!#cF$!vX0!s@&!sP,2!s6+?{Q!$Ua%27p!$C6$pB!#FJ~!#FJ~!#FJPAe!$UB3AeO2SAw!#FE4Af!sM%A!{j$xeQ?3QAxO1SAyeQAyQ@7QAc!$P;%SQ!$T:$Q!$T5'AcQAi!$T51!sU$O2SAz!#?q+!$T5$A{Q!$T54Az!tO&dO2SA|O2SA}O2SA~!$T5&A{QA~!$T5+A!#6B%1MQA!-%_$SB0!t8+@CO2SB1!$T&+@F!ts%f2O6Q!$Sg$B1QB0Q!$Sb$S!{r$!$Sb0A}!$Sb+A|!$Sb/Q!$S]$S!sz$z!$S]&Q@J!vC1O4!vA$[!}e,T!#@<+XO2SB2O3SB!vV-AmQAmO3SB4!v;&2iO2SB5O2SB6O!-BU$[Q!sD%!w0'!sv&~O2SB7QB7O3SB8Q!sZ%9O2SB:!s]&!sW2mO2SB;QB;O3SB<!sG520O2SB=QB=O3SB>!sx&?O2SB@!tf&AO!wa$B3QB!vt+2!sd%!%74$TO1!u{%B4QB5!#KG%A!tH$B!vy&2iQ>oQ>oO4SBC!v{%<QB:QBA!s^'9Q!sS%!uL$!sj&B7O2Q!sV-@Q2i!s/$<QB?!sJ';!tm&>!s^-=!s^,>o!$Xx'fOSBD!v6&!-4O/!s:%Am!-4h4AmQB7!s=5B;QB=O!-4q+Q1dg02gRSBEg02hVSBFQ@9Q!$]|4!sq%BEQBFQ@:!$^P&!xD$G!sR?!sO&!vr$H!s4&!x%%I!s]7gQBEO!-6]&BJO3SBKeQBKg02iZSBL!uv6U!y%&!$vH%BM!ul6M!sJ,!-869!sD&!-89$!s3%!-8<2B!#jT$!s'$!sK+!#O|+B!$[>&UQ@;QBJf1f0f]Q3xO<Q1yQ!sd&!#Sh%NQ>PQB!$8L&O3g02jeSBP!#qE%!#hW%!%8p'V!t6,O1SBQQ>vf]O6!-9X$!sR&!sZ&!sC$!xI$!s8%P!sl,W!sl/!#U1$1!zL%?f!wY$R!|r$?f0!sb&Q!sb,X!sb4O3!%\E+!$_D'YO2SBS!%\R0W!%JC&!#6^$BTO2SBUO2SBVQ!%\$%=Q1?O1SBWQ3vQBWg02koSBXQ1bf2f0Q3UO4SBY!yU$?Q>O!s;$>SQ3UQ2`Q1CQ:uQ5!&A/$2SBZO3O2!yk$!sz$[!,Jl/0!sk-!uT%!uW&!${@%B\!u_/g02lo!$g~$B]O3SB^O2SB_O!%]q0!%^@'!u6'Q!u1&!v90ZO2SB`Q!up%a!uJ$!tZ/Ba!uH2!#WI$O2!uD$!u<4!tS4!%Fh-Y!t4$O2!te4!vaA!$jp$O2SBb!tCG3VQ1>O1SBcQB]QBc!ux8!te%B\O2SBd!uk5df0!t9=i2l1l!t>$l!t>$vQ3wQ3v!t6/f!x>0BdQ!wm%e!u4Ag02moSBf!u'$!sb$1!xz0!%%o%Bg!~=/hO1SBiO2!sU%!uN&gO2SBjO2!ux$]QBfQ1<!s|%!#D/$SBk!sV$O1!s,'BiQB!+9E&Bk!#DU%!sB%O2Q@G!s>$jQBig02nLSBlQBhQBg!#?A%!s2%Bg!#:m%!t}+MQ!~</SBmO2QBh!#>}%Y!sC/3O4SBn!#;U&!sr$!#9r%!uB$oO4O6O3O4O8Q2DQ!xJ$O2O8!~x%!ur%Bi!w,&p!s6&j!s6$O3g02oWQ1?QB^Q1?!wn&!wf$f0O2!wp,3!w40!%+d%Bq!#5;0r!s{%2O3i2m1o!x$$m!tb$WQB_O2QBef0O!,z3$Z!z-&!tZ$3UO4g0303!s8&g!$$Y/T!$$Y/BsQ3S!s@-3UQBjf;!v1$!%Iq0!sI'O2SBtO!%It2!sn$O2QBt!%It+3U!sM%!s1$Q>r!sj-1O3e!xZ'!x~$Bl!wR$h!xU'g!s5&Bo!wp'!xg%n!we+<O6QBbg031E!}o%!%zQ3B!t_$!~g$SBu!%Qi%!~y&6!}c61QBu!}X2!s9$!~l;!sL%BpO2SB!,93&!sy5V!sy5V!sy<!sn%!%l/&!%Vw$BS!%Xc+BTO3SBwO3SBxQ>fQBSQ2U!s<$!uH'g032Q!tI&x!x=$ZO5SByQ!tq/!s5$QBW!%lV/\!%d<<!%bF0=r!%bF,p+01EO2SBz!s;2KO!,pS3}!,oS&B{!sP/OO2SB|!t43!sE+B!s\+}Q>9!sz3z!sD+~!%d]+p!$h_$SC!&=x9!sK+C!sd'C!{N%!%e?,!$,z$C!u;4|!sY+3!t=/MO2SC4!t7<@!s\&!s8,G!v>5xO!,w+'C!&@F$!%hq@!sr+D!tb+6!u=&B`O2!%i-$!sK+NO2SC7!sj<A!sj+8!v%/!%iV7p+01W!%ge2W!%ge$!%ic1C9O2!%ic0C9!%ic5!v$2y!t[+:O!%i{5[!wb%;!v5>!sS,!#`u$!%j8NX!uQ3!+\K$SC<!%j;2C=!uT,!%j;1!sA%!uQ5{!uQ+>!wd/LO2SC?!uA8f~!sY+@!sW,FO2SC!&?h'IQ>?!sJ&B!#Re&SC!#n}$Q>Np+01QQ2Bf2!%jtS!s5$9e!%Vj2!%Vt,CD!%ji%CDO2O3SCEQ>Hg033`Q!%jK$BTO4SCF!%j5%!td'!%j82@Q!%j0/CG!u''QB^!%i4,CHQ!%i4-C!y{$!&=]2>NO2QC!&=]3CE!%i4@C!,zJ'C!&=]/!s^$CJO3dQ!%i/02!#7J&`QBwO3!#6n$!#><%4{Q!%hY,Q!%hT7!s+/CBQCA!zf%C?QC@O4Q!#4n'C1Q>9QC>!#590QO2SCK!sk1!~_+SO2QB{O4Q!~R+!~7'p!%U}%!|j%!#3lC!#8$&C;!#3W$!#7Q'B}!#3/G!|\-C<!~}4L!~}4L!~}6!#8'-!~8,\!|n/!u'1C!~PQY!~P3Y!%ub7CM!~M=M!ty&C3O4QC4Q!#7h$O4p+01S!%mZ&NQ5O!%cd$R!%m],!#sq%!%mX$CHO2SCNf0Q>jQCNO1O;Q!%iw$2QB\!#CQ/U!#CQ/COf<!%j7,QB!%NZ%1MQ!#O;$>lQC!+eN$!$?H&Q!%j%$3QBrQ26fHQ>oQ!%i`$3QBq!t:0V!t:1P!#De+VO1Q>rQ26O1f=!#Dg:V!~2%Q!#Dg3!sp$O2QCQ!%g]0!s\+!%i`3!t|$>u!t?$SCRO3O2Q!%iV$4!#Gw%!$z}%CS!u80W!u81T!u8,WO1Q26f>!u3;W!u3%U!u35T!u3&U!u36W!w1&!%im04!#Iq%CS!#VO/CRO3!s:$z!s{%Q26O3O4Q>{!uJ&!%NP%CVQA!$+l'!xC$}Q1>QCRO2SCWO1SCX!%i]2QC!#Y4-2Q?!#MM&!$>F%CY!sy/CX!%ia2QCY!sf,QCX!yT&!#N@/_QB!#\$$!s6+!t%%Z!#NR,C[!#NM%_!#NM1!$-Z+C[QCZ!$-P33U!$-P1!t3&!$\4%C!#WX,SC]!$-[7C]O2SC^!$-[6!ss&!$]<%C_!ss/`!ue$SCa!$-f0QC_!$-d$!v'+SCb!$#l@Ca!sa,??O2SCc!sK/CXO1SCd!$-rdC`QCc!skd_QC_!#Rt%C_!$-l5CXQCd!sG'd!{}&1!s=%O3eSCe!$/-4Cb!$/-+C]O!$/-+QC!%\'&SCf!$/%IC]!s_&!$/#eQC\QC\!uD'\!$-y;Cf!$n$-!yM&!$EG%CgO2SCh!y8&CgQAOO2SCi!y3&jO2Q1[Q!sG/4G!#7+'SCkQ?OQChQCj!sJ0!tx-4GO1SClO2SCm!$/@'ChQCh!$/@%ChO!$/@&!s=$!$/@ECiQCm!v[dgQC!#Y8&!u|%nQAOQCl!%fJQ3!&}@$!sn$4GO2O<SCo!%fJ6CkQ?TQ!#5B$p!yf'!}\$q!$/Q%!$%c&!$/Q&f!$/Q-Ar!$09C!$%K%Cr!si,hO!%9Y3j!sL&s!sv1SCt!#~M%!-x-%!$,\-jQ!$,\1!sk%O2QCs!#~M3!sB%!$,\5!/1%%C!#~M%C!-tK0!#~M%!-w&%!$,\4!-v^$SC!#~M%C!#~M7!sK%!$,\2!-v8&!$&#2m!sT2!$$D'!t7$!$$+$!$&&1!sC'x!sV,!-v&%CyQ!$&0&21!va422!va22!#By&zO2!$#D+!s8${!vq3!s@&!vq52!-tK$SC|!vq&|!vq6!sK&!vq524!sd&!$DE%C}!vq6!sK&!vq225!vq9!s>'!vq126!t7&~!s3$!$&C1!sC&D0!sV,!%R&$SD1!vq,5!$1U326Q!$1U026!$1U&!tD+!%:]5!s=&!$1_427!$0y$D!sh$YQD2!$1_5!sK&!$1_428!sd&3!vk%D3!vk78!$1_629!$1_8!s>'!$1_02:!t7&4!s3$!vk2!sC'5!sV,!&O%%D6!vk,;!$1h32<Q!$1h02<!$1h&!sl%!s5'!vk2<!$1r92=!$14$D7!vk&7!$1r5!sK&!$1r42>!sd&8!vk&8!vk7>!$1r7?!$1r9?!$1r7!-vb$SD9!s3$!vk2!sC':!sV,!-vn%D;Q!#8o%!%f+RQ!%d\mA^!%d\$D<QA_O3SD=Q3iQ!%dQI!%dF$D<!%dFLD>!s^$|!#FQ1f1!~j+2SD?!#>`$!#FB,D?!x$,!%d4%D@!$5Q$Fp!#^S$!t5$!$5Q~!$5Q~!$5QMC`!$Tu$!#IX-`O2SDA!%cm'QB]O2SDBg034L!#z`$DC!$5f'Ca!sb%DAO2SDDeQ?3QDDO1SDEeQDEQ@7QC]QCXp+01bQ@8Q@:Q!$'n4!%c@$DF!$6+0C]QC\!$6+1!ss$O2SDG!#L&+~O2O3SDHQ!$6+4DG!tm%C^O2SDIO2SDJO2SDK!$6+&DHQDK!$6++C]!#D~%MQC\!$[;$DL!t8,MQ1W!s<&MO2SDN!%c;44G!#M2%_SDO!u9%!$6J,DNQDL!#N|%b!ss&!$6J-DJ!$6J+DI!$6J6bQC]QDGQDF!$6J'!w#-DF!$vJ&f;!#Fz%!#ND+DPQCRp+01cQD!{O$cQ25f0fO!#P,7p+01d!%=,&!s6+!#;M$Q!s|/!/;1&MQDR!&4\++01d!|u%!#P60DP!x/&S!#Oq2g!#Oq2D!$tEADS!sa,??O2SDUQ!#OafDPQDU!#IEhCn!#OY9!#O?24O4QDT!#O?+D!/?#,MQDQ!#O?&DV!#O?IDR!s_&!#O?fDQQD!&M%$1QDQ!#O?76O4QDV!#O?5!$N'%D!s'$!$vz%QDW!#O?$DY!xY&ZO2Q1[Q!sG/!#O?-D[Q?OQDXQDZ!sJ0ClO2SD\!#O/'DXQD!$we&D!$we+!s=$!#O/EDYQD\!vKdWQD!&5c&!ul%]!#O/%!#NF4:O4QD[QCpQCqQCrQCt!#M]5!#M7%D^!vv%!s9$!#M]-Cv!#MP1D_!#MP%!#L&&!#MP,lQ!#MP1!#Kh$O2!sm$!#MP1!#L+&!#MP3!/Dj%D`O2SDaQ1YQD!%>47!#L?&!#I`,Cw!{@%Cw!#MF6n!#IS6!#L@&Db!#MI4o!#IV7!%sC%Dc!s3$!#A|1!sC%!sS,!%vO%D!$xL+!#L5&De!#MI/4!vZ2!#KQ%O2QC}!vZ,SDf!#Eb%!#L=%Dg!#M?5!#K^$SD!$Ze%D!$Ze0SDi!#Eh%!sN'j!vc1~!vc&~!vc0SDk!#Ea%!#L2&l!#M>2!#L8&m!vi-SDn!#Ej%!sD'o!vo38!s?&p!s3$!s_,q!s}&!sF'r!sY,9!s9&s!vu,7!#MJ48Q!#MJ18!#MJ&D3!#IS38!#M@:!#K_$SD!%<L%Dt!#M@69!#M@4D4!vf%D4!#IF6:!#M37!#L,&u!#II4;!#M67<!sW&v!s3$!zK2!sC%!sS,=!sS&w!vT,=!#M34>Q!#M31>!#M3&D8!vT4>!#M%:!#KH$SDx!vT&x!#M%6?!#M%4D9!vT&9!vT7@!#Lt7!#Kn&y!vT5A!#Lw7!/CF%D!sz$B!vT2!/C>%!sS+!/Bx$SD!&/O$!$z/sA^!#Ka/!sSA!#Lc$!&3V,!$y`J@EQ!$yc$!#L#$|!#AT'D|!#EK%}!&1g$!$yj-H!$yj~!$yj~!$yjS!#F0$>|O2QD!%<h+DPQAO!#EF$cO2O2eQDBQ!#Kg,!s^+QQ>lQ2!/o/$D~!sk-DS!sc,!#sg-;Q>PQDP!#sZ%!sl%25O4Q@KQ1bf<QDR!#Gv%dQDF!&'j8c!&'j1E0f1fI!&'j0f<!t7$R!#tk&2LQE0!#I='=!#@x%!#H?+E1!tE&eQDF!uV&f!%eK$E2Q@Rf2fI!#rO:p!$g>$!sR$3!#IS1!/bz%E4!t:/5!w/+E5!#ro+E3O!#IQ5E1!#IQ$E6!#IQ1DW!#IQ2E7!#Bg@E6!sa,??O2SE8!#IQgE1QE8!#CghD]!#IQI6O4QE7!#IQ+!vr+X!vS$!#9p$SE9O2SE:!#ITIE5!sb&!v;%;!v6d4QE4!#F2%E4!&'15E<!%`u%E:!#IZ5!+A\%E=O2SE>!x}'=!#IZ$E?!xb&@O2Q1[Q!sG/!#IZ-EAQ?OQE>QE@!sJ0ClO2SEB!#IZ'E>QE>!#IZ%E>O!#IZ&!s=$!#IZEE?QEB!vNd=QE=!vN'!ul$C!#IZ;<O4QEA!#IZ%D^QD_!#IZ5!#H8%1!#IW&l!#IW/w!#IW0!#IT%!#H'&!#IT,nQ!#Ex'CxO2!s`$!#IJ1!#H0&!#Eh,CyO2SEDQ1YQCy!#E^/!#I=%!#H3&!#EX,D!%%x%Dc!#>B6!#H1%!#ER1!#_~+!#>?01!sT2C!s<$!u/,Cz!s<$|Q!#kC-!uq2!#kC+WQD0O2QC~!#k/6!uq3D1O!#A2$1!un6!#G5%!un1!%;y%D!%;y6!#G,%!un39!un:9!sT2!#@Z$:!|[&Ep!#jm8!sC$F!sV,;!s9&G!v=,9!#H64:!v='wQD5O2QD4!v=4:!#H+4D6!v=&6!#Gw6;!#Gw5!#ud%D!#ud6!#Fk&!#Gw1!#Fq$!v=5=!#Gt7>!s<$!s0$!v:2!s@%SEH!sS,?!s9&I!v:,?!#Gt4!/cU,D:O2QD9!v:4@!#Gj4D;!v:&;!#G]6A!#G]5z!v:&z!v:7!/bi72!/bi92!/bi72!/bi'2!->|1!s@&SEJ!sS,!/bi%EKQ!&%m`!&%5CQ!&$mO!&$s&!&$n$lO3QA_!&$x$!&$bS!s+$!&$Z,!&$I2!&$L%!}R&2!#:+$!&$GOK!&$G/!s;&!%ag%E!/h@'+02J!sT$p+01a!&$R~!&$R~!&$RTE2!#E9$E1O!#Dt'1!#n/$E2!#H{8QE2Q@y!sZ-E6!sR'!#GY-=Q>PQE1!#GY&E2!&$B,f>QE5!#GI%f!#GI/mO2SEM!&$?/`!#Hm0Nf3!#GcC!sl$O!#Gc'E=!#GV-!#K_+E!%aI,EO!#GV75!#GV%!%aI/E9!#GN-!%aIAEQ!sY$;!#GCh5QE;QE<!#FF97O4QE!%aI,EPO2SE!%aI+QE!%wa&SE!%aGJEP!s_&!#htf!#Bs$EC!#hl59O4QET!#F85!$3i%EUO2SEV!wI'U!#F8%W!wL&!wV$[Q!sG/!#F8/YQ?OQEVQEX!sJ0!#F8$Z!#F8+VQEV!#F8&VO!#F8'VQEV!#F8FWQE!&MqbQEUQEU!#F8&UO2!#F5;=O4QEY!#F5%!#E{$!0+}-!s6$!#E{$Da!#6+'00!$7n6m!s^2m!s^%ED!s^1m!#Eu-!#FS,oQ!#C`+bO2QCy!#FS3o!#C`5!&rX%D!&rX6!#Ew'!#C`-!&rK%D!&rK6!#Ez4z!#='42!sJ3|p+023!#<y1!$4l%11QC!0+1%p!#Er,!#FP,7!un-mO2QD1!#?}37!un6pO2SE!uK$D!%@e6!#Ez'!uq/s!uq&s!uq7!#E}2EF!uq5:!sJ3Gp+02;!uq2;!uq+!#dH'!}4$!%^U+!#E['!#F9,;Q!#F9+uO2QD!-[33!#E`'!#F9-v!xn&v!#F96<!#F95!#nW%D!#nW6!#Ec3EH!u{5>!sJ3Ip+02?!u{2!#Ej$!u{,@!#Ez%]!u{,@!#Ez4!+V''xQDyO2QD;!u{4A!#Ez5z!u{&z!#Ez6B!#Ez5{!u{&{!u{7!#EL2EJ!u{5D!sJ3Kp+02!+V'1!#ES%!u{,F!#Ec%^Q!#5#%!#f?qI!#f?S!%~vUAKQ!#f4&D}!%~L5K!%`n~!%`n~!%`nTE!&_d$Q!#aw0!#D%$M!#D%:M!#e|%E!%`n&!sd'EQ!s\'!#D3->Q>PQE5!#D3'MQE!%`k$!#\i$!#>E'CX!%`i&ESQ?1!#=u$!sD/!%`g1QE!%5d,!$Y^9i!$Y^1!%AQ%E!$W\-E`!$1`%iQ!$Y^:E`QE_!$Y^K!$JP%Ea!t3/b!$Y^7EbO2SEcO!$Y^<!$L'%Ed!ss/e!#Eh%!%aF1QE!#;Z$!#Ep-!%aDAEf!sa,!#c'$h!#E{heQE!%aBbQEdQE!$Y,&Ed!$YN;!$Y46E!%a<,Eb!vB&!#F}$a!#F}'i!#F}Jb!s_&!#F}gaQEa!uK'a!$Y4;Ei!#G,5!$'V%EjO2SEk!}F'j!#G,%l!xa&!{X$[Q!sG/!#G,/nQ?OQEkQEm!sJ0!#G,$!%a>+EkQEk!#G,&kO!#G,'kQEk!#G,FlQE!%a>bQEjQEj!vK'!ul$p!#G0;BO4QEn!#G0-!$+q'!#FP%20O!#f,-{!#V>,00!#G85!#DX&!sf+2!sf0}!sf2DeQDfQDgQDiQDjQDkQDlQDnQDoQDqQ!$&R$!$&E-;!#Dz4!$L|'W!$#^+!$-9$E\!$Lr6!#E+2!$$''!y=$qO2Q1YQEq!#E66=!#E64!#`H'!sd$r!#7{%r!#?I6>!#Dw1!#Aj'!vN$!$Lr5!sT0!#B0'!%^u$!$Lo6!#EW/A!s6+!#aS'!#ET2!#aS'w!sj,!$,w$E]!#a]6!#E^2!t7+wO2SE!%^r%E!%^r6!sK&!$T95!/S~%E!%^r%E!%^r6!sK&!#e32!-x_%!#aw6!#e35!-xM$p!#aw8!#F4/!/Sp&!vX'E!#F14!,`E'!$,{&!#Ck$O2QE!&Oz3!sB&!$,{5!/S_%E!$_K%E!%^r6!sK&!$S~5!/SM%E!#he%E!#he7H!#F11!t|%!-xl%!vX4I!sT2!t7%!-xZ$!s0$!vX2J!#Fi1!/S?&1QD>Q!$PG&Pp+01!/O3~!/O3~!/O33!s+$!#DN@e!$PG3EeO2SEw!#DI4E!%^r%E!{j$!%^r$ExO1SEyeQEyQ@7QEb!$L1%lQ!$Ol2EbQEa!$Ol1!sU$O2SEz!#B8+!$Ol$E!%^r6E!%^r%EcO2SE|O2SE}O2SE!%^r'E{QE!%^r,Eb!$Ol'Ea!$11$F!%^r&lQDMO2SF!%^r,DO!ts%!$ON,F1QF!%^r&l!$ON5E!%^r,E!%^r7l!sz$z!$ON-!vC0!%^r4m!#>J+XO2SF2O3SF!vV-EjQEjO3SF4!%]9$F5O!%^g&F!%^g3m!%YI$F6QF6O3SF7!sZ&8O2SF!#?e$!sW4mO2SF:QF:O3SF;!sG520O2SF<QF<O3SF=!sx&>O2SF?!%^g$F@!%\x$F3QF5!vi'2!sd%!%^g$m!%^g&!u<$QEp!%]s,F9QF@!sB&F8QEp!s2$7!%]k+F6!%^K/!tD$!s/$;QF!/wf&F:!tQ&=!s^-<!%^K4Q!%^F$m!%[N5mQEj!%Zx4EjQF6!s=5F:QF<!%^F-BJO3SFAeQFAQ!%\U7n!vo&!$lh%FB!s{6B!sJ,!%\U=n!%\U-n!%\U3FCp+01gfFQ1MQF!'qR,SFD!#kf%nQDF!%\P&H!%\P'!s_&Q>OfFQ>PQFD!#OJ%O3Q!%\H'hfG!%N;/!#a9%!t3+O1SFEQCRfH!%\M-hQ>OfGQ!s@$!%\J%fH!sn/!#Ca&!sn-!#Pm$1?Q!%\E/fI!s]01!s]9!%\J'9N!%4kC20!%4k12!/rz%FF!%4n2F!/Ld$!%4n6FGO2SFHO2SFI!+\Z6!$:`$FJ!+\W%FJO!~G$KO2SFLO2SF!%Y{$!+\W5!u0>1!u03!-xs%FN!u04O!u0=OO2SFP!s8$SFQ!ti$SFRO2SFSO!+]E3F!,J\%FT!zO$!+]E2!uN$2Q!s`+!+]E3FT!sJ&SFUO!+]E&FIO2SFVQ9[QFH!+]E6FV!t$+UO!+]E4FVQFL!sE4FM!s5&!+PW$FI!+]E+FKO3SFWO3SFXQ9`QFIQFK!+=y,FXQFU!+<w125!%=|<!%<'10!%Kr1^O2SFY!s;2dO2SF!+xK'!%Jh,W!%F,&F[!sV/hO2SF!%Ps1!s\-[!s\+]!%OM4p!&0?%!sG%^O!%A=/iO2SF!+w99!sK+\!sd+`!%?,12!%a&$Fa!s\6V!s\+b!t@/fO2SFc!t:<Y!s\+d!s;,`O2SFe!sT6!0I3'FfO4SFgO4O4SFh!%ObJ]!se+i!uO33O2SFjO2SFk!%Or1gO2SFl!sz<Z!sz+m!sz/!%Ci:!#40-FF!%Ci2Fn!}q,!~d%Fn!%OhCp!&9<%!tT%o!v2%p!uW34O2SFqO2SFr!vD>!sV,!0?P%!sz$s!uP0FPO2SFt!tV8U!sZ+u!vb/eO2SFv!vb<X!s\+w!s;,_O2SF!-ei'IQC!0Ct%FyO4SFz!%D`+kQ!%Ln$j!%NsF!%N|4!s+:5<O1SF{!#7q$!,uO4F}!s95!,SN$CQF!#Fg$G0Q!-RM:!sd$2!-RM7F!,ux&FKO4SG1!+FT/!{Q/FpQ!x92!wn+FSO2Q!wH$FvQ!vI1!#;h%!,T33=hO1SG2O1SG!,eP-G4!vx5!+Fd1G0O2SG!,uP2CGO2QG!,uP3G0!%Pd@!uf$O4O2SG!,uP/!s^$G!,uPWFyQFx!#76$FvQFwO4SG7Q!#5['F`Q>9!vK$!zo/jO2SG!/-R0!#3:4!}C$SG9QF[O4Q!#3&'!~g'p+01aO2SG:QFoO4SG;O4SG<O4SG!,uGB!#97%SG>!xR$^O4Q!#8]'F]!#3nG!#>n,FN!#3n2G?!#3n2G?!#3n0SG@O2SGAO2Q!#9:$SGB!uv35O2SGCO2SGD!u=:!0>S%GEQ55QFbO4QFcQ!#7]$!zO%lQ!yx%kQ2Bf3!+g?;FtQFWO3QFS!-u<0FS!+O-$G!,u_4Q2q!#B3D2!#B322!#B3$GG!#B32GH!#B3;GH!s5'FJO2SG!-7u$O2SGJ!#B21FR!#B#22qf0!#^'&!sU+!-vY3FR!sy+K!#B#+SO2SGLQ2bQFRQ:]QFQQFJQ8CQFP!,T|tFJ!-@rJFJ!-@r+!,xL52qQGL!ui+K!#Ch2!sE%!+AQ%}!#;6%!sM/GF!s5&!-m&'!xs%4SGMQ8I!y%'!tD+GMQGK!#Ce26!zb&!}?/GBQ!{-2GE!|x0GIO2SGNO2!{0NQ8QQ!/;@1!tBJGJ!t74SGOO4SGP!t=%!#7p2@Q!#7`0Q!|f7Q!/;61G4O!/;6&8XQ!/:?UFfQF!0HT%FcQFdO4SGRQ!#69'FiQ>9!u=$!#6\-kO2SG!+jo0G>QFkQFw!#5@6p+01bO2SGTQF^O4SGUO4SGVO4SGW!#6GB!#8H$SGX!w/$^O4!#8H/!#6GF!#3&,GG!#6G3Y!#6G3Y!#6G2ZO2SG[!#=$%O4SG\!#6G26O2SG]O2SG^!u=9G!,2=%G_Q55!#9e'G;!z=,mQ!x_%lQ2Bf4!#6G5!|=+GN!|=$QGJ!+Uj/26Q!yp'!yQ7!%iz<!s%2@!s%-!#BQ4n!#Af,G`O!#Ay2Ga!s95b!#B4%Gb!#B4$cg035SSGdQ>IQ3w!+V9&m!#Ay+!sl$!sR$e!sD'R!sD-`!#BZ+2UQ1!0JZ&!'Mm%GfO5SG!+rj&!|{;!|~%2O1SGh!t{+2SGi!}'7SGj!#Ah0cO2SGk!#Ah1GQO2QGk!#Ah3c!#AhA!+q{'Gl!#Ah/cO1QGlO3dg036?SGm!%kS-!0X^&GC!%{w+GfO3O3SGnQ>TQBcg037PQ1;g0389!s-&Wf0O1O4i2n2bs!yo$nSGoQ49!zf$!%l32g039WSGp!w?$<QGef!%kj&!}n/G\Q!{]2G!,:O0!#=_F3!#=_23!#=_%q!#=_3r!#=_<r!#=_-!#ro$GsO2SGtO2SGu!}/2SGvO4SGwO5!}7%!vp&Q!%i-'l!%i-$4!%i-3GjO2SGxg03:GSGy!%gk$!#]{$5!$li$GzQ@RQ3SQ49QGn!%eE6@!-zZ$>bQGnQGzQ1MQGz!$/{,!+Vn$G!/0C'!&'p&GCO2!{R%!&6/&GzO2Q>fQGCQ2U!xt$!&+-$!tZ&O6g03;XSG{!s:'Q1oQ3!&cI%!sI%5O5O:Q>jQGxO1O;!#3[7i!#3[T!,6p4@Q!+b@2SG!#N[4G!-E+&G!-E+$G~Q!#352!+my,G!#N0%SH0!#3S5>D!#350s!#35&s!sZ%1O5SH2!+n:;!#K11Fk!#K1&G8QG!-4s%GO!#?%&!#=j5!#3e-H3!#3e7H4!#3e0~O2SH!#NO2GiO2QH!#NO4!-DyAH!-Dy'H!#NO0~O1QH6O3dQ!#3`849!#3`+H!,``$H7Q>TQGoQFj!#367Q!#31'H0f0Q!|h4i!|hEH!tx$8Q!|c'!$xA-FjO1SH9!$VK+Q3SQFjQH7f?!|n5H9!|n'H7!sm$MQ2L!|n4H7!|n349O2!y3%!|n'2K!|n%49Q2U!v&$Q7KQ!1^=%O6Q>iQ2L!+`#,!|W$H8!|W$!&C{%RQGA!0%W$H:Q!#LX4\Q2\QGZ!#4j$5!03}$H;!#fO4G@!sI$SH<!#KN+5uQ!sQ+!0]g2QH<!su+=!#K?'GAO2SH>Q9[QG@!#f@32\QH>!s\&QH=!#IV3!sE$!/qX%!sE/H:!s5&!/fj$GA!0;1$H?Q43QGAQ!/qf2H?QH=!#IN27!}87!#Ee0Fr!#Ee&GSQGVO4SH@!};$v!#B#&H3!#B#4!#\<K!#A89!0Ew'H!12,4HB!s95C!#4o%HC!#3l$D!/qb/!-RU-!sd$!-1C8H!12N&5pO4SHE!#4S/!ul%!#<q:!s+&!#aL&H;!#`0%Q!#;L3!vT'!#AX5!#7q04!-V&&HFO1SHGO1SH!+_=+2SHI!#F>6!#50/HDO2SH!0u22H3O2QH!0u23HD!#50AE!#50'!0u2/!s^$HK!#\YWoQG:!#L{%lQFm!y{%!w&&>QGD!vZ$O4SHL!#LH+lO2SHM!zq1X!ze$d!#Kt6p!%-2$SHNQFuO4SHO!sx%P!#LxB!#Nd$SHQ!xZ$^!#9y$!t&&i!#LxG!#BC,Gq!#Lx2HR!#Lx2HR!#Lx1HS!sI$!}5%SHT!#Lu27O2SHUO2SHV!u:955!u:&W!#DOS4!#DO24!#DO$HX!#DO2HY!#DO;HY!#DO4HZO2SH[O2SH\!#Qv'GU!|%,nQ!{@%mQ2Bf5!#]y83~QG[!/u3$H;!-3X0FjQGtO2SH]Q1!-3X:!uF%2\QHZ!w4-^O2SH!&Ti01!x5%1!-3fAH[O!#n%&!sg+!-DD,Gs!#9=%`!sp;!t_$!-3t'!sj/D!sS93QH`!u-'a!#9`+!uo$bQ9[QGs!-DH,FjO2SHcQ2b!sb%2c!s-&dp!$`6+!$C@'6!$C@$E!+/UA!$_\&!s^+8!$Cx-EE!$D`2!$}]&!$CN2!$}]'WQEFO2!s`$!$<81!$_q&!$CD,EGO!$<'$!-u$$!$<'1!$D]&!$C7,E!&3y%E!+[U6!$DN'!$C&0!$C~%!$}]6!sT0E!sT$!$}S5!$Bx/!$Cx&!$?F&A!v&5!0o-'!$FR&!,'a%2!$Al+!s5$!v>2B!v>5!sV%!0pO%Hd!vK%Hd!vK7C!vK5!$Aq'!sd$e!vX%He!vX7D!vX8E!vX:E!sT2!t7%!-zr$!s0$!vb2F!vb2!-{'%HfQ!$C,-!$F_2!$C,'w!sm,!%s|-!s5'O!$C73!$Fi8!0p'%Hg!ve&!'#J&!ve0!0<y&!$Fi3!0<b$SH!+3A%Hh!$C79!$Fi5!0=5&!$C75!$Fi5!-zl$p!$C78!$Fi/K!s6+!vb%K!$Fi4LQ!$Fi1L!$Fi&!si%!s5'!vb2L!$Fs:!0o\%H!+^l%Hi!$Fs6M!$Fs:!0<y$SH!'Nz%H!'Nz6!sK&!$Fs2O!$Fs9O!$Fs7!-zc$SHk!s3$!ve2P!$Fv1Q!s6+!-4$+2Tp!#uf$!#l@$!s+$!-4'~!-4'~!-4'AHcQHbO!#:R%aO3SHleQHl!#Kh']!s<$!-4'6Fj!,~H$Gt!&sW$SHmQ:w!#=R&!#Kz+mQHa!#Kz2!#Bc&!#CH-HTQ!#A::!#A//\Q2\QHS!#O_-!#Hw&!#?t3SHn!#?w>!#LP6@!s214Q!-36%H!/v74Hp!#Kx&p!#Kx$q!-36/!-2s-H!/ua&<SQ<TO4SHr!#Y55HLQ!#G<4!#KT%_O2!#GD'!#F~$Q2BQ!uV,!#KR2@Q!#K00s!#Bn6!#K00qO2SH!&eR%!#K0+IO2QHt!#K03q!#K0Ar!#K0'uO!#K0-qO1QHu!#K0W^QGT!#K0%\QF]O4SHv!vO,GXQG^!xn$O4SH!$/{,mO2SH!/nf0HQQ55!#Ks%!#S--ZQFbO4SHy!v~'!t`<I!#Ld&SHz!zv$^!#Lg1!#J{F!#Ho,HX!#J{3{O!#J{2{!#J{2!,TV$!#Mw$!#Jx28O2SH}O2SH~!u79!|d6|!|d7!#K=R5!#K=25!#K=$I0!#K=2I1O!#K=:I1!#K=4I!tc%!{l1SI3!{i%oQ!{J%nQ2Bf6!#K:5!#4q5q!#4q$H[!#4q$QH_!#KO,2RQH_!#\p$I4Q1!#\p8!uo12\QI!wf-I5!vn,SI6O2SI7O!#]83H^!#Jy$I8Q!#]8-!sQ+!#]83I8!#]8&I9!#JV'H_O2SI:Q9[QH^!#]86I:!#]8&I9!#]85I:!#]8&!sE/I4!s5&!#No$H_!#]8$I;Q43QH_!#]83I;QI9!#8<2!0tX0HwQ!}D5!yz/I5O2SI<O2!}W+HyO4SI=!}I%!x^A!#]KB!#]91!0{x-I!/V#4I!/V#&I!/V#$I@!0Of0FQ2FO1SIA!#88+I!/V/&!0{]&I!/Ul<!#4m-!}M2I7!#\l'!#5'&QHxQ!u{/SIC!u~%!#8I2!#8L$GO1SI!,|g+2SIE!|,7!#8Q/I@O2SIF!#8Q2sO2QIF!#8Q2I!/V3AI!/V3'IG!#8Q-!s^$IG!#8QWuQH!-@S%F_QF`O4SIH!ye,HWQHV!~~$!$&X-nO2SII!w?1!-wU8p+026!#4i%!#5=C6!#5=26!&`b7IJ!#5:<J!#5:5K!#3E,!$Nr%]!#9Q1Fv!#_:&IM!#:ED!#;y%H~!#:B$!#;v-!#:BF!#7t,I0!#:B2INO!#:B1IN!#:B1I!$S`$!{%&!#:B19O2SIPO!&e;9!#:?4IO!#:?BIK!t=%!#3@,O4SIQO4SIRp+020Q!{n%oQ2Bf7!#]1;I<!#]1$I7!$+`09Q!}+'!|]7!#4+P!}e/!s5+!/y~+SIS!#4?4!0zb4I!0zb&I!0zb$I!0zb0!#4J/!0zb0!sA0S!#xA0FQ9TO1SI!'8k&IW!t'%XO4SIY!#5$V!#4T%MQI6g00XjSIZ!2\+'SI[!#5EE\!#5E8@Q!#5=0]!#5=DVO2SI^!#5=1IEO2QI^!#5=3!0{YA!v+$!#5=$_!#5=/VO1QI_!#5=8!zJ+]!zJC7MQI7!#yM+IXO3O3SI`QI[!#w6%I`!vz,!#>J$I7O2Q!v}-QI[Q7OQI7!x8$X!#w3$I6!sI-6!{J2!w1&!vj7!$$O<!s2/!#rr7!s>'!,oc,I!$4l3!s$3SI!$4|&I!$4|$IcQ>HQ!,d/5FQIa!#rw0!$%$'w!{B/m!$$]&m!sv%dO4SIe!{:&!y|;!u2'HFO1SIfO1SI!/}Y+2SIh!vH'Q>Of6!$e[/7!$m[$Ii!$h:,IjO1Q@1QG]O1O3SI!1'D,SIl!zl1cO2SIm!zl3]O2QIm!zl4!$5QA!u^$!zl%n!zl0cO1QInO!&yy3!'2E&HU!zC-d!zC%o!,d&2G]!z,%k!&z?J!#=T-!#36:!#8I%L!#8I+!{B/!#UR'!#>7'IIQ!#;^&IQO4!|w%!u;%I]!$&,'o!&uw:IlO2SIpg03<`Q1bf6QIi!%YS-21!%YS/I!,_<%!s@'IoQG]f@!$&;4!sI+!u&$>aQ>bQIoQIiQIj!~$'o!~$3HUO2!zf%!$&8&Ii!$&8$HU!~'$d!$4$'!y|%O6Q!$3{$7Q1mQ1m!$3{,m!$3{%<Q>jQIp!&xH,!uY$Iqf@!&x--I!2[:&MQ!zx%>lQI!-Sa$!&x-17!{T08!{T&r!$o[/IsQ1fQHUO1SItfL!&xX+7QIr!v}0!&#A0Iu!v},2!&xX$ItO1fA!w#;2!|m%v!{C%!&vK,!sp$O2QIv!&vK0!s\+1!&xX27QIsQ>u!t?$!&xU,8!u_&9!u_&w!u503!u51x!u5,!s@$fQH}O1SIyfB!u8;!,5N$Iz!u85!,cI%Iz!u86!#6Q$!&x]28!wa&Iw!$rb/>uQIyO1O3!s?$z!t$%QIy!&xb/2:!uW&{!'~p-!&xb'>uQ1fQI!-je$2O1!&xf3I{!tB-!&xf+2;!s}&|!s}>!#DP':O!wa'1SI}!&y23I|!$3e,I}O!%FR4!%8r$1m!#6z-~O!%iN,<!t]%J0!sH-J1!%$t$!sC$!s>+!%Fb/J1QJ0!+$lD!t3&?!t3&!$w1,SJ3!%Fb7J3O2SJ!#4D&!%Fb52>!ss&5!ss/6!va<=O2SJ7!vd+J8O2SJ9!%G11J5Q1XO2QJ8!vb&SJ!&'<AJ9!sa,??O2SJ;!sK/J8O1SJ<!%D/dJ6QJ!&+8cJ5QJ!%%-&J5!%GA5J8QJ<!sG'!-,U%11!s=%O3!%GX5J:!%GX+J!&gs%!{^%J!%q-$O2SJ=!%GXIJ3!s_&!%GXfJ2QJ!+0|&J2!%GX;J=!%GX42@!yq&>O2SJ?!y5&J>!+%w$J@!y0&AO2Q1[Q!sG/!#x1$!%GX$JBQ?OQJ?QJA!sJ0?PO2SJC!%GX'J?QJ?!%GX%J?!w:$!s1%QJ?!%GXEJ@QJC!vKd>QJ!%/K&!ul%D!+%m;8O4QJBQ?T!|v9@O2SJEO1O1SJFO2SJGO!u/%XQ>QQJGO1SJHO2!$&X%!1;G&!$&X&CO!&xQ2!#|W%!$&b2!$'J3!1;6%JI!ss,E!ss/Hf!si1SJJ!#y%%!/y>&!$$L,GQ!$$L1!$&z&!sm$!#xw1!/y@&!$$B3!/y@%JKO2SJLQ1YQJK!uC0!#xz%!/5]&!$$E3!,FY%JM!vA%JM!#xz6!/yP2!#{n'!sa$N!#x}4J!sW2!#|7'!sW$O!s3$!#x}1!/5]%!sS+!+]m%JPQ!#|g'N!vd5O!vd3!+S?$SJQO!#|j&!s8'R!vt4O!vt;!,:2$SJ!2v9%JS!vq7P!vq;!,fI%J!#8E%JT!vq7Q!vq8!,:s%JU!vq5R!vq8!,eU%J!s3%!vq2S!vq2!+6:%JW!vq,!/5E%!$+>-!/55'w!sm,!$+>-!s5'!vk2!s=%!$+>5T!#_V$JX!vk&!2o6$!vk2!sK%!$+>5!-Gx$SJY!vk&Y!vk7U!$'h1!u-%V!sa&!+2i4!sA&!$+A2W!sW&[!s3$!vk2W!$+4'!sS%!2qM%J!%n:,X!$+G4!,h''!$+G&Y!$+G0Y!$+G8Y!$+G:Z!$&P$J]!vk&]!$+G6Z!$+G:[!sd&!,Yw%J^!vk7[!$+G7\!sa&_!vk5\!$+J7!th%SJ`!s3$!vk2]!$+J1^!sS&aQ!#9M%!&y<~!&y<CH!&y<$Jb!+Ny$Jc!&y<SJb!&y<LJdQ!&y<:mO!&y<%J!+7t&!#F<,e!#:P/!sp$f!$/{$cp!#z4$!t5$!%Os~!%Os~!%OsMJ6!+/g3J6O2SJg!&y<+@1QJ7O1O2Q@3!s0%!%P,&J9!s_%JgO2SJheQ?3QJhO1SJieQJiQ@7QJ3!#Ij;>!#MM,Jjp+02?Q@8QBHQ!'}n4!&y]$Jk!%Po0J3QJ2!%Po1J3QJjO2SJl!#LE'20O2O3SJmQ!%Po4Jl!u9&4O2SJnO2SJoO2SJp!%Po&JmQJp!%Po+J!&#&&!#Gj$WO2SJq!#MW+MQ!%fO&JrO2SJs!+0n/!t~$!%Pz,JsQJq!#O+%?!s`&!%Pz-Jo!%Pz+Jn!%Pz52?!sz$lQJk!%Pz'!uw$!sB&k!&6X'?!#GK&!#NL+t!wW3?O2SJu!#DK$vp+02@QJk!#HC+!uL$wQ27f0fSQ!+RH<!$D_%SJx!%Vg$!s>/mO2SJy!tT/!&B8%1MQJz!#Pz+J!#7A%!#Pl0Jt!yc,Jv!yO%{O2SJ|!#P82!,&n$QJ{O!#P8&}!#HwA|!sa,!#P8$~!#P8/{O1SK0!#LgetQJ~!#J/hJD!#P04{QK0!#JH%K!2K6%11!s=%!#P034O4QJ}!#P0,!wQ'!#P0$!35~$SK1O2SK!,9yJJz!sb&!vb$K!,9wbQJyQJy!#Li&y!#P64SK4!&ZF%K2!#P95B!z0%K5O2SK!#Z1&K5!#P9$K7!y1%K8O2Q1[Q!sG/1!#P9,K9Q?OQK6QK8!sJ0?PO2SK!,9}+K6QK6!#P9%K!$js$!s1%QK6!#P9EK7QK!,9}bQK5QK!#VB&!ul%!,9w<:O4QK9!#P9;BO2SK<!~l$K=O2SK>!#P9-K>O1SK?O2QJIQJJ!#OY5!#N7%1!#OV&G!#OV-JM!#PA2mp!#N&,!#Km,!/\a,!#A7$!/\\&!sj$!#D'1!/\a5!#A\$!#N/%K@O2SKAQ1YQK!1hP&!#D-/!/\q5J!,Gl%JO!#Cy6!/\q7!#N@&K!+nD42!/\t72!,cU%KC!s3$!#Cy1!sC'D!sV,!,Ad%KEQ!#Gi'!#N8%KF!v]0!-4Z22!-4Z'JT!v],SKG!v`&!#N@%KH!vc6!#My%KIO2!v`$I!v`0SKJ!vc&!sN'K!vf1V!vf&V!vf0SKL!vi&!#NO%KM!vl3!#N;%K!#S4-SKO!vo&!sD'P!vr3!+<{%KQ!s3$!s_,R!s}&!sF'S!sY,!-4e%KT!vu,T!#OM4!,A^'w!sp,!#OM$J!-8N3!#Mw'!#OC3!#Mz%KU!vl&U!#OC6V!#OC4J[!vf&[!zN7W!#O67!#N0%KV!zN5X!#O67Y!sW&W!s3$!zN2!sC'X!sV,Z!s9&Y!vW,Z!#O94!+^8'!#O9&[!#O9&J!%tE4[!#O/:!#Mf%KZ!vW&Z!#O/6\!#O/4J!,gY%J!,gY6!#Mn&!#Nz1!#Mt%K[!vW5^!#Nz7_!sW&\!s3$!vW2!sC']!sV,`!s9&!&<+z`!#Mj/!sSA!#Nl$!+v#UAaQ1MQAJ!#>p%_!#Bi'K!'i;%K`!+v25e!&<B~!&<B~!&<BTJw!#G1$Jt!v9+Jt!#N8$J!~S$!#N&-u!#N&'u!#N&,!sl%!&{R%!#p8%!sv+J|!sn'!#vW-?Q>PQJtO1QJvO3QJwQ27!#J/'@QJzQJFp+02AQJk!s-%25f1fM!#IR7p+02B!&Y1'K!#r6-Ka!x_,a!'D6-2BO!#I<6zQJHO2SKb!#I+-K1!s<$!#Bq%c!#AbAb!sY$3!#Hq/HO1SK!&:FeJzQK3QK4QJHQK!&9b&K!'ki+!s=$!#Gt35O4QK!u\+XQ!v3+X!vN&!#p~%Ke!#GqIKa!s_&!#p~f!#DF$K!,;r67O4QKe!#Gc5C!#Gc%fO2SKg!wm'f!#Gc%h!wp&iO!#Gc$!sG-1!#Gc-jQ?OQKgQKi!sJ0!#Gc$k!#Gc+gQKg!#Gc&gO!#Gc'gQKg!#GcFhQKk!vCdfQKf!x^'!ul$l!,|}?Kj!#Gc;C!#X&&SKm!#G]/mO1SKnO!#pp&!$mN&!#GK&F!#GK$JL!#9-$!#94&!#H'3!#n{%Ko!sa,H!sa%KA!sa/SKp!#<}%!#GA&!#DJ,!0gs'WQJNO2QK@!#<s3!#G6&!#D:,!#G6$YQJ!-T30!#<f%!#G6&!#D#-!&e0%JP!#<f6!#G62KD!#<Y4M!sJ3Ep+02!0g'12!/}6+JRQ!#?m'Q!un5R!un-UO2QKI!un4R!un6V!un&V!un7S!un6!xH&JW!un7!-Sn2KS!un5U!sJ3Tp+02V!un2!#F3&!,un+2!,_@%K!+sZ+!#E^'!#FF,!,Bv'wQJZO2QK!2/N3!#EV'!#F<,!#EV$YQJ[!#F/6W!#F/5!$zp%J!$zp7!#EV2KX!u~5Y!sJ3Yp+02!,Bl1!#EZ%!u{,[!s6+!ux%[!#Eg4!-&y'xQJ_O2QKZ!ux4\!#E]4!#Dw$YQJ`!#EP6]!#EP5!#8Z%Ja!ux7!#Dw2K!-Z44!#Dh%!sJ-^p+02!-&R1!#D{%!ux,a!s6,!'AOy!#E0O!'AOX!#D}&K`!'A94f!'A9~!'A9~!'A9V2A!#D`%!#da0|!#BI$A!#Du2E!#Du'E!#Du/!sp%D~!sp-Kb!sh,!#Do-@Q>PQJzO1QJFO3!s_%!'A>,AQKa!#;?2AO2O1SKsO1SKtp+02BQJk!%H=+Ks!$>w,Kuf2fM!'AI1AQ>PQKaO1QKt!'AI$Ku!#F3'B!#?i&!#ER+vQK=p+02C!#hz+D!%S2$KwQ@Rf3!#FN9!sR&E!sR&x!'AI02D!#A3%!#hz-K!w?,K!#hz,K!#hz7KvQK?O2SK{!#hj1K!,0T$!sD$!#Az%|!#@kA{!sa,!#e-$}!sK/K?O1SK~!#DSevQK}!#A{hKl!#hj3K?QK~!#B<&~O!#Gt&!s=$!#Gt37O4QK|!#Gt,zO2SL!''H$!#Gw$!3wm&SL1!#GwJz!s_&!#GwgyQK!#hg&Ky!$9w79O4QL1!#H#5E!yr%L!u4$!'-R&L!'&P$SL!3`j$SL!&C&%!sG/1!#H#,L6Q?OQL3QL5!sJ0?PO2SL7!#H#'L3QL3!#H#%L!0Q:$!s1%QL3!#H#EL4QL7!vKcL2QL!$=D&L2O!,]#@L6!#G|;E!#G|'L8!#G|-L8!}?%oQKp!#GS5!-wk&!#GP&JO!#hX-P!#<}&!#<9&!%30&!#De2!%30'WQKBO2!s`$!#>k1L!#De4K!3&4%KC!#De6M!#De4KE!#7;%E!#>k6N!#DA1JQQ!%2P6!sJ1Sp!%2C8!#GU&!#cu,!-Hc42!-Hc,KNO2QJW!un4!-Hc5KQ!un&Q!un7!-H`5K!#5|%K!$7[7!-H`72!-H`92!-H`72!-HC%L9!s3$!v,2X!v,+!#d0'!sS$:!v:,W!#Gi4X!v:'wQKVO2QJ!&_y4X!#Gi4KW!v:&W!#Gi6Y!#Gi4K!$7&%K!$7&7Z!#GE1!#e2'w!v:7[!sT2!#e''!%<B%\!v72\!#G}1!-s-$SL;!v7,]!#H$4!,cx'xQK[O2QJa!v74^!#H$4K\!v7&\!#H$6_!#H$4K!$6N%K!$6N7`!#G\1!uG%!#G<&!v73a!sT2!ue%!-ro$!s0$!v72b!#H<1!-rO$SL<Q!'B4~!'B4[A!'B4'!-D-&!'B4z!$6:&!|`%!'B4Oi!'B46h!sy,!wP%h!sQ$p+02?!'B1~!'B1~!'B1TKw!#Ey$K!&d?%!#E:$!s9%!#gj2K<!#Is&!s0$6!sl0@y!sl-K{!sd'!#HS-BQ>PQKvO1QK=O3!s[$R!$^t$Ky!$]h-Kn!&}6&L0Q?1!#@S$!sD+!$7_:D!$7_,L=!&}Z3L!$\/,QL=O!$^-5FQ!$]v0F!#B0%!$4N-L?!$5p%F!$]v;L?QL>!$]vKI!t3&@!t3/A!$]v7LAO2SLBO!$]v<H!ss&!/G^,SLD!vQ<GO2SLE!vT,FO2SLG!#Jx1LC!},%LF!vR&SLH!#CdAG!sa,??O2SLI!sK/LFO1SLJ!#GTdLDQLI!skd!s%$!#Dt%C!$]v5LFQL!/:1%QL!%g4%11!s=%!$]v7LH!#K$+L!/Q8&X!v-$@!#J}'K!#J}ILA!s_&!#J}fL@QL@!uA'@!$]v;LK!#J}5J!yq&LO2SLM!y5&LL!#J}%N!y0&OO!#J}$!sG-!#6t$!#J}%PQ?OQLMQLO!sJ0!#J}$Q!#J}+MQLM!#J}&MO!#J}'MQLM!#J}FNQL!/?ubQLLQL!-mF%Q!ul%R!,`e?LP!#K$;J!#4I$SLSO2SLT!#K'/T!~D%dp!#I-+1!#Jq&M!#Jq/R!#Jq2!#KY3!/?@12O!sf0!4OS1QKFQKGQKHQKJQKKQKLQKMQKOQKPQKRQ!$-?$!$-2-!/;q42!/;q2!#F^'UO2QL:!$Re6!#IH2!$'p'!s^$!#j+%L!#j+7!/;d:2!,5~%L!us&L!#j97!/;d72!,bw%!$Rb6!#Ib5!+kr$p!$R_8!#I_/!+kI%LX!v^,!/;[42!/;[22!/;['L!'Bm4!/;Q:2!/;Q%L!4lA$QLY!#Iv6!/;Q:2!/;Q%L!2s1%L!2s162!/;Q72`!#J'9!/;N72a!#J''!-J#1!s@&!sP,!/;H%L!-'s+2!/;H42!/;H22!/;H'L<!v[4!/;>:2!/;>%L!#JB%L!#JB7!/;>:2!/;>%L!+im%L]!v[7!/;>72f!#JO9!/;;72g!#JO'!,f81!s@&!sP,!/;5%L^Q11QJdQ!$VC&!ve$!/5g~!/5g~!/5g3!s+$!#FX?LD!$VC3LDO2SL_!#FS/L!#iH'L!#iH-L!+Ng%L_O2SL`eQ?3QL`O1SLaeQLaQ@7QLA!#B7;H!#Eb-bp+02IQ!$U}2LAQL@!$U}1LAQLbO2SLc!#DL'!$U}%LdQ!$U}4Lc!ts&BO2SLeO2SLfO2SLg!$U}&LdQLg!$U}+L!'4M&!#?q$WO2SLh!t8+JrO2SLi!$Ur/!ts$!$Ur,LiQL!,Gc%2I!$Ur5Lf!$Ur+Le!$Ur6I!sz$c!$Ur-!ul$!vC'!'#n32J!#?h+XO2SLjO3SLk!vV,ELQELO3SLl!&~@$L!'?=%1[QLl!v}/!sk&~O2SLnQLnO3SLo!sZ&pO2SLq!s]&!wg&LQL!s~$r!sk520O2SLsQLsO3SLt!sk&uO2SLv!'#a$Lw!&~6$LkQLm!v\'j!sd%>h!s-$!'#a&!u/$!#?P%ELO2SLx!'#<,LqQLw!sM&LpQLx!s2$o!sY,Ln!'#l/!tO$!s/$rQLuQLR!s2$t!sV-s!'#d:2J!&~]42JQEL!'#d5LQLn!s=5LLQLs!'#d3LyeQLy!'#d72K!vr&!$sR%Lz!s{6z!sJ,!'#d<2K!#Ex%!%0S&K!'#g3L|p+02DfJ!{h$!%03,SL}QLS!s[%Jk!'#g&L!'#g'!s_&Q>OfJQ>PQL}O1QLS!'#g/2EfK!%75/!-nP$!t3,O1SL~!#302K!#DI%M0fL!'#~,2EQ>OfKQL~QM0!'#~&L!t,0M!t,4!t&3L!#44%!'$:5M!sq0N!sqDM!sq'!%\L-Q!%PK6!%P]6HM!%P=,p!%3b$SM1!s;2@!&qZ623!&p|&M2!sS/DO2SM3!%@NG!%SZ-M!%VbJM!%Vb2M!%b&$M4!%Ve2M!0|t,!%Ve1M5!%Ve4M!0}<+SM7!%B8@!%Tb1!%UI$!vA50!vA+8O!%Yv-2EO2SM9!wZ9!sK+!4@5'M:!v^0M7!t=:!tm'SM;!t;/BO2SM!t5=5!s\+=!s;,<O2SM>!sT,II!sJ&?O4SM@O4O4SMAQ!&{wH2!4D7'M!&lk3OO2SMCO2SMD!&{w02!s;$E!sz<6!sz+!1^Q8!yN3L!yN3L!xL%!%Z]1M!'0~,!z>%MG!%Z]1MH!wF91o!ta+!,Ox$MJ!ud3PO2SMKO2SML!vQ>!u@&!|3%MH!%Z~5SMM!y%16!y%:1!sW+N!vz/AO2SMO!vz<4!s\+P!s;,;O2SM!#3`'IQH!&dB%MRO4SMSO!&:H&2GQIhp+02FQ2Bf1!&FyS!%Ry1!s812?O1!s$'SM!%[@4M!2Vq3SMV!%S2%MVO2O3SMW!%[S/!&{{-!sd$!%S2,!&`},M!%[n,2UQ2@!%S7%2@!s{%XO4SM!%[K0!|-/MJQ!xa2!x02!#8>$P!sv%2SMZO2Q!wz$MOQ!v{1!sV&!%[2-!%S|'SM[O2SM\!wE5!%[51MWO2SM]O!%SG1hO2QM]!%SG2MW!%SG@M!%[5'M!%\/&wQ4y!s^%M^!%iLVMRQM!2cJ%MOQMPO4Q!#6-2!#9KEN!#9KJN!~{3N!#9K%_!#9K3`!#9K<`!#9K3!#3;,a!#9H8SMb!#9K&MD!x`$O4SMc!},,FO2SM!1c20!#6D0QMaO2SMeO2QM2O4Q!#62'!#5o&p!%Fo$QM!}d$fO4SMgO4SM!'4^B!#>F%SMi!zz$^O4Q!#=o9p!&HD$!sU&jQ!#76F!#=^,M4!#7+3k!#7+3k!#7+2lO2SMmO2Q!#<K$SMn!#6l2Q!sO%o!uU9!#6i5l!#6i-SMp!uI+qQ55QM;O4QM<Q!#;E$!}E%HQ!|{%GQ!'-Y0O!%c50MK!%[p+M!%c5$MrQMZ!%X3%Mr!{+-`!sK$KO2!~j&QMZQ7OQMKQ2U!sc$!%X'%!#32%6!%}3'!si+M[Q4!#:e$1!0Wy3!%uh0I!2_+-2SM!49},D!tg$sO!,X~&M\Q5OO3SMtg03>2!t3+!%{,&MtQMs!%{,2R!zI'!z&-MnQ!wY2Mq!#5a5Q!uu&O2!w?2SMu!wB?!#9^3!&457!#9U9!sA?l!#9P2!s$9SM!3Lu4Mw!#9y&w!#8|$xg03?=!%{y+15O1!#9b,v!#9},3Q8KO1SMy!#8A/!tw2!5@x0!tD'zQ2XQMyQMz!tD%{O2SM|!%ng5!#3v&!x^$SM}QMg!%ac$MuO4SM~!w4%!yX8!#=`/!s5-F!21-3!th-N0O2SN1!|G7SN2!#:G0xO2SN3!#:G1M\O2QN3!#:G3x!#:GA!3ML'N4!#:G/xO1QN4!&u;$?i!#:C8!vC,tO2!v@0!v=%!|5+40QMy!s2$!0_b$N5!#3$8!t5,!w$'!sPBN2O2!#<8T?QM>!#9W%<QM=O4Q!#9E1!#<8FO!#<8JO!#<82O!%~A7N6!#<5;N6!#<5=N!#NW9SN!#MD&QMLQM!&vW$N9Q5!'MX0M!&]80N!#M`$!#?E$!#:y&!#:^&p!%9&$!#9U&N:!&#>C!#@@'o!#;t%!#@@&!#O#1!#;Y:!#?l,M_!#;Y2N;!#;Y2N;!#;Y1N<!uE%NO!&#>5!&_>$!u-8!#;P4N<!#;P/N=O!#RW4!#7N%R!#7N,!#?e%Mf!vP%>!|%%I!{>&HQ!'<K9MtQM!4#n$!4Z_7!s+%N9QM}Q!wL'!t&+!+oB%!t%9`QN5QN1g03A5QM[QN!}P$M{!#_V%N0O2O5O4!&r~$\f2QMeQMCQMmQMpQMbg03B>SN?Q12f0O1Q12f1O!4R]&12f2O!4R2%!#bb%2`f3f2O2!s/%1O2O3SN@!#m&%!sI+2f1!sI%2f0O2!sc&2f3O!4S?%!sV%SNAQN!#t?$2f4O!4Ri%!sB%g03B\f2!tJ%f0!4Rh8o2b!u{%oi2p2b!/Su$p!s+$cSNBQ!uM4NApB112o!s+$p!s+$cSNCf0!|8$8!xc'u!#o4%!1`{%1!5]F+g03C@SNDQ1_Q11Q5!073$`!s\$!#3`8f0!#3]Ff!'Qb,5t!#3P3E!#3P<E!#3P<!#3M8!yN&6!v6%!u42uQ1V!'A]%!um/!sZ/!z6'SNFQ!52_+3D^SNGQ1_QNFO!52d%!#6S%!s-$!%/#%NH!#~_+!/j?/JW!#~_0SNI!$#J5!%-W%NJ!sl,T!sl/K!5Oz2NK!$fj+!s`$L!$#%/!/&e,KqO2!sf$!z\,M!$fp+!sb$N!$ID0!/`z%K!5KI$!tG'SNO!$fv+!s]$P!#~s/L!+~m%L!+~m0SNQ!$f|+!s]$R!#~>+L!%Yx-SNS!$g&+!sP$T!sP-!$$_$!sR,U!#wO%!$$r%NV!sL$!%Yj,!,l0%NW!v70!/&|2!$#9%O2QLX!vA/X!$F7+!sl$Y!$&=5!%%#%N!%,s%N!0Bq0SN[!$FJ+!sN$\!$&C5!/iq%N!#{1%N!#{10SN^!$F]+!sN$_!$&I2!/'?%!ve/`!$Fc+!sZ$a!$&O2!,l8$p!$Ff-SNb!$Fi+!s\$c!sV,!,eL%N!,5Q,!0;h%Ne!$&X/!/'p22!/'p'L!-f5,SN!,5Q&!$#y%Ng!$&^5!/IX%N!,5Q%N!2\]0SN!,5Q&!sN'j!$&d5!/jN%Nk!v|&k!v|2l!v|&!sN'm!$&j2!/+6%!v|/!,5[&!/J1%No!$&p2!-eh$!s0$!s\,p!$$-+!s\$!$qw,!/+d%N!$qw,!0;v%Ns!$&y/!/+g22!/+g'L!%5i,SNt!v|&!$$B%Nu!$'#5!/JI%N!+MU%Nv!$'#/SNw!v|&!sN'x!$',5!/k'%N!5X|%N!5X|0SNz!v|&!sN'{!$'32k!$'32SN|!v|&!/Jz%N}!$'92l!$'9'!/,U'SN~!sw&!/KE%O!,_z,!/,[%O!$9a'!%^2S!4UU,6_!%\VCO2Q11Q!4U<$!4U2'_!v5,!%\3%O3f0p+03!,VN$O!&e0~!&e0~!&e025!#;}$QNFp+02!w-$wO3Q5jQ5k!2>z1!#Kq7QQ!#KqIQ!#Kq2Q!#Kq7O4O!#?G:O4!#?GTSO5!#?=4!tL%!#?@4SO6f1!#E6'O5QO6O3f0i2q2E!x@%q!vl-q!$R<%ZQNBQ!#C@'=!t7&HjO2Q!#B|=!vh1!#B_=!#K_1O7O!#K_1O7!#K_0!#Jj-!#B@?Vf!-m}$O!#B38O8!#B3'Q!#B-$O8!#B--NQNHQ!#AR1NJQNKQNLQNMQNNQNOQNPQNQQNRQNSQNTQNUQ!#>7-NWQNXQNYQN[QN\QN^QN_QN`QNaQNbQ!#:p$!#:c$NeQNfQNgQNiQNjQNlQNmQNnQNoQNpQ!#7D$!#77$NsQNtQNuQNwQNxQNzQN{QN|QN}QN~Q!#3p$!v+%O2Q!~4&2op!#xv$!x@$!~4~!~4~!~47O8!wp$!~4?!zG=p+02P!}l3P!#wn7O!-E[3O9!zT?SO:!tS0H!56j$O;!}6/:QO;!wf$B!}0;f4f3fGf>f?fFO>OBi2r3sf!w[%rOBi2s4Heqm!s6$si2t2m!ss%ti2u2W!wS%ui2v2M!w/%vi2w3dW!xJ%wi2x3dS!x]%xi2y4dHP!wo%yi2z9diet_hull!s9$zi2{3dH!3#R${i2|3dH!s@%|i2}3dHa!s3$}i2~4C13!-VT$~i302S!xw$30i312C!tn$31i322C8!s2$!zQ%x!tF%!t9%!t2%!t'%!s|&332C!z9$33i342M!z?$34i352H!zu$35OBOBO!{%%r!s-5!sB5!s+$si362m1!sh$!u&%u!s+$v!s+$wp!tjH73C2!wx$!5S,%~!s2$!ua&!siG!sP$3!s+$!sn%5!ts1!s+$!5ZL$!tmTp!w'+!tl5!tfW!w%=!s-~!s--!s+$!z'%Z!s21012a!~v&5AQ4rO3g03F6!53g%n!#ccD4b!51h&Q4_!52Y$5XQ5Y!4jt$!sP/5RQ4e!50m1!#`]85!'>O/flO2O!-S^&~Q5UO4Q5W!#_-9]!tY%56!5E%%!5CL$O4O4fdQ5HfcQ2Bfe!#]=,3Q!50v9Q5a!v-$!#;L%!50h2b!sC$Q!#Ee%[!s='c!s=%2nQ5d!6Ds'O<!s7$fO!t%+g!sM$SO=!sH%QO=!sH$i!sY'g03FU!506>!#<~$!s+$f!tS&O!$km$`!s+$fQ5l!sy$mO1Q5xQ!5+^1!4Qy%!5+0K!327L6@Q6AQ6BQ6DQ6EQ6GQ6HQ6IQ6JQ6LQ!4}/$!4|z$6OQ6PQ6QQ6SQ6TQ6VQ6WQ6XQ6YQ6[Q!4yN$6]!$qQ&!'tmB!0b<90UQ!&$oUlg00V5SO>Q3l!$q$&6!#J^'!07C92O6!#JvAkp-0Q5mg00V\SO!-ks%f1!#Jq,kf0QO?fQO!$PY~!$PY~!$PY6!#4#5!#E#%an0112701!5Aj$f0!%=t%!sL%7OBQ2]g03G6fiQ2df!,j;%O@!#Rc$f!,j8/1V!6-D%O!#_J0OA!#`81!sM&SOB!sm&!,HN%2v!s^1CQ2m!6/_&OD!#\n'f!,HF,2r!6,d%O2Q2u!#Tl,OEQ2s!6-R&OF!#\e/!6,n$YQ2!,HM0SOGQ2w!6-;&OH!#\U1!6,X%SOI!#TV$OI!#TV0OJQ2z!sK+K!#\O,|!#TI-OLQ2{!59+&O!%k?-}fr!sL,NQ2r!6-;&OO!~`$!-8p%!6,R&OP!v0,v!v00v!v0'3!,fS,SOQQ2s!6,Q&OR!v0&7jQ1YQ36!v$2SQ2w!6,?&OT!v$0!4]y$EQ7!#[L1OUQ2z!4^F&OV!uO,3=!uv0WQ2{!6,<&OX!sM->fz!sL,YQ7lQ11Q7m!ul&!6+R$SOZ!#^h'fz!#^e-!6+0%O2Q3B!ul/[Q2s!6+n&O\!#^_/!6+:$YQ3D!#^R0O]Q2w!6+_&O^!#^O1!6+-%SO!%GK%O_!u~2`Q2z!sK+a!#]m+3E!u~0bQ2{!6+S&Oc!sM-Ff~!sL,dQ2r!6+i&OeQ!#Z-&1!,%>%OfQ!#^+&1!-3v%Og!/B&/A!#^+1!6'U%O2Q3J!vF/h!#^+$!6+A&Oi!#^+/!6'_$YQ3L!#]w0Oj!#]w$1!,gg%Ok!/B%5!,gV%O!2RW%O!2RW0SOm!#]w$!sN+n!#]C+3M!vR0o!#]m$!6'r&Op!sP-Np!2Xu-SO!,p;%1!,HH%O!,p;+1!,%v%O!0vF$!#]cV!6#U-s!#]cB!t1$Y!544&6b!tp%!%Mk,1Kfc!#9g~!#9g~!#9g2QO@Q!#8@1OBQOCQODQOEQOFQOGQOHQOJQOKQOLQOMQONQ!#5:-OPQOQQORQOSQOTQOUQOVQOWQOXQ!~v2OZQO[QO\QO]QO^QO`QOaQObQOcQOdQ!|>%!|1%OgQOhQOiQOjQOkQOmQOnQOoQOpQOqQ!y3%!x~,!y+83W!y~$!s+%XQ11f3O2f2!#A@&O4f!#AL'O4!yWD!0R4V!+7k$!603$6O2SOt!%Ua&!6,[A<H!zm0O8Q!6-4_eQ!#Bw-SOu!sualQ3mQ!uBL!6/?+QOu!6,t&!0S;G384__x3pB0138!xV-EQ1Xf2O2SOvQ2eQO!#?m/!#9b%1Q1XO3!}}&4O2Q3{!s@&4!#4P,!s+8!%6}/38!~P&p+01LfFfMfbfcffO!#RE$!#]{~!#]{~!#]{+3O6!#RS/!#UQ,!#Tm%Z!#R:%fQ2:Q2;fZQ2N!6#[+Q2O!#Q+%bO2!6Z,0fMQ1t!6#P+Q1rfGfFfEfDfCfBfAOOf\!sb%g03HBO2f[Q2Bf]!#P{-ei391K!xq$9!s+$!#O/$~!s2$7!s+$2!s+$1!s+$4i3:3B1R!s3$:i3;3B0!s3%;i3<3PVI!s3$<i3=3SO!s@%=i3>3PVS!s3$>i3?3PV8!s3$?i3@3PV!tA$3@i3A3SP!s@%Ai3B3SPB!s3$Bi3C3SP!sM%Ci3D3x!t]&Di3E3x!u&%3Ei3F3x2!u=%Fi3G3x2!st%Gi3H3x2!uE%Hi3I3x26!s3$Ii3J3x25!s3$Ji3K3x2!{w%Ki3L3x2!us%Li3M3x2!tC%Mi3N3x2!tC%Ni3O3x1!tC%Oi3P3x1!t6%Pi3Q3x1!t6%Qi3R3x1!t6%Ri3S3x14!s3$Si3T3x1!tC%Ti3U3x1!tC%Ui3V3x1!tC%Vi3W3x1!tC%Wi3X2x!t5%Xi3Y2x!t4%Yi3Z2x!t3%Zi3[2x!t2%[i3\2!~G&\i3]2!685$3]i3^2fc!s2$^i3_1F!s1$_pB012bi3`3w2!sh%`i3a2w!vl%ai3b2w!tX%!1QA$pi3c2b!s8%ci3d4sout!s4$di3e2pv!s2$ei3f2SP!s2$fi3g1Q!s1$go").
Qed.

(** +0x868: back from dsl_u8 (a0 = the u16's low byte): s1 := it ; dsl_u8(V) (the high byte) *)
Lemma u4_s5 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8D) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_U8C, P_U4_RET_U8D, P_U4_U8 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x874: back from dsl_u8 (a0 = the high byte, s1 = the low byte): u = lo + 256 hi ; oc = u mod 16385 into s4
    (the inlined dsl_bounded(V, 16384)) ; avail_out := oc ; deflateParams(s, level, strategy)  (11-15 dp_s3b's tail + dp_s3c) *)
Lemma u4_s6 : forall (Q : machine_state -> Prop) (pv c0 c1 : Z) (lvw stw w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 112 <= 2^64 -> 0 <= c0 < 256 -> 0 <= c1 < 256 -> mem_inv psegs m -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall m' (w20 : word), w20 = Z_to_bv 64 ((c0 + 256 * c1) mod 16385) ->
     munch [(pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (pv + 32) [C4 w20] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_PARAMS) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 c0) (Z_to_bv 64 pv) lvw stw x13 x14 x15 x16 x17
                      stw lvw w20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_PARAMSF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 c0) (Z_to_bv 64 c1) x11 x12 x13 x14 x15 x16 x17
                   stw lvw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8D) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVH C0R C1R MI C32 K. unfold P_U4_RET_U8D, P_U4_RET_PARAMS, P_U4_PARAMSF in *.
  pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sllw a0,a0,8 ; lui a1,0x10 ; or a0,a0,s1 ; addw a1,a1,-3 ; mul ; srlw ; srl ; sll ; or ; subw ; sll 48 ; srl s4 48 *)
  do 12 zstep.
  (* s4 is (lo + 256 hi) mod 16385: mod16385_clang (symbolic); the 65536-pair enumeration only if its form does not match *)
  first [ rewrite (mod16385_clang4 c0 c1) by lia
        | idtac "u4_s6: mod16385_clang4 did not match" ].
  (* sw s4,32(s0) ; mv a0,s0 ; mv a1,s3 ; mv a2,s2 ; jal deflateParams *)
  do 5 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into C32' end | idtac "noC32"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"]
  end.
  eapply K; [| exact MU'| exact WM'| exact MI'| exact C32'].
  first [ reflexivity | enum2_bv4 c0 c1 256 256 ].
Qed.

(** +0x8b8: back from deflateParams (a0 = rc): s1 := rc ; deflatePending(s, &pend, &bits)  (11-15 dp_s4) *)
Lemma u4_s7 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 (SP + 1204)) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_PENDING) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_PARAMS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_PARAMS, P_U4_RET_PEND, P_U4_PENDING in *.
  (* mv s1,a0 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ; jal deflatePending *)
  do 5 zstep. exact K.
Qed.

(** +0x8cc: back from deflatePending: a5 := pend ; a6 := bits (32-bit loads from the locals) ; the note's arguments ;
    jal dsl_note (six register arguments, no stack word)  (11-15 dp_s5) *)
Lemma u4_s8 : forall (Q : machine_state -> Prop) (SP pend bits : Z) (lvw stw rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m (SP + 1204) [C4 (Z_to_bv 64 bits)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_U4_FMT)
                   lvw stw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits)) x17
                   stw lvw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw x10 x11 x12 x13 x14 x15 x16 x17
                   stw lvw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_PEND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PR BR MI FP FB K. unfold P_U4_RET_PEND, P_U4_RET_NOTE, P_U4_NOTE, P_U4_FMT in *.
  (* lw a5,1152(sp) ; lw a6,1204(sp) ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s3 ; mv a3,s2 ; mv a4,s1 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** +0x8f0: back from the note: avail_out < oc -> dsl_report(V, "  out", rc, sc_out, oc - avail_out) | + 0x914  (11-15 dp_s6) *)
Lemma u4_s9 : forall (Q : machine_state -> Prop) (SP pv oc ao sout : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= ao <= oc -> oc < 2^31 -> 0 <= sout < 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (oc <= ao ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw (Z_to_bv 64 ao) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_MSG) fc None m (seg_rom psegs))) ->
  (ao < oc ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_U4_OUT)
                      rcw (Z_to_bv 64 sout) (Z_to_bv 64 (oc - ao)) x15 x16 x17
                      x18 x19 (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_REPORT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AOR OCR SOR PV0 PVH MI C32 SO KS KR.
  unfold P_U4_RET_NOTE, P_U4_MSG, P_U4_OUT, P_U4_REPORT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* lw a0,32(s0) ; bgeu a0,s4 *)
  zstep. rewrite (sx32_small ao) by lia.
  zstep.
  destruct (Z_le_gt_dec oc ao) as [GE|LT].
  - br_t B0. try clear B0. apply KS. exact GE.
  - br_f B0. try clear B0.
    (* ld a3,16(s8) ; subw a4,s4,a0 ; auipc a0 ; add a1,a0,"  out" ; add a0,sp,504 ; mv a2,s1 ; jal dsl_report *)
    do 7 zstep. rewrite (swrap32_id (oc - ao)) by lia.
    apply KR; lia.
Qed.

(** +0x914: note_msg(V, s)  (11-15 dp_s7) *)
Lemma u4_s10 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_NOTE_MSG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_MSG, P_U4_RET_MSG, P_U4_NOTE_MSG in *.
  (* add a0,sp,504 ; mv a1,s0 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x920: back from note_msg: next_out := 0 ; avail_out := 0 ; s10 := (rc != 0) ; j + 0x18a8 ; s11 := 1 ; s6 := &V.h[0] ;
    s7 := 255 ; s4 := 8 ; s3 := band B's FNV basis (224(sp)) ; j + 0x2944: the shared tail  (11-15 dp_s8) *)
Lemma u4_s11 : forall (Q : machine_state -> Prop) (SP pv rcv : Z) (w24 w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> -2^31 <= rcv < 2^31 -> 0 < pv -> pv + 112 <= SP -> mem_inv psegs m ->
  rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] ->
  (forall m', munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + 696)) (Z_to_bv 64 255) x24 x25
                      (Z_to_bv 64 (if rcv =? 0 then 0 else 1)) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 RR PV0 PVS MI C24 C32 C224 K. unfold P_U4_RET_MSG, P_ACCT, P_FNV_BASIS in *.
  pose proof (munch_refl [(pv + 24, pv + 32); (pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,24(s0) ; sw zero,32(s0) ; snez s10,s1 *)
  zstep. zstep. zstep.
  rewrite ?(snez_mod4 rcv RR), ?(snez_land4 rcv RR).
  (* j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 *)
  do 7 zstep.
  eapply K; eassumption.
Qed.
(* ===================================================================== *)
(** ** small pure facts (RULING      restated under their 11-15 names)   *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/PA_fr_lib.v l.105) *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** (11-15 D17b/DP/Sp/P_arm_lib.v l.76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v l.127) *)
Lemma implMD_pure_bind : forall {A B} (f : DS -> A * DS) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (fst (f d)) (snd (f d))) st Q ms -> implM psegs (bindD (pureD f) k d) st Q ms.
Proof.
  intros A B f k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
  - apply implMD_pure. destruct (f d). apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.125, l.133) *)
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.55-97, l.101, l.111) *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].


(** [hd_get] reads the driver's header table: no machine step (A11P.implMD_hd_getP, restated) *)
Lemma implMD_hd_get11 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
(* ===================================================================== *)
(** ** frame facts (              's restatements of the 11-15 lemmas, word for word; then arm 4's window W4) *)
(* ===================================================================== *)
Section FrU4.
Context {rc : runConstT}.
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.
Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.
(** (11-15 D17b/DP/Sp/P_fr_lib.v l.211) *)
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.
  (** (11-15 D17b/DP/Sp/PA_lib.v l.49 implMD_run_bind) D-monad stepping by a run equation *)
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.

  Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
    dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
    dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
  Proof.
    intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
    apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
  Qed.

  (** (11-15 D17b/DslSpec/ArmGrowP.v l.48 hstore_mf0) the frame half of an hstore *)
(** hn | DEF_USED stays a u64 (Orig/DP/Sp/P_a10.lor256_u64P, restated: that text has no product in the trial tree) *)
Lemma lor256_u64_4 : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h Hh. assert (N0 : 0 <= Z.lor h 256) by (apply Z.lor_nonneg; lia). split; [exact N0|].
  assert (P0 : 0 < Z.lor h 256).
  { destruct (Z.eq_dec (Z.lor h 256) 0) as [E|NE]; [| lia]. exfalso. apply Z.lor_eq_0_iff in E. lia. }
  apply (proj2 (Z.log2_lt_pow2 (Z.lor h 256) 64 P0)).
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec h 0) as [->|NH]; [cbn; lia|]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
  - cbn. lia.
Qed.

(** the window an arm-4 piece may write at / above SPF: [SPF + P_S_OFF, SPF + P_SAVES_OFF) = the hn word and the line band,
    V, the locals (pend @ +1152, bits @ +1204): winArmP's fourth band (the 11-15 P_infO_lib.v l.145 W17's role, arm 4's
    writes) *)
Definition W4 (F : actxP) (a : Z) : Prop := ac_sp F + P_S_OFF <= a < ac_sp F + P_SAVES_OFF.
Lemma winVP_W4 : forall F a, winVP F a -> W4 F a.
Proof. intros F a H. unfold winVP, W4, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.
Lemma W4_arm : forall F a, W4 F a -> winArmP F a.
Proof. intros F a H. unfold W4, winArmP in *. right; right; right. exact H. Qed.

(** pscratch back from the three untouched bands, the line band and the locals band (11-15 P_infO_lib.v l.288 pscratch_W17's
    role, with the locals band in the window) *)
Lemma pscratch_W4 : forall F m m' scr sc2 sc3,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> presP F (W4 F) m m' ->
  (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) ->
  (exists loc, rw_cells psegs m' (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) -> pscratch F m'.
Proof.
  intros F m m' scr sc2 sc3 AOK S0 S0b S0c PR S1 S2. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [| split; [| split; [exact S1| exact S2]]]].
  - exists scr. eapply (rw_cells_presP_keepO F (W4 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W4, P_S_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
  - exists sc2. eapply (rw_cells_presP_keepO F (W4 F) m m'); [exact S0b| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W4, P_S_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
  - exists sc3. eapply (rw_cells_presP_keepO F (W4 F) m m'); [exact S0c| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W4, P_S_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
Qed.

(** the line band from the hn word and the rest (         's hn_band_of_parts with arm 4's C8 hn word) *)
Lemma hn_band8 : forall F m (w : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + 264) [C8 w] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m w h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + 264) ([] ++ [C8 w; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. unfold P_S_OFF. exact Y.
Qed.

(** the locals band from its five parts: pend @ +1152, [+1156, +1160), [+1160, +1200), [+1200, +1204), bits @ +1204 *)
Lemma loc_band_of_parts : forall F m (p0 p1 b0 b1 : word) (mid : list byte),
  rw_cells psegs m (ac_sp F + 1152) [C4 p0] -> rw_cells psegs m (ac_sp F + 1156) [C4 p1; CB 40 mid; C4 b0] ->
  rw_cells psegs m (ac_sp F + 1204) [C4 b1] ->
  exists loc, rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc].
Proof.
  intros F m p0 p1 b0 b1 mid W0 WM W1.
  assert (X : rw_cells psegs m (ac_sp F + 1152) ([] ++ [C4 p0; C4 p1; CB 40 mid; C4 b0; C4 b1] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W0|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 1152 + Z.of_nat 4) with (ac_sp F + 1156) by lia.
    apply (proj2 (rw_cells_app psegs _ _ [_; _; _] _)). split; [exact WM|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 1156 + Z.of_nat 48) with (ac_sp F + 1204) by lia. exact W1. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. unfold P_LOCALS_OFF. exact Y.
Qed.

(** stores inside W4 keep everything outside W4 (11-15 P_infO_lib.v l.264 presP_armS, for a list of intervals) *)
Lemma presP_armW4 : forall F st L m m' W,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF) W -> presP F (W4 F) m m'.
Proof.
  intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB).
  pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  assert (NW : ~ (ac_sp F + P_S_OFF <= a < ac_sp F + P_SAVES_OFF)).
  { unfold pclient, W4, plib_w, PRELRO_LO, GLOBALS_TOP, P_S_OFF, P_SAVES_OFF, ARM_STACK_P in *.
    destruct HC as [[X1 X2]|[HC|[HC _]]].
    - exact X2.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      lia.
    - lia. }
  clear - FW NW. induction FW as [|[l h] W' X FW' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X.
  split; [intros R; apply NW; lia| exact IH].
Qed.


(** the constant bands across a store into the line band (11-15 PA_minv.v l.138 pconsts_transport, over the three UBSan bands) *)
Lemma pconsts_transport : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BANDC_OFF) 16 -> disjoint_from W (ac_sp F + P_BAND_OFF) 48 -> disjoint_from W (ac_sp F + P_BANDB_OFF) 112 ->
  PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & B1 & B2 & B3) MU WM D1 D2 D3. exists af, rp. unfold PCONSTS in *.
  split; [| split].
  - eapply rw_cells_transport; [exact B1| exact MU| exact WM|]. exact D1.
  - eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. exact D2.
  - eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. exact D3.
Qed.
End FrU4.

(* the operand reads on the model side (    / sibling text):          's src/U_A19_proof.v Section Reads (u8_pre_ofA = 11-15
   D17b/DP/Sp/PA_lib.v l.73 over the r2 UBSan vocabulary; u8D_cases, vm_rel_pc, vm_rel_pc0, u8_step), word for word but
   for its local name u19_v1 c written out as set_pc c (u8_pc c) *)
Section Reads.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** (11-15 D17b/DP/Sp/PA_lib.v l.73 u8_pre_ofA, over the r2 UBSan vocabulary) the operand-read precondition from the
      opened invariant *)
  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.

  (** the model's u8D in its two cases *)
  Lemma u8D_cases : forall (d : DS),
    (d_fe d <= d_pc d /\ u8D d = (0, d)) \/ (d_pc d < d_fe d /\ u8D d = (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).
  Proof. intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); [left| right]; split; auto; lia. Qed.

  (** vm_rel across a cursor move on both sides *)
  Lemma vm_rel_pc : forall PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
  Proof.
    intros PAY CFG d c x R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc
         d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr
         d_last_rc d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_rng d_live d_h d_bits d_nbits sd_pc].
    repeat split; assumption.
  Qed.

  Lemma vm_rel_pc0 : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG d (set_pc c (d_pc d)).
  Proof.
    intros PAY CFG d c R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc].
    repeat split; assumption || reflexivity.
  Qed.

  (** one dsl_u8 on the model side against V's cell record: the byte, the relation, dinv, the graded frame, the kept fields *)
  Lemma u8_step : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> dinv d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (u8D d)) (set_pc c (u8_pc c)) /\ dinv (snd (u8D d)) /\ mf 0 d (snd (u8D d))
    /\ d_arena (snd (u8D d)) = d_arena d /\ d_h (snd (u8D d)) = d_h d /\ d_t (snd (u8D d)) = d_t d
    /\ d_blocks (snd (u8D d)) = d_blocks d /\ d_prog (snd (u8D d)) = d_prog d /\ d_cfg (snd (u8D d)) = d_cfg d
    /\ d_sched32 (snd (u8D d)) = d_sched32 d /\ d_alloc_n (snd (u8D d)) = d_alloc_n d /\ d_out_bytes (snd (u8D d)) = d_out_bytes d.
  Proof.
    intros PAY CFG d c R DI. pose proof (di_wf _ DI) as W. pose proof (vw_cur _ W) as CUR. pose proof (vw_prog _ W) as FB.
    pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    unfold u8_val, u8_pc. rewrite E3, E5.
    destruct (u8D_cases d) as [[LE EU]|[LT EU]]; rewrite EU; cbn [fst snd].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [apply vm_rel_pc0; exact R|]. split; [exact DI|]. split; [apply mf_refl; lia|].
      repeat split; reflexivity.
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia).
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|]. split; [apply vm_rel_pc; exact R|].
      split.
      { destruct DI as [W' L A H00 HB HI]. destruct W'. destruct d; cbn in *.
        constructor; [constructor| | | | |]; cbn in *; try assumption; lia. }
      split; [destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity|].
      repeat split; reflexivity.
  Qed.
End Reads.
(* ===================================================================== *)
(** ** arm 4, r2 UBSan                                                    *)
(* ===================================================================== *)
(* ===================================================================== *)
(** **           (for            , the     's        help): the tail's small facts (     restated, 11-15 sources named) *)
(* ===================================================================== *)
(** (11-15 D17b/DslSpec/ArmGrowP.v l.48 hstore_mf0) the frame half of an hstore *)
Lemma hstore_mf0_4 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** (11-15 D17b/DP/Sp/P_dquery.v l.106 pend_cells11) deflatePending's two cells hold the model's values on every path *)
Lemma pend_cells4 : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

(** (11-15 D17b/DP/Sp/P_dquery.v l.88, l.97) %u / %d of a sign-extended 32-bit value read its low 32 bits *)
Lemma sx32_u32_low4 : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.
Lemma sx32_i32_low4 : forall b, -2^31 <= b < 2^31 -> bv_unsigned (sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

(** (11-15 D17b/DP/Sp/P_dparams.v l.238-257) the note's line, dsl.c "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n", stated on
    the model's own text (no new definition) *)
Lemma zline_dparams4 : forall lvl st rc pend bits,
  -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  renders ZF_def_params_lvl [PA_i lvl; PA_i st; PA_i rc; PA_u pend; PA_i bits]
    (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
     ++ s" bits=" ++ sdecZ bits ++ nl).
Proof. intros. unfold nl. pp_zline. Qed.
Lemma dparams_line4_len : forall lvl st rc pend bits,
  1 <= zlength (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
                ++ s" bits=" ++ sdecZ bits ++ nl) <= 239.
Proof.
  intros. unfold zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length lvl) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length st) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length rc) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.udecZ_length pend) as L4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length bits) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ lvl). generalize dependent (sdecZ st). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ bits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dparams_line4_bytes : forall lvl st rc pend bits,
  Forall (fun ch => 0 <= ch < 256) (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend="
                                    ++ udecZ pend ++ s" bits=" ++ sdecZ bits ++ nl).
Proof.
  intros. unfold nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the D-state after a note (du/note_siteG_r2's vnote_d_r2 = D17b/DU/Tr2/Sp/PA_model.vnote_d): its counters and its table
    (         's vnote_d_r2_pcfe; 11-15 P_infO_lib.v l.119 vnote_d_pcfeO) *)
Lemma vnote_d_pcfe4 : forall fold l (d : DS),
  d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l
  /\ d_h (vnote_d_r2 fold l d) = d_h d.
Proof.
  intros fold l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d.
  destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; cbn; repeat split; reflexivity.
Qed.
Lemma pws_vnote4 : forall fold l v n e, pws (vnote_vmc_f_r2 fold l v n e) = pws v.
Proof. intros fold l v n e. unfold pws, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.P_vnote.vnote_vmc_f. destruct v; reflexivity. Qed.
Section HelpU4.
Context {rc : runConstT}.
(** the window of the tail's stack writes from m5 on: V and the two locals deflatePending writes (pend @ +1152, bits @ +1204) *)
Definition W4V (F : actxP) (a : Z) : Prop :=
  winVP F a \/ (ac_sp F + 1152 <= a < ac_sp F + 1156) \/ (ac_sp F + 1204 <= a < ac_sp F + 1208).
Lemma W4V_W4 : forall F a, W4V F a -> W4 F a.
Proof. intros F a [X|[X|X]]; unfold winVP, W4, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.
(** a library block is apart from every caller block (RHEAP: ids distinct, ranges disjoint;          's presP_heap_strmO core) *)
Lemma heap_not_client4 : forall F st (LA LBL : list block) m b,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> In b (lib_arena LA) ->
  forall a, blk_addr b <= a < blk_addr b + blk_size b -> ~ in_block (ac_lb F) a.
Proof.
  intros F st LA LBL m b HP Hb a Ha (b' & Hb' & Hr).
  assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
  assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb').
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (NE : blk_id b' <> blk_id b).
  { exact (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b' b ND Hb' ltac:(apply in_or_app; left; apply In_lib_arena; exact Hb)). }
  destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b' b HP Hb'L INb NE); lia.
Qed.
(** stores confined to a non-client range below ATOP and outside the image keep presP for ANY window (         's
    presP_heap_strmO, for a list of intervals) *)
Lemma presP_outside4 : forall F m m' (W : Z -> Prop) lo hi (IV : list (Z * Z)),
  pactx_ok F -> (forall a, lo <= a < hi -> ~ in_block (ac_lb F) a) -> hi <= ATOP -> (hi <= 65536 \/ 458752 <= lo) ->
  Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) IV ->
  munch IV m m' -> wmono psegs m m' -> presP F W m m'.
Proof.
  intros F m m' W lo hi IV AOK NLB HT HI FI MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
  assert (NB : ~ (lo <= a < hi)).
  { intros Hin. unfold pclient in HC. destruct HC as [[HS _]|[HC|[HC _]]].
    - lia.
    - exact (NLB a Hin HC).
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia. }
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  clear - FI NB. induction FI as [|[l h] IV' X FI' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X.
  split; [intros R; apply NB; lia| exact IH].
Qed.
(** stack stores at/above SPF inside a window W keep presP for W (presP_armW4 for any window) *)
Lemma presP_stackwin4 : forall F st L m m' (W : Z -> Prop) (IV : list (Z * Z)),
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F ->
  Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> W a) IV ->
  munch IV m m' -> wmono psegs m m' -> presP F W m m'.
Proof.
  intros F st L m m' W IV HP AOK FI MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. clear MU WM.
  induction FI as [|[l h] IV' X FI' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X. destruct X as (X1 & X3).
  split; [| exact IH].
  intros R. unfold pclient in HC. destruct HC as [[HS NW]|[HC|[HC _]]].
  - exact (NW (X3 a R)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
  - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
Qed.
(** band B's tenth word (SPF + 152 + 72 = SPF + 224) is the FNV basis (D17b/DU/Tr2/PSpFrame.const_cellsB) *)
Lemma fnv_cell4 : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & _ & _ & BB). unfold const_cellsB in BB.
  pose proof (proj1 (rw_cells_app psegs _ _ [_; _; _; _; _; _; _; _; _] _) BB) as [_ BR]. cbn [cells_size csize Nat.add] in BR.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) BR) as [BF _].
  replace (ac_sp F + P_BANDB_OFF + Z.of_nat 72) with (ac_sp F + 224) in BF by (unfold P_BANDB_OFF; lia). exact BF.
Qed.
End HelpU4.

(** note_msg's line is at most one clipped line (         's nm_line_r2_len; 11-15 P_dparams.v l.259) *)
Lemma nm_line4_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.
Section ArmU4.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : MEM -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the arm_machP fields the proof uses (D17b/DU/Tr2/ArmStmtP.arm_machP lr_frame, lr_vm, lr_zstrm), over the free
      librep; 11-15: LR_FRAME / LR_VM (P_dparams.v l.345-346, Let-bound from LibRepP), def_slot_lowO's footprint (l.822) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (**      lr_kinds and lr_hp_some (the hset site's FIRST premise and its hp fact; 11-15 LibRepP.lux_* through LIBX) *)
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  (**      towrite (the note / report sites); 11-15 TW (P_dparams.v l.311) *)
  Hypothesis TW : towrite_stmt.
  (** R4 /      the r2 model op (         's ZArmsGen.op_def_params_r2 = dsl.c fa6ddf48 l.897-930: the 11-15 op_def_params
      without the three refusals D2 / 14x / C1, which r2 does not make; z_stepD_all dispatches 4 to it); 11-15 Z4
      (P_dparams.v l.343) *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.
  (** R3 /     sites (sites/du) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.          (* 11-15 WD l.316 *)
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.                                   (* 11-15 DU A_hset.hset_siteA; plain: the inline scan *)
  Hypothesis deflateParams_siteO_r2 : deflateParams_siteO_r2_stmt librep hp.          (* 11-15 ZD2 l.314 + l.821-979 *)
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.        (* 11-15 ZD l.313 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                      (* 11-15 A_noteGO.note_siteG *)
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.                                (* 11-15 A_reportGO.report_siteGP *)
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.                              (* 11-15 PA_notemsg.note_msg_siteO *)
  Hypothesis minvc_reframe_r2 : minvc_reframe_r2_stmt librep hp.                      (* 11-15 PA_fr_lib.minvc_reframe *)
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.                  (* 11-15 A_sitesHP.minvc_reframe_h *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.              (* 11-15 tail_generic + ACCT l.347 *)
  (**     librep theme facts (sites/du) *)
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.          (* 11-15 SDC l.323 *)
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.          (* 11-15 SDCF l.324 *)
  Hypothesis LibRepCur_def_rdi_r2 : LibRepCur_def_rdi_r2_stmt librep hp.              (* 11-15 SREP_DEF_RDI_P l.320 *)
  Hypothesis LibRepCur_def_align_r2 : LibRepCur_def_align_r2_stmt librep hp.          (* 11-15 DU A4_head.a4_s4's pv mod 8 *)
  Hypothesis LR_DEF_HN_SET : LR_DEF_HN_SET_stmt librep.                               (* 11-15 lrx_set_n4 l.357 *)
  (* the block fact dsk_blk of want_def's stream comes from the budget pre by the image-free 11-15 D17b/DslSpec/BlkSite.v
     (want_def_site_blk_pre l.53, built in      ), as the 11-15 UBSan arm 4 (package D17b/DU/Sp/A4.v l.1-21): no hypothesis *)
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.                                     (* 11-15 SREP_DEF_ZS_P l.329, msg cell *)
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.                             (* 11-15 LUX_WORDS4 l.350 *)

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the relation over stores inside [lo, SPF + P_SAVES_OFF) (the locals band included):          's minvc_stepA (its
      published proof         , l.875-920: Tr2/Pf/P_fr_lib.minv_reframe's proof with that bound and the cell record kept), over
      the r2 UBSan vocabulary and       's built D17b/DU/Tr2/Sp/P_fr_lib frame lemmas (qualified;    's one P_fr_lib); 11-15 source
      D17b/DP/Sp/P_dquery.v l.164-219 minvc_step1240, whose name it keeps (   ). *)
  Lemma minvc_step1240 : forall F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MINVC F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> P_fr_lib.wbelow W (ac_lo F) (ac_sp F + P_SAVES_OFF) -> mem_inv psegs m' ->
    stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVC F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (P_fr_lib.arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (P_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply P_fr_lib.wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply P_fr_lib.allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply P_fr_lib.stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (P_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (P_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply P_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply P_fr_lib.stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply P_fr_lib.prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (**           (the     's        help): the arm's last piece, the same for both output branches, from +0x914 (note_msg) to the
      shared tail: note_msg (the DU site; LR_DEF_MSG's msg cell), ret (rc_okZ rc): +0x920 the out cursors cleared
      (LibRepCur_def_frame_r2), the loop registers, j +0x2944, the accounting (acct_post_generic_r2). A named lemma so that
      U_A04_core's Qed checks it once (     (4)). *)
  Lemma u4_tail_msg : forall (F : actxP) (d : DS) (m m5 m12 : MEM) (slot : N) (zr : ZRet) (ds' : deflate_state)
      (hnv pv pend pbits k Az tz : Z) (scr sc2 sc3 h2 lo1 : list byte) (hw j1 j2 : word)
      (dX : DS) (stX : PState) (mX : MEM) (cX : vmc)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 : word) (FRX : bvmap 5 word) (fcX : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    (slot < 16)%N -> -2^31 <= zr_rc zr < 2^31 ->
    0 < pv -> pv + 112 <= ATOP -> Az + 16 <= pv -> pv + 112 <= Az + tz -> Az + tz <= ATOP -> (Az + tz <= 65536 \/ 458752 <= Az) ->
    (forall a, Az <= a < Az + tz -> ~ in_block (ac_lb F) a) ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    presP F (W4 F) m m5 ->
    rw_cells psegs m5 (ac_sp F + 264) [C8 hw] -> rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2] ->
    rw_cells psegs m5 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2] ->
    rw_cells psegs m12 (ac_sp F + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m12 (ac_sp F + 1204) [C4 (Z_to_bv 64 pbits)] ->
    presP F (W4V F) m5 mX -> presP F (winVP F) m12 mX ->
    MINVC F dX stX mX cX -> dinv dX -> mf k d dX -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX -> d_pc dX <= d_fe dX ->
    d_out_bytes dX + 239 < 2^63 ->
    nthN slot (d_h dX) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} ->
    nthN slot (pws cX) 0 = pv -> frm0 fcX ->
    evt psegs (fun ms' => implM psegs ((ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; ret (rc_okZ (zr_rc zr))) dX) stX
                  (fun (r : Z * DS) (st' : PState) (ms'0 : machine_state) =>
                     implM psegs (accountD (Z.of_N 4) (fst r) (snd r)) st'
                       (arm_postP librep hp F 4%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr))
               x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 (Z.of_N 4)) x22 x23 (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 x27 x28 x29 x30 x31)
          FRX (Z_to_bv 64 P_U4_MSG) fcX None mX (seg_rom psegs)).
  Proof.
    intros F d m m5 m12 slot zr ds' hnv pv pend pbits k Az tz scr sc2 sc3 h2 lo1 hw j1 j2 dX stX mX cX
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 FRX fcX
           AOK NOK NLE NSK SLT RCR PVP' PVT Z1 Z2 R4z R5z NLB SB0 SB0b SB0c PR05 HN5 SH2_5 LM_5 LP12 LB12 PR5X PR12X
           MCX DIX MFX K0 KAO PCX OBX NTHX PWSX FRMX.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in NTHX.
        (* ==== +0x914: note_msg(V, s) (the DU site; LR_DEF_MSG gives the stream's msg cell) ==== *)
    pose proof MCX as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY
                         & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct (LR_DEF_MSG mX dX (pws cX) LA LBL slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) LR SLT NTHX) as (ma & ZM & MSG & PV8).
    rewrite PWSX in MSG, PV8.
    eapply (u4_s10 _ (ac_sp F) pv mX FRX fcX); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F dX stX mX cX (zr_strm zr) pv ma);
        [ exact AOK | exact MCX | exact ZM | exact MSG | exact PV8 | clear - PVP'; lia | clear - Z2 R4z CE; lia
        | clear - OBX; lia | exact FRMX ]. }
    cbv beta. intros [] dy sty msy POY.
    destruct POY as (o0y & o1y & o2y & q0y & q1y & q2y & q3y & q4y & q5y & q6y & q7y & o3y & o4y & o5y
                        & o6y & FRY & fcy & my & -> & FRMY & EdY & MCY & FRcY & PRY & MUY & WMY).
    cbn [snd] in EdY. subst dy. cbn [snd] in MCY.
    set (ly := nm_lineP_r2 (zr_strm zr)).
    assert (LLY : zlength ly <= 239) by (subst ly; apply nm_line4_len).
    pose proof (vnote_d_pcfe4 true ly dX) as (PY & FY & OY & HY).
    assert (DIY : dinv (vnote_d_r2 true ly dX)) by (apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_dinv; [exact LLY| clear - OBX; lia| exact DIX]).
    assert (MFY : mf (k + 1) d (vnote_d_r2 true ly dX)).
    { eapply mf_trans; [exact MFX| apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_mf; [exact LLY| exact PCX]| lia| lia]. }
    set (dy := vnote_d_r2 true ly dX).
    set (cy := vnote_vmc_f_r2 true ly cX (zlength ly) (vnote_emitted_r2 cX (zlength ly))).
    assert (PWSY : nthN slot (pws cy) 0 = pv) by (subst cy; rewrite pws_vnote4; exact PWSX).
    assert (NTHY : nthN slot (d_h dy) h_empty = e2) by (subst dy; rewrite HY; exact NTHX).
    assert (HPSY : h_p (nthN slot (d_h dy) h_empty) = Some (ZO_def (zr_strm zr) ds')) by (rewrite NTHY; reflexivity).
    rewrite (ret_pc_even P_U4_RET_MSG) by (unfold P_U4_RET_MSG; cbn; lia).
    (* ==== ret (rc_okZ rc): +0x920 the out cursors cleared, the loop registers, j +0x2944 (the shared tail) ==== *)
    apply implMD_ret.
    pose proof MCY as (LAy & LBLy & errvy & Vy & RELy & WFy & BANDy & CHy & SCRy & HPy & LRy & AEFy & SOy
                          & PAYy & CFGy & IB1y & IB2y & IB3y & ERRy & UPy & URy & MEMIy & STy & AUXy).
    destruct (LibRepCur_def_cells_r2 F dy sty my cy slot (zr_strm zr) ds' AOK MCY SLT HPSY)
      as (_ & _ & niy & aiy & noy & aoy & CNIY & CAIY & CNOY & CAOY).
    rewrite PWSY in CNIY, CAIY, CNOY, CAOY. rewrite Z.add_0_r in CNIY.
    (* band B's FNV basis word at SPF + 224 *)
    assert (FNVY : rw_cells psegs my (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)]) by (eapply fnv_cell4; exact BANDy).
    eapply (u4_s11 _ (ac_sp F) pv (zr_rc zr) noy aoy my FRY fcy);
      [ clear - CE AL ALO; lia | clear - AAB AB47; lia | clear - A16; Z.div_mod_to_equations; lia | exact RCR | exact PVP'
      | clear - PVT CE AL ALO; lia | exact MEMIy | exact CNOY | exact CAOY | exact FNVY | ].
    intros mz MUZ WMZ MIZ CNOZ CAOZ.
    assert (MCZ : MINVC F dy sty mz cy).
    { eapply (LibRepCur_def_frame_r2 F dy sty my mz cy slot (zr_strm zr) ds' niy aiy (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MCY SLT HPSY);
        [| exact WMZ| exact MIZ| ].
      - rewrite PWSY. eapply munch_weaken; [| exact MUZ]. unfold sub_fp, cur_ivlsR. intros x Ox. cbn [outside] in Ox |- *.
        destruct Ox as (O1 & O2 & _). refine (conj _ (conj _ I)); clear - O2; lia.
      - rewrite PWSY. unfold zs_curwR. rewrite Z.add_0_r.
        split; [eapply rw_cells_transport; [exact CNIY| exact MUZ| exact WMZ| cbn; clear; lia]|].
        split; [eapply rw_cells_transport; [exact CAIY| exact MUZ| exact WMZ| cbn; clear; lia]|].
        split; [exact CNOZ| exact CAOZ]. }
    (* ---- the windows to the end: W4V from m5 (the line band, the locals' middle), winVP from m12 (pend / bits) ---- *)
    assert (PRYZ : forall W, presP F W my mz).
    { intros W. eapply (presP_outside4 F my mz W Az (Az + tz)); [exact AOK| exact NLB| exact R4z| exact R5z| | exact MUZ| exact WMZ].
      repeat constructor; cbn [fst snd]; clear - Z1 Z2; lia. }
    assert (PR5Z : presP F (W4V F) m5 mz).
    { eapply presP_trans; [exact PR5X|]. 
      eapply presP_trans; [eapply presP_weakenO; [| exact PRY]; intros a X; left; exact X| exact (PRYZ (W4V F))]. }
    assert (PR12Z : presP F (winVP F) m12 mz).
    { eapply presP_trans; [exact PR12X|]. eapply presP_trans; [exact PRY| exact (PRYZ (winVP F))]. }
    assert (KEEP5 : forall A cs, rw_cells psegs m5 A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                       (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W4V F a) -> rw_cells psegs mz A cs).
    { intros A cs R HA1 HA2 NW. exact (rw_cells_presP_keepO F (W4V F) m5 mz A cs R PR5Z HA1 HA2 NW). }
    assert (HNZ : rw_cells psegs mz (ac_sp F + 264) [C8 hw]).
    { apply KEEP5; [exact HN5| clear; lia| cbn; clear - AAB AB47; lia|]. intros a Ha X. cbn in Ha. unfold W4V, winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (SH2Z : rw_cells psegs mz (ac_sp F + 272) [CB 232 h2]).
    { apply KEEP5; [exact SH2_5| clear; lia| cbn; clear - AAB AB47; lia|]. intros a Ha X. cbn in Ha. unfold W4V, winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (LMZ : rw_cells psegs mz (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]).
    { apply KEEP5; [exact LM_5| clear; lia| cbn; clear - AAB AB47; lia|]. intros a Ha X. cbn in Ha. unfold W4V, winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (LPZ : rw_cells psegs mz (ac_sp F + 1152) [C4 (Z_to_bv 64 pend)]).
    { eapply (rw_cells_presP_keepO F (winVP F) m12 mz); [exact LP12| exact PR12Z| clear; lia| cbn; clear - AAB AB47; lia|].
      intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (LBZ : rw_cells psegs mz (ac_sp F + 1204) [C4 (Z_to_bv 64 pbits)]).
    { eapply (rw_cells_presP_keepO F (winVP F) m12 mz); [exact LB12| exact PR12Z| clear; lia| cbn; clear - AAB AB47; lia|].
      intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (PR0Z : presP F (W4 F) m mz) by (eapply presP_trans; [exact PR05| eapply presP_weakenO; [exact (W4V_W4 F)| exact PR5Z]]).
    pose proof (pscratch_W4 F m mz scr sc2 sc3 AOK SB0 SB0b SB0c PR0Z (hn_band8 F mz _ h2 HNZ SH2Z)
                  (loc_band_of_parts F mz _ _ _ _ lo1 LPZ LMZ LBZ)) as PSCRZ.
    assert (PRAZ : presP F (winArmP F) m mz) by (eapply presP_weakenO; [exact (W4_arm F)| exact PR0Z]).
    assert (AFZ : arm_frame d dy) by (eapply mf_arm_frame; [exact MFY| exact KAO]).
    assert (RCB : 0 <= rc_okZ (zr_rc zr) <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); clear; lia).
    replace (if zr_rc zr =? 0 then 0 else 1) with (rc_okZ (zr_rc zr)) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); reflexivity).
    (* ==== the accounting; target_run+0x2944 the shared tail (acct_post_generic_r2) ==== *)
    apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 4%N d dy m mz sty cy (rc_okZ (zr_rc zr))) as TL.
    unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
    eapply TL. unfold acct_pre.
    refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MCZ (conj PSCRZ (conj PRAZ (conj DIY (conj AFZ FRMY))))))))))).
    cbn; clear; lia.
  Qed.
  (**      step 4 (              r49b RED         the core Qed 2.063 s u at load 139):          's tail after the
      deflatePending post as one Section lemma (statement = the context and goal printed by `Show.` at the cut, cut down
      to what the tail and the goal name), so U_A04_core's Qed no longer re-checks it *)
  Lemma u4_tail_pend :
    forall (F : actxP),
    forall (d : DS),
    forall (st : PState),
    forall (m : MEM),
    forall (AOK : pactx_ok F),
    forall (c : vmc),
    forall (scr : list byte),
    forall (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr]),
    forall (sc2 : list byte),
    forall (SB0b : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
    forall (sc3 : list byte),
    forall (SB0c : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
    forall (hl : list byte),
    forall (loc : list byte),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (V : VATU m (ac_sp F + P_V_OFF) c),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (CE : ATOP <= ac_lo F),
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1312 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (st2 : PState),
    forall (FR2 : bvmap 5 word),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (SLT : (slot < 16)%N),
    let lo0 : list byte := firstn 8 loc in
    let lo1 : list byte := firstn 40 (skipn 8 loc) in
    let lo2 : list byte := firstn 8 (skipn 40 (skipn 8 loc)) in
    let j1 : word := Z_to_bv 64 (zjunk (skipn 4 (le8 (Z_to_bv 64 (zjunk (firstn 8 lo0)))))) in
    let j2 : word := Z_to_bv 64 (zjunk (firstn 4 (le8 (Z_to_bv 64 (zjunk (firstn 8 lo2)))))) in
    forall (A2 : Z),
    forall (Y1 : 0 < A2),
    forall (Y4 : A2 + 16400 <= ATOP),
    forall (Y5 : A2 + 16400 <= 65536 ∨ 458752 <= A2),
    forall (b0 : Z),
    forall (b1 : Z),
    forall (d4 : DS),
    let c4 : vmc := set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2))) in
    forall (m4 : MEM),
    forall (LM_4 : rw_cells psegs m4 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]),
    forall (HN_4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned (wz hnv)))]),
    forall (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]),
    forall (MF04 : mf 6 d d4),
    forall (m5 : MEM),
    forall (MU5 : munch [(ac_sp F + 1152, ac_sp F + 1156); (ac_sp F + 1204, ac_sp F + 1208)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PR05 : presP F (W4 F) m m5),
    forall (LA5 LBL5 : list block),
    forall (HP5 : RHEAP st2 (ac_lb F ++ LA5 ++ LBL5) m5),
    let e1 : handle zobj := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |} in
    let d5 : DS := sd_h d4 (set_nthN slot (d_h d4) e1) in
    forall (m6 : MEM),
    forall (MU6 : munch [(ac_sp F + 504 + 192, ac_sp F + 504 + 576)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    let c5 : vmc := set_h c4 (set_nth (N.to_nat slot) (mv_h c4) (h_kind e1, pv, Z.lor hnv 256)) in
    forall (LA6 LBL6 : list block),
    forall (HP6 : RHEAP st2 (ac_lb F ++ LA6 ++ LBL6) m6),
    forall (pz : bptr),
    forall (Az tz : Z),
    forall (INz : In (pz, Az, tz) (lib_arena LA6)),
    forall (Z1 : Az + 16 <= pv),
    forall (Z2 : pv + 112 <= Az + tz),
    forall (R4z : Az + tz <= ATOP),
    forall (R5z : Az + tz <= 65536 ∨ 458752 <= Az),
    forall (PVP' : 0 < pv),
    forall (PVT : pv + 112 <= ATOP),
    forall (no : word),
    forall (m7 : MEM),
    forall (MU7 : munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (lo : Z),
    forall (d6 : DS),
    forall (MF56 : mf 0 d5 d6),
    forall (hi : Z),
    forall (d7 : DS),
    let c7 : vmc := set_pc (set_pc c5 (u8_pc c5)) (u8_pc (set_pc c5 (u8_pc c5))) in
    forall (MF67 : mf 0 d6 d7),
    forall (LA7 LBL7 : list block),
    forall (HP7 : RHEAP st2 (ac_lb F ++ LA7 ++ LBL7) m7),
    forall (m9 : MEM),
    forall (m10 : MEM),
    let oc : Z := (lo + 256 * hi) mod 16385 in
    forall (MU10 : munch [(pv + 32, pv + 36)] m9 m10),
    forall (WM10 : wmono psegs m9 m10),
    forall (MU79 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m7 m9),
    forall (WM79 : wmono psegs m7 m9),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (OCR : 0 <= oc <= 16384),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (m11 : MEM),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (DI11 : dinv (def_slot_set d7 slot (zr_strm zr) ds' (Z.lor hnv DEF_USED))),
    forall (CUR11 : zs_curwR m11 (nthN slot (pws c7) 0) Startup_kit.z64 Startup_kit.z64 (Z_to_bv 64 (A2 + 16 + zlength (zr_output zr))) (Z_to_bv 64 (oc - zlength (zr_output zr)))),
    forall (OLEN : zlength (zr_output zr) <= oc),
    forall (OBY : Forall (λ b : Z, 0 <= b < 256) (zr_output zr)),
    forall (OUT11 : bytes_at psegs m11 (A2 + 16) (to_bytes (zr_output zr))),
    forall (SO_11 : rw_cells psegs m11 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (PR1011 : presP F (winVP F) m10 m11),
    forall (prc pend pbits : Z),
    forall (EPD : deflatePending14_m ds' = (prc, pend, pbits)),
    let e2 : handle zobj := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} in
    let d8 : DS := sd_h d7 (set_nthN slot (d_h d7) e2) in
    forall (NTH8 : nthN slot (d_h d8) h_empty = e2),
    forall (w0 w1 w2 g1 g2 g3 g4 g5 g6 g7 w3 w4 w5 w6 : word),
    forall (fc12 : bv 32),
    forall (m12 : MEM),
    forall (FRM12 : frm0 fc12),
    forall (PENDR : 0 <= pend < 2 ^ 32),
    forall (BITSR : - 2 ^ 31 <= pbits < 2 ^ 31),
    forall (MC12 : MINVC F d8 st2 m12 c7),
    forall (LP12 : rw_cells psegs m12 (ac_sp F + P_PEND_OFF_r2) [C4 (if prc =? Z_STREAM_ERROR then Startup_kit.z64 else Z_to_bv 64 pend)]),
    forall (LB12 : rw_cells psegs m12 (ac_sp F + P_BITS_OFF_r2) [C4 (if prc =? Z_STREAM_ERROR then Startup_kit.z64 else Z_to_bv 64 pbits)]),
    forall (PR1112 :  presP F (λ a : Z, ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4 ∨ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4) m11 m12 ∧ munch [(ac_sp F + P_PEND_OFF_r2, ac_sp F + P_PEND_OFF_r2 + 4); (ac_sp F + P_BITS_OFF_r2, ac_sp F + P_BITS_OFF_r2 + 4); (ac_lo F, ac_sp F)] m11 m12 ∧ wmono psegs m11 m12),
    evt psegs (λ ms' : machine_state, implM psegs ((znote ps_so set_so_ps (s "def_params lvl=" ++ sdecZ (b0 mod 11 - 1) ++ s " st=" ++ sdecZ (b1 mod 5) ++ s " rc=" ++ sdecZ (zr_rc zr) ++ s " pend=" ++ udecZ pend ++ s " bits=" ++ sdecZ pbits ++ nl);;; match zr_output zr with | [] => ret () | z0 :: l => zreport ps_so set_so_ps (s "  out") (zr_rc zr) (z0 :: l) end;;; note_msg ps_so set_so_ps (zr_strm zr);;; ret (rc_okZ (zr_rc zr))) d8) st2 (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 4) r.1 r.2) st' (arm_postP librep hp F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 P_U4_RET_PEND) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) w0 w1 w2 (Z_to_bv 64 (nthN slot (pws c7) 0)) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 prc) g1 g2 g3 g4 g5 g6 g7 (Z_to_bv 64 (b1 mod 5)) (Z_to_bv 64 (b0 mod 11 - 1)) (Z_to_bv 64 oc) (Z_to_bv 64 (Z.of_N 4)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) w3 w4 w5 w6) FR2 (ret_pc (Z_to_bv 64 P_U4_RET_PEND)) fc12 None m12 (seg_rom psegs)).
  Proof.
    intros F d st m AOK c scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK V A16 CE ALO AAB AB47 AL AH RM1 RM3 h2 slot hnv z ds st2 FR2 c2 pv SLT lo0 lo1 lo2 j1 j2 A2 Y1 Y4 Y5 b0 b1 d4 c4 m4 LM_4 HN_4 SH2_4 MF04 m5 MU5 WM5 PR05 LA5 LBL5 HP5 e1 d5 m6 MU6 WM6 c5 LA6 LBL6 HP6 pz Az tz INz Z1 Z2 R4z R5z PVP' PVT no m7 MU7 WM7 lo d6 MF56 hi d7 c7 MF67 LA7 LBL7 HP7 m9 m10 oc MU10 WM10 MU79 WM79 PWS7 OCR ds' zr m11 RCR DI11 CUR11 OLEN OBY OUT11 SO_11 PR1011 prc pend pbits EPD e2 d8 NTH8 w0 w1 w2 g1 g2 g3 g4 g5 g6 g7 w3 w4 w5 w6 fc12 m12 FRM12 PENDR BITSR MC12 LP12 LB12 PR1112.
      (* ====           (the     's        help): the tail after deflatePending: note, report, note_msg, the cursor clears,
              the accounting (11-15 D17b/DP/Sp/P_dparams.v l.1020-1180;           /          's DU patterns) ==== *)
      destruct PR1112 as (PR1112 & MU12 & WM12).
      unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in LP12, LB12, PR1112, MU12.
      pose proof (pend_cells4 ds' prc pend pbits EPD) as [PCe BCe]. rewrite PCe in LP12. rewrite BCe in LB12. clear PCe BCe.
      rewrite PWS7 in CUR11 |- *.
      unfold zs_curwR in CUR11. destruct CUR11 as (CNI11 & CAI11 & CNO11 & CAO11).
      pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12
                          & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
      (* ---- the model's frame facts at d8 ---- *)
      assert (MF08 : mf 6 d d8).
      { assert (MF45 : mf 0 d4 d5) by (eapply hstore_mf0_4; exact MF04).
        assert (MF05 : mf 6 d d5) by (replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF04| exact MF45| lia| lia]).
        assert (MF07 : mf 6 d d7).
        { replace 6 with (6 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF05| exact MF56| lia| lia]| exact MF67| lia| lia]. }
        replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF07| eapply hstore_mf0_4; exact MF07| lia| lia]. }
      assert (PC8 : d_pc d8 <= d_fe d8).
      { pose proof (mf_pc _ _ _ MF08) as X1. pose proof (mf_fe _ _ _ MF08) as X2. clear - X1 X2 RM1. lia. }
      assert (OB8 : d_out_bytes d8 + 239 * 3 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF08) as OBX; clear - OBX RM3; lia).
      assert (LVR : -1 <= b0 mod 11 - 1 <= 9) by (pose proof (Z.mod_pos_bound b0 11 ltac:(lia)) as X; clear - X; lia).
      assert (SR5 : 0 <= b1 mod 5 <= 4) by (pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as X; clear - X; lia).
      (* ==== +0x8cc: back from deflatePending: pend / bits read back ; the note's six register arguments ; jal dsl_note ==== *)
      rewrite (ret_pc_even P_U4_RET_PEND) by (unfold P_U4_RET_PEND; cbn; lia).
      eapply (u4_s8 _ (ac_sp F) pend pbits (Z_to_bv 64 (b0 mod 11 - 1)) (Z_to_bv 64 (b1 mod 5)) (Z_to_bv 64 (zr_rc zr)) m12 FR2 fc12);
        [ clear - CE AL ALO; lia | clear - AAB AB47; lia | exact PENDR | exact BITSR | exact MEMI12 | exact LP12 | exact LB12 | ].
      apply evt_done.
      unfold P_U4_NOTE, P_U4_FMT.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st2 m12 c7 ZF_def_params_lvl _
                  [PA_i (b0 mod 11 - 1); PA_i (b1 mod 5); PA_i (zr_rc zr); PA_u pend; PA_i pbits] AddrU.a_target_run_19 [] []);
          [ exact AOK | exact MC12 | apply rw_cells_nil17; clear - ALO CE AL AAB AB47; lia | cbn; clear; lia | exact A16
          | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear - ALO CE AL AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app];
            refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
            [ li17 LVR | li17 SR5 | li17 RCR
            | split; [exact PENDR| apply sx32_u32_low4; exact PENDR]
            | split; [exact BITSR| apply sx32_i32_low4; exact BITSR] ]
          | apply zline_dparams4; [clear - LVR; lia| clear - SR5; lia| exact RCR| exact PENDR| exact BITSR]
          | vm_compute; reflexivity
          | apply dparams_line4_len
          | apply dparams_line4_bytes
          | unfold zlength; cbn [length Z.of_nat]; clear; lia
          | clear - OB8; lia
          | exact FRM12 ]. }
      cbv beta. intros [] d9 st9 ms13 PO13.
      destruct PO13 as (o0n & o1n & o2n & q0n & q1n & q2n & q3n & q4n & q5n & q6n & q7n & o3n & o4n & o5n & o6n & FR13 & fc13 & m13 & -> & FRM13
                        & Ed9 & MC13 & FRc13 & PR13 & MU13 & WM13).
      cbn [snd] in Ed9. subst d9. cbn [snd] in MC13.
      set (l1 := s"def_params lvl=" ++ _ ++ _).
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply dparams_line4_len).
      pose proof (vnote_d_pcfe4 true l1 d8) as (P9 & F9 & O9 & H9).
      assert (DI9 : dinv (vnote_d_r2 true l1 d8)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| clear - OB8; lia| exact DI11]. }
      assert (MF09 : mf 7 d (vnote_d_r2 true l1 d8)).
      { replace 7 with (6 + 1) by reflexivity.
        eapply mf_trans; [exact MF08| apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC8]| lia| lia]. }
      set (d9 := vnote_d_r2 true l1 d8).
      set (c9 := vnote_vmc_f_r2 true l1 c7 (zlength l1) (vnote_emitted_r2 c7 (zlength l1))).
      assert (PWS9 : nthN slot (pws c9) 0 = pv) by (subst c9; rewrite pws_vnote4; exact PWS7).
      assert (NTH9 : nthN slot (d_h d9) h_empty = e2) by (subst d9; rewrite H9; exact NTH8).
      assert (OB9 : d_out_bytes d9 + 239 * 2 < 2^63) by (subst d9; rewrite O9; clear - OB8 LL1; lia).
      assert (PC9 : d_pc d9 <= d_fe d9) by (subst d9; rewrite P9, F9; exact PC8).
      rewrite (ret_pc_even P_U4_RET_NOTE) by (unfold P_U4_RET_NOTE; cbn; lia).
      (* ---- the cells at m13: the stream's avail_out, the statics' sc_out, the output bytes ---- *)
      assert (CAO13 : rw_cells psegs m13 (pv + 32) [C4 (Z_to_bv 64 (oc - zlength (zr_output zr)))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact CAO11| exact MU12| exact WM12| cbn; clear - PVT CE AL ALO; lia]| exact MU13| exact WM13|].
        unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - Z1 Z2 R5z PVP' PVT CE AL ALO; lia. }
      assert (SO13 : rw_cells psegs m13 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { assert (SA : AddrU.img_lo <= PDSL_STATICS /\ PDSL_STATICS + 24 <= AddrU.img_hi) by (unfold PDSL_STATICS; lia).
        eapply rw_cells_transport; [eapply rw_cells_transport; [exact SO_11| exact MU12| exact WM12| cbn; clear - SA CE AL ALO; lia]| exact MU13| exact WM13|].
        unfold noteW_G_r2; cbn; unfold P_V_OFF, PDSL_STATICS; clear - CE AL ALO; lia. }
      assert (OUT13 : bytes_at psegs m13 (A2 + 16) (to_bytes (zr_output zr))).
      { pose proof OLEN as OL'. cbv beta delta [ZIface.zlength Prelim.zlength] in OL'.
        eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT11| exact MU12|]| exact MU13|].
        all: try unfold noteW_G_r2; rewrite to_bytes_length; cbn [disjoint_from fst snd]; try unfold P_V_OFF;
             clear - Y1 Y4 Y5 OL' OCR CE AL ALO; lia. }
      (* ---- the stream's block apart from the caller's blocks; the window W4V from m5 to m13 ---- *)
      pose proof (heap_not_client4 F st2 LA6 LBL6 m6 (pz, Az, tz) HP6 INz) as NLB. cbn [blk_addr blk_size fst snd] in NLB.
      assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned (wz hnv)))]).
      { eapply rw_cells_transport; [exact HN_4| exact MU5| exact WM5| cbn; clear; lia]. }
      assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_4| exact MU5| exact WM5| cbn; clear; lia]).
      assert (LM_5 : rw_cells psegs m5 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]).
      { eapply rw_cells_transport; [exact LM_4| exact MU5| exact WM5| cbn; clear; lia]. }
      assert (PR56V : presP F (W4V F) m5 m6).
      { eapply (presP_stackwin4 F st2 (LA5 ++ LBL5) m5 m6 (W4V F)); [exact HP5| exact AOK| | exact MU6| exact WM6].
        constructor; [split; [cbn [fst snd]; clear; lia| cbn [fst snd]; intros a Ha; left; unfold winVP, P_V_OFF; clear - Ha; lia]| constructor]. }
      assert (PR67V : presP F (W4V F) m6 m7).
      { eapply (presP_outside4 F m6 m7 (W4V F) Az (Az + tz)); [exact AOK| exact NLB| exact R4z| exact R5z| | exact MU7| exact WM7].
        repeat constructor; cbn [fst snd]; clear - Z1 Z2; lia. }
      assert (PR79V : presP F (W4V F) m7 m9).
      { eapply (presP_stackwin4 F st2 (LA7 ++ LBL7) m7 m9 (W4V F)); [exact HP7| exact AOK| | exact MU79| exact WM79].
        constructor; [split; [cbn [fst snd]; clear; lia| cbn [fst snd]; intros a Ha; left; unfold winVP, P_V_OFF; clear - Ha; lia]| constructor]. }
      assert (PR910V : presP F (W4V F) m9 m10).
      { eapply (presP_outside4 F m9 m10 (W4V F) Az (Az + tz)); [exact AOK| exact NLB| exact R4z| exact R5z| | exact MU10| exact WM10].
        repeat constructor; cbn [fst snd]; clear - Z1 Z2; lia. }
      assert (PR513 : presP F (W4V F) m5 m13).
      { eapply presP_trans; [exact PR56V|]. eapply presP_trans; [exact PR67V|]. eapply presP_trans; [exact PR79V|].
        eapply presP_trans; [exact PR910V|]. eapply presP_trans; [eapply presP_weakenO; [| exact PR1011]; intros a X; left; exact X|].
        eapply presP_trans; [eapply presP_weakenO; [| exact PR1112]; intros a [X|X]; right; [left| right]; clear - X; lia|].
        eapply presP_weakenO; [| exact PR13]; intros a X; left; exact X. }
      pose proof MC13 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI13 & _ & _).
      pose proof OLEN as OL13. cbv beta delta [ZIface.zlength Prelim.zlength] in OL13.
      (* ==== +0x8f0: back from the note: avail_out < oc (output) -> the report | else straight to +0x914 ==== *)
      apply implM_prefix'.
      eapply (u4_s9 _ (ac_sp F) pv oc (oc - zlength (zr_output zr)) (A2 + 16) (Z_to_bv 64 (zr_rc zr)) m13 FR13 fc13);
        [ clear - CE AL ALO; lia | clear - AAB AB47; lia | cbv beta delta [ZIface.zlength Prelim.zlength]; clear - OL13 OCR; lia
        | clear - OCR; lia | clear - Y1 Y4 AH; lia | exact PVP' | clear - PVT AH; lia | exact MEMI13 | exact CAO13 | exact SO13
        | intros GE | intros LT ].
      + (* ===== oc <= avail_out: no output, no report ===== *)
        destruct (zr_output zr) as [|ob0 obs] eqn:EOUT;
          [| exfalso; cbv beta delta [ZIface.zlength Prelim.zlength] in GE; cbn [length] in GE; rewrite Nat2Z.inj_succ in GE; clear - GE; lia].
        apply evt_done. apply implMD_ret_bind17. apply implM_prefix'.
        eapply (u4_tail_msg F d m m5 m12 slot zr ds' hnv pv pend pbits 7 Az tz scr sc2 sc3 h2 lo1 _ j1 j2 d9 st9 m13 c9);
          [ exact AOK | exact NOK | exact NLE | exact NSK | exact SLT | exact RCR | exact PVP' | exact PVT | exact Z1 | exact Z2 | exact R4z
          | exact R5z | exact NLB | exact SB0 | exact SB0b | exact SB0c | exact PR05 | exact HN5 | exact SH2_5 | exact LM_5 | exact LP12
          | exact LB12 | exact PR513 | exact PR13 | exact MC13 | exact DI9 | exact MF09 | clear; lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia
          | exact PC9 | clear - OB9; lia | exact NTH9 | exact PWS9 | exact FRM13 ].
      + (* ===== avail_out < oc: output, dsl_report(V, "  out", rc, sc_out, oc - avail_out) ===== *)
        destruct (zr_output zr) as [|ob0 obs] eqn:EOUT;
          [exfalso; cbv beta delta [ZIface.zlength Prelim.zlength] in LT; cbn [length Z.of_nat] in LT; clear - LT; lia|].
        replace (oc - (oc - zlength (ob0 :: obs))) with (zlength (ob0 :: obs)) by (clear; lia).
        apply evt_done. unfold P_U4_REPORT, P_U4_OUT.
        eapply implMD_bind.
        { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m13 c9 (s"  out") (ob0 :: obs) AddrU.a_target_run_20
                    (A2 + 16) (zr_rc zr) []);
            [ exact AOK | exact MC13 | apply rw_cells_nil17; clear - ALO CE AL AAB AB47; lia | cbn; clear; lia | exact A16
            | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | vm_compute; reflexivity
            | cbn; clear; lia
            | exact RCR
            | exact OBY | exact OUT13 | clear - Y1; lia
            | cbv beta delta [ZIface.zlength Prelim.zlength]; clear - Y1 Y4 AH OL13 OCR; lia
            | clear - OB9; lia
            | exact FRM13 ]. }
        cbv beta. intros [] d10 st10 ms14 PO14.
        destruct PO14 as (o0r & o1r & o2r & q0r & q1r & q2r & q3r & q4r & q5r & q6r & q7r & o3r & o4r & o5r & o6r & FR14 & fc14 & m14 & -> & FRM14
                          & Ed10 & MC14 & FRc14 & PR14 & MU14 & WM14).
        cbn [snd] in Ed10. subst d10. cbn [snd] in MC14.
        set (l2 := firstn 239 (report_line (s"  out") (zr_rc zr) (ob0 :: obs))).
        assert (LL2 : zlength l2 <= 239) by (subst l2; cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite length_firstn; clear; lia).
        pose proof (vnote_d_pcfe4 true l2 d9) as (P10 & F10 & O10 & H10).
        assert (DI10 : dinv (vnote_d_r2 true l2 d9)).
        { apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_dinv; [exact LL2| clear - OB9; lia| exact DI9]. }
        assert (MF010 : mf 8 d (vnote_d_r2 true l2 d9)).
        { replace 8 with (7 + 1) by reflexivity.
          eapply mf_trans; [exact MF09| apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_mf; [exact LL2| exact PC9]| lia| lia]. }
        set (d10 := vnote_d_r2 true l2 d9).
        set (c10 := vnote_vmc_f_r2 true l2 c9 (zlength l2) (vnote_emitted_r2 c9 (zlength l2))).
        assert (PWS10 : nthN slot (pws c10) 0 = pv) by (subst c10; rewrite pws_vnote4; exact PWS9).
        assert (NTH10 : nthN slot (d_h d10) h_empty = e2) by (subst d10; rewrite H10; exact NTH9).
        assert (OB10 : d_out_bytes d10 + 239 < 2^63).
        { (* LL2's zlength is at list DslBytes.byte, O10's at list Z: unfold byte so lia sees one atom *)
          subst d10. rewrite O10. clear - OB9 LL2. clearbody l2 d9. cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in *. lia. }
        assert (PC10 : d_pc d10 <= d_fe d10) by (subst d10; rewrite P10, F10; exact PC9).
        assert (PR12_14 : presP F (winVP F) m12 m14) by (eapply presP_trans; [exact PR13| exact PR14]).
        rewrite (ret_pc_even P_U4_MSG) by (unfold P_U4_MSG; cbn; lia).
        apply implM_prefix'.
        eapply (u4_tail_msg F d m m5 m12 slot zr ds' hnv pv pend pbits 8 Az tz scr sc2 sc3 h2 lo1 _ j1 j2 d10 st10 m14 c10);
          [ exact AOK | exact NOK | exact NLE | exact NSK | exact SLT | exact RCR | exact PVP' | exact PVT | exact Z1 | exact Z2 | exact R4z
          | exact R5z | exact NLB | exact SB0 | exact SB0b | exact SB0c | exact PR05 | exact HN5 | exact SH2_5 | exact LM_5 | exact LP12
          | exact LB12 | eapply presP_trans; [exact PR513| eapply presP_weakenO; [| exact PR14]; intros a X; left; exact X] | exact PR12_14 | exact MC14 | exact DI10 | exact MF010 | clear; lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia
          | exact PC10 | clear - OB10; lia | exact NTH10 | exact PWS10 | exact FRM14 ].
  Qed.

  (** the arm at the P form (sites/du/ArmBudP_r2.arm_stmtPxP: the x form with bud_pre LAST; 11-15 package D17b/DU/Sp/A4.v:
      params_U at ArmBudU.arm_stmtUxP 4), lifted below by ArmBudP_r2.arm_stmtPxB_ofP *)
  Theorem U_A04_core : arm_stmtPxP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 4%N.
  Proof.
    unfold arm_stmtPxP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM EK BPRE.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB0b) & (sc3 & SB0c) & (hl & SB1) & (loc & SB2)).
    (* ---- the model: split off the accounting; the arm's own step is op_def_params ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 4%N d) with (zstepD 4%N d).
    rewrite Z4. unfold ZArmsGen.op_def_params_r2.
    unfold arm_regsP. rewrite <- P_U4_ENTRY_arm. unfold wz in *.
    (* ---- the line band at m as [C8 hn | CB 232] (hn = SPF + 264) ---- *)
    unfold P_S_OFF in SB1.
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia. clear SBw.
    (* ==== +0x780: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (u4_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe_r2 LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W4 F) m m1).
    { eapply (presP_armW4 F st (LA ++ LBL) m m1); [exact HP| exact AOK| exact MU1| exact WM1|].
      repeat constructor; cbn [fst snd]; unfold P_S_OFF, P_SAVES_OFF; lia. }
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).
    { unfold P_LOCALS_OFF in *. eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]. }
    (* ==== want_def(V, &hn = SPF + 264) (the shared site, sp = SPF) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { apply BlkSite.want_def_site_blk_pre; [exact BPRE|].
      pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, want_def_mP_r2, P_V_OFF in WDs.
      eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 [PO2 [KD2 WK2]].
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR12 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_U4_RET_WD) by (unfold P_U4_RET_WD; cbn; lia).
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof (bv_unsigned_in_range 64 hw) as HWR. unfold bv_modulus in HWR. change (2 ^ Z.of_N 64) with (2^64) in HWR.
    assert (HN2' : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact HN2).
    (* ---- the relation at m2, opened; the operand-read facts ---- *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & _).
    assert (PB2 : u8ro psegs m2 (mv_prog c2) (to_bytes (d_prog d2))) by (rewrite F1; unfold u8ro; exact PAY2).
    (* the stack cells at m2: the line band's rest and the locals band (want_def wrote V and the hn word only) *)
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F (ac_sp F + 264)) m1 m2); [exact SH2_1| exact PR12| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in *; cbn in Ha; lia. }
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]).
    { unfold P_LOCALS_OFF in SB2_1. eapply (rw_cells_presP_keepO F (hnWinO_r2 F (ac_sp F + 264)) m1 m2); [exact SB2_1| exact PR12| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in *; cbn in Ha; lia. }
    (* the locals band at m2 as [C4 j0 | C4 j1; CB 40; C4 j2 | C4 j3] (pend at +1152, bits at +1204) *)
    pose proof (rw_cells_split_CB psegs m2 (ac_sp F + 1152) [] 56 loc [] [8; 40; 8]%nat SB2_2 ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 8 ?a :: CB 40 ?b :: CB 8 ?cc :: _) => set (lo0 := a) in LS; set (lo1 := b) in LS; set (lo2 := cc) in LS end.
    pose proof (rw_cells_cb_words m2 (ac_sp F + 1152) [] 1 lo0 [CB 40 lo1; CB 8 lo2] LS) as LS1.
    cbn [zcells zjunks app map firstn skipn] in LS1. clear LS.
    pose proof (rw_cells_cb_words m2 (ac_sp F + 1152) [C8 _; CB 40 lo1] 1 lo2 [] LS1) as LS2.
    cbn [zcells zjunks app map firstn skipn] in LS2. clear LS1.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + 1152) [] _ _ LS2) as LS3. cbn [app] in LS3. clear LS2.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + 1152) [_; _; CB 40 lo1] _ [] LS3) as LS4. cbn [app] in LS4. clear LS3.
    lazymatch type of LS4 with rw_cells _ _ _ [C4 ?a; C4 ?b; CB 40 _; C4 ?cc; C4 ?dd] =>
      set (j0 := a) in LS4; set (j1 := b) in LS4; set (j2 := cc) in LS4; set (j3 := dd) in LS4 end.
    pose proof (proj1 (rw_cells_app psegs m2 _ [C4 j0] _) LS4) as [L0 Lr]. cbn [cells_size csize Nat.add] in Lr. change (Z.of_nat 4) with 4 in Lr.
    pose proof (proj1 (rw_cells_app psegs m2 _ [C4 j1; CB 40 lo1; C4 j2] [C4 j3]) Lr) as [LM L3]. cbn [cells_size csize Nat.add] in L3. change (Z.of_nat 48) with 48 in L3.
    replace (ac_sp F + 1152 + 4) with (ac_sp F + 1156) in LM, L3 by lia.
    replace (ac_sp F + 1156 + 48) with (ac_sp F + 1204) in L3 by lia.
    clear LS4 Lr.
    (* the statics' sc_out cell at m2 (the scratch layer: sc_out = A2 + 16, an arena payload, never NULL) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & jj1 & jj2 & jj3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [_ SCC2']. cbn [cells_size csize Nat.add] in SCC2'.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC2') as [SO16 _]. cbn [cells_size csize Nat.add] in SO16.
    change (Z.of_nat 8) with 8 in SO16. replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SO16 by lia. clear SCC2'.
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== the model's reads: lv <- dsl_choice 11 ;; stc <- dsl_choice 5 ;; t <- zget ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d2 c2 REL2 DI2) as S1.
    unfold choiceD. destruct (u8D d2) as [b0 d3] eqn:EU3. cbn [fst snd N.eqb] in S1 |- *.
    destruct S1 as (UB0 & REL3 & DI3 & MF23 & EA3 & EH3 & ET3 & EB3 & EP3 & EC3 & ES3 & EAN3 & EO3).
    eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d3 (set_pc c2 (u8_pc c2)) REL3 DI3) as S2.
    unfold choiceD. destruct (u8D d3) as [b1 d4] eqn:EU4. cbn [fst snd N.eqb] in S2 |- *.
    destruct S2 as (UB1 & REL4 & DI4 & MF34 & EA4 & EH4 & ET4 & EB4 & EP4 & EC4 & ES4 & EAN4 & EO4).
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    (* ==== +0x790 .. +0x7a8: s0 := s ; the two dsl_u8 calls (U_u8.dsl_u8_spec, built) ==== *)
    apply implM_prefix'.
    eapply (u4_s1 _ (ac_sp F) m2 FR2 fc2); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
    unfold P_V_OFF in V2, PRE2.
    eapply evt_cut.
    { eapply (dsl_u8_spec (ac_sp F + 504) c2 (to_bytes (d_prog d2)) m2 FR2 fc2); [exact V2| exact PB2| exact MEMI2| exact PRE2]. }
    intros ms3 (y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even P_U4_RET_U8A) by (unfold P_U4_RET_U8A; cbn; lia).
    eapply (u4_s2 _ (ac_sp F) m3 FR2 fc2); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
    eapply evt_cut.
    { eapply (dsl_u8_spec (ac_sp F + 504) (set_pc c2 (u8_pc c2)) (to_bytes (d_prog d2)) m3 FR2 fc2);
        [exact V3| exact PB3| exact MI3| apply u8_pre_next; exact PRE2]. }
    intros ms4 (y11' & y12' & y13' & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
    rewrite (ret_pc_even P_U4_RET_U8B) by (unfold P_U4_RET_U8B; cbn; lia).
    set (c4 := set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2)))) in *.
    assert (MU24 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m2 m4) by (eapply munch_trans; [exact MU3| exact MU4]).
    assert (WM24 : wmono psegs m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (L0_4 : rw_cells psegs m4 (ac_sp F + 1152) [C4 j0]) by (eapply rw_cells_transport; [exact L0| exact MU24| exact WM24| cbn; lia]).
    assert (LM_4 : rw_cells psegs m4 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by (eapply rw_cells_transport; [exact LM| exact MU24| exact WM24| cbn; lia]).
    assert (L3_4 : rw_cells psegs m4 (ac_sp F + 1204) [C4 j3]) by (eapply rw_cells_transport; [exact L3| exact MU24| exact WM24| cbn; lia]).
    assert (SO_4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SO16| exact MU24| exact WM24| cbn; lia]. }
    assert (HN_4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (eapply rw_cells_transport; [exact HN2'| exact MU24| exact WM24| cbn; lia]).
    assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_2| exact MU24| exact WM24| cbn; lia]).
    assert (MF04 : mf 6 d d4).
    { replace 6 with (6 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]. }
    assert (PR02 : presP F (W4 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_weakenO; [| exact PR12].
      intros a [X|[_ X]]; unfold winVP, W4, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
    (* the relation after the two local stores, for both branches of the NULL tests *)
    assert (REFR5 : forall m5, munch [(ac_sp F + 1152, ac_sp F + 1156); (ac_sp F + 1204, ac_sp F + 1208)] m4 m5 -> wmono psegs m4 m5 ->
              mem_inv psegs m5 -> MINVC F d4 st2 m5 c4 /\ presP F (W4 F) m m5 /\ VAT psegs m5 (ac_sp F + P_V_OFF) c4).
    { intros m5 MU5 WM5 MI5.
      assert (MU25 : munch ([(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] ++ [(ac_sp F + 1152, ac_sp F + 1156); (ac_sp F + 1204, ac_sp F + 1208)]) m2 m5).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU24]| eapply munch_weaken; [| exact MU5]];
          unfold sub_fp; intros x Ox; cbn [outside app] in Ox |- *; destruct Ox as (O1 & O2 & O3 & _); repeat split; assumption. }
      assert (WM25 : wmono psegs m2 m5) by (eapply wmono_trans; [exact WM24| exact WM5]).
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU25| exact WM25| cbn; lia]).
      assert (BAND5 : PCONSTS_any F m5).
      { eapply pconsts_transport; [exact BAND2| exact MU25| exact WM25| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c4).
      { unfold VAT in *. unfold P_V_OFF. eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| rewrite vcells_size; try unfold VSIZE; cbn; lia]. }
      assert (MC5 : MINVC F d4 st2 m5 c4).
      { eapply (minvc_step1240 F d2 d4 st2 m2 m5 _ c2 c4);
          try first [exact AOK| exact MC2| exact BAND5| exact MU25| exact WM25| exact MI5| exact ST5| exact V5| exact REL4| exact (di_wf _ DI4)| reflexivity].
        all: try congruence.
        all: unfold P_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia. }
      assert (PR25 : presP F (W4 F) m2 m5).
      { eapply (presP_armW4 F st2 (LA2 ++ LBL2) m2 m5); [exact HP2| exact AOK| exact MU25| exact WM25|].
        repeat constructor; cbn [fst snd]; unfold P_S_OFF, P_SAVES_OFF; lia. }
      split; [exact MC5| split; [eapply presP_trans; [exact PR02| exact PR25]| exact V5]]. }
    (* ==== +0x7a8: pend := 0 ; bits := 0 ; s10 := 2 ; the NULL tests ==== *)
    eapply (u4_s3 _ (ac_sp F) pv (A2 + 16) (bv_unsigned hw) j0 j3 m4 FR2 fc2);
      [ lia | lia | clear -A16; Z.div_mod_to_equations; lia | exact PVR | clear - Y1 Y4 AH; lia | exact HWR
      | exact MI4 | exact L0_4 | exact L3_4 | exact SO_4 | exact HN_4 | | ].
    - (* ===== want_def gave NULL (sc_out is never NULL): DSL_SKIP ===== *)
      intros m5 z10 z18 [PV0|SO0]; [| exfalso; clear - SO0 Y1; lia].
      intros MU5 WM5 MI5 L0' L3'. apply evt_done.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      cbv beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      destruct (REFR5 m5 MU5 WM5 MI5) as (MC5 & PR05 & V5).
      assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (eapply rw_cells_transport; [exact HN_4| exact MU5| exact WM5| cbn; lia]).
      assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_4| exact MU5| exact WM5| cbn; lia]).
      assert (LM_5 : rw_cells psegs m5 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by (eapply rw_cells_transport; [exact LM_4| exact MU5| exact WM5| cbn; lia]).
      pose proof (pscratch_W4 F m m5 scr sc2 sc3 AOK SB0 SB0b SB0c PR05 (hn_band8 F m5 _ h2 HN5 SH2_5)
                    (loc_band_of_parts F m5 _ _ _ _ lo1 L0' LM_5 L3')) as PSCR5.
      assert (PRA5 : presP F (winArmP F) m m5) by (eapply presP_weakenO; [exact (W4_arm F)| exact PR05]).
      assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 4%N d d4 m m5 st2 c4 DSL_SKIP) as TL.
      unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
      eapply TL. unfold acct_pre, DSL_SKIP.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSCR5 (conj PRA5 (conj DI4 (conj AF4 FRM2))))))))))); [lia| cbn; lia].
    - (* ===== the stream at pv: the main path ===== *)
      intros m5 PNZ SNZ MU5 WM5 MI5 L0' L3'.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; apply PNZ; exact WRES].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      cbv beta iota in HWE. subst hw.
      destruct (REFR5 m5 MU5 WM5 MI5) as (MC5 & PR05 & V5).
      apply evt_done. cbv beta iota zeta.
      assert (TOK : zt_out_ok (d_t d4) = true) by (rewrite ET4, ET3; exact T2).
      rewrite TOK. cbn [negb].
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite EH4, EH3; exact NTH).
      assert (PWS4 : nthN slot (pws c4) 0 = pv) by exact PWSL.
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5' & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      assert (HL4 : length (d_h d4) = 16%nat) by exact (vw_h_len _ (di_wf _ DI4)).
      (* the first hstore (n | DEF_USED) on the model side *)
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e1 := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}) in *.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e1)) in *.
      (* ==== dsl_hset(V, K_DEF, s, s, hn | DEF_USED) (the DU site) ==== *)
      rewrite (unsigned_lit hnv HNR).
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d4) h_empty) = h_kind e1 -> nthN j (pws c4) 0 <> pv).
      { intros j Hj Hk. rewrite <- PWS4.
        apply (LR_WORDS_APART m5 d4 (pws c4) LA5 LBL5 j slot LR5); [lia| exact SLT| lia| | rewrite NTH4; discriminate].
        assert (INj : In (nthN j (d_h d4) h_empty) (d_h d4)) by (rewrite nthN_nth; apply nth_In; lia).
        destruct (LR_KINDS m5 d4 (pws c4) LA5 LBL5 _ LR5 INj) as (KD & _).
        destruct (proj1 KD Hk) as (z' & ds' & E). rewrite E. discriminate. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d4 c4 slot e1 (ac_sp F + 504) pv (Z.lor hnv 256) m5 FR2 fc2);
          [ unfold P_V_OFF in V5; exact V5 | exact REL4 | exact (di_wf _ DI4)
          | exact (proj1 (u8_pre_next _ _ _ (u8_pre_next _ _ _ PRE2)))
          | clear -A16; Z.div_mod_to_equations; lia | lia | unfold VSIZE; lia | exact MI5
          | exact SLT | exact PWS4 | rewrite NTH4; reflexivity | exact FIRST | reflexivity
          | apply LR_HP_SOME; lia | lia | apply lor256_u64_4; lia | cbn; unfold K_DEF; lia ]. }
      intros ms6 (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m6 & -> & MU6 & WM6 & MI6 & V6 & REL6 & WFC6 & PWS6).
      set (c5 := VmCells.set_h c4 (set_nth (N.to_nat slot) (mv_h c4) (h_kind e1, pv, Z.lor hnv 256))) in *.
      assert (PWS5 : nthN slot (pws c5) 0 = pv) by (rewrite PWS6; exact PWS4).
      (* ---- the relation at m6: V's table re-filed; the new D-state's library representation at m5 (LR_DEF_HN_SET) ---- *)
      assert (LR6' : librep m5 d5 (pws c5) LA5 LBL5).
      { rewrite PWS6. pose proof (LR_DEF_HN_SET m5 d4 (pws c4) LA5 LBL5 slot z ds hnv st2 (ac_lb F) LR5 HP5 (proj2 (di_ids _ DI4)) SLT NTH4) as X.
        unfold def_slot_set in X. exact X. }
      assert (DI5 : dinv d5).
      { unfold d5, e1. apply hstore_dinv; [exact DI4| reflexivity| unfold K_DEF; lia| unfold DEF_USED; apply lor256_u64_4; lia]. }
      assert (BAND6 : PCONSTS_any F m6).
      { eapply pconsts_transport; [exact BAND5| exact MU6| exact WM6| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; lia]).
      assert (MC6 : MINVC F d5 st2 m6 c5).
      { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d4 d5 st2 m5 m6 _ c4 c5 LA5 LBL5 errv5);
          try first [exact V5'| exact REL5| exact WF5| exact CH5| exact SCR5| exact HP5| exact LR6'| exact AEF5| exact SO5| exact PAY5| exact CFG5
                    | exact IB15| exact IB25| exact IB35| exact ERR5| exact UP5| exact UR5| exact AUX5| exact AOK| exact BAND6| exact MU6| exact WM6
                    | exact MI6| exact ST6| (unfold P_V_OFF; exact V6)| exact REL6| exact (di_wf _ DI5)| reflexivity].
        all: try (unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: unfold zlength in *; lia. }
      assert (PR56 : presP F (W4 F) m5 m6).
      { eapply (presP_armW4 F st2 (LA5 ++ LBL5) m5 m6); [exact HP5| exact AOK| exact MU6| exact WM6|].
        repeat constructor; cbn [fst snd]; unfold P_S_OFF, P_SAVES_OFF; lia. }
      assert (EDH5 : d_h d5 = set_nthN slot (d_h d4) e1) by (unfold d5; destruct d4; reflexivity).
      assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)).
      { rewrite EDH5, nthN_nth, set_nthN_set_nth, nth_set_nth_same by (clear - SLT HL4; lia). reflexivity. }
      (* ---- the slot's stream at m6: aligned, outside the image, below SPF; its cursor cells ---- *)
      pose proof MC6 as (LA6 & LBL6 & errv6 & V6' & REL6' & WF6 & BAND6' & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6' & AUX6).
      pose proof (LibRepCur_def_align_r2 F d5 st2 m6 c5 slot z ds AOK MC6 SLT HPS5) as AL8. rewrite PWS5 in AL8.
      destruct (LR_ZSTRM m6 d5 (pws c5) LA6 LBL6 slot (ZO_def z ds) LR6 SLT HPS5 eq_refl) as (pz & Az & tz & INz & Z1 & Z2).
      rewrite PWS5 in Z1, Z2.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INz))
        as (R1z & R2z & R3z & R4z & R5z). cbn in R1z, R2z, R3z, R4z, R5z.
      destruct (LibRepCur_def_cells_r2 F d5 st2 m6 c5 slot z ds AOK MC6 SLT HPS5) as (PVP' & PVT & ni & ai & no & ao & CNI & CAI & CNO & CAO).
      rewrite PWS5 in PVP', PVT, CNI, CAI, CNO, CAO. rewrite Z.add_0_r in CNI.
      (* the statics cell of band A at SPF + 136 (= PDSL_STATICS) and sc_out's cell, at m6 *)
      pose proof BAND6 as (af6 & rp6 & _ & BA6 & _). unfold const_cells in BA6.
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _; _; _; _] _) BA6) as [_ BS6]. cbn [cells_size csize Nat.add] in BS6.
      replace (ac_sp F + P_BAND_OFF + Z.of_nat 40) with (ac_sp F + 136) in BS6 by (unfold P_BAND_OFF; lia).
      assert (SO_6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [| exact MU6| exact WM6| cbn; lia].
        eapply rw_cells_transport; [exact SO_4| exact MU5| exact WM5| cbn; lia]. }
      (* ==== +0x7e8: back from dsl_hset: the alignment check, level / strategy, the three cursor stores, dsl_u8 #3 ==== *)
      rewrite (ret_pc_even P_U4_RET_HSET) by (unfold P_U4_RET_HSET; cbn; lia).
      pose proof (u8_val_range c2 (to_bytes (d_prog d2))) as BR0. rewrite <- UB0 in BR0.
      pose proof (u8_val_range (set_pc c2 (u8_pc c2)) (to_bytes (d_prog d2))) as BR1. rewrite EP3 in UB1. rewrite <- UB1 in BR1.
      rewrite <- UB0, <- UB1.
      eapply (u4_s4 _ (ac_sp F) pv (A2 + 16) b0 b1 ni ai no m6 FR2 fc2);
        [ lia | lia | clear -A16; Z.div_mod_to_equations; lia | lia | exact AL8 | clear - Z2 R4z ALO AL CE; lia | clear - Y1 Y4 AH; lia
        | clear - Z1 Z2 R5z; lia | exact BR0 | exact BR1 | exact MI6 | exact CNI | exact CAI | exact CNO | exact BS6 | exact SO_6 | ].
      intros m7 z9 z11 z12 w18 w19 -> -> MU7 WM7 MI7 CNI7 CAI7 CNO7.
      (* the relation across the three cursor stores (LibRepCur_def_frame_r2) *)
      assert (CAO7 : rw_cells psegs m7 (pv + 32) [C4 ao]) by (eapply rw_cells_transport; [exact CAO| exact MU7| exact WM7| cbn; lia]).
      assert (MC7 : MINVC F d5 st2 m7 c5).
      { eapply (LibRepCur_def_frame_r2 F d5 st2 m6 m7 c5 slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2 + 16)) ao AOK MC6 SLT HPS5);
          [| exact WM7| exact MI7| ].
        - rewrite PWS5. eapply munch_weaken; [| exact MU7]. unfold sub_fp, cur_ivlsR. intros x Ox. cbn [outside] in Ox |- *.
          destruct Ox as (O1 & O2 & _). repeat split; lia.
        - rewrite PWS5. unfold zs_curwR. rewrite Z.add_0_r. split; [exact CNI7| split; [exact CAI7| split; [exact CNO7| exact CAO7]]]. }
      (* ==== the model: oc <- dsl_bounded Lz SC_OUT = the u16 by two u8D, mod 16385 ==== *)
      apply evt_done.
      eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz SC_OUT) (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|].
      pose proof (u8_step hp (ac_pay F) (ac_cfg F) d5 c5 REL6 DI5) as S3.
      unfold boundedD, u16D. destruct (u8D d5) as [lo d6] eqn:EU6. cbn [fst snd] in S3.
      destruct S3 as (ULO & REL7 & DI6 & MF56 & EA6 & EH6 & ET6 & EB6 & EP6 & EC6 & ES6 & EAN6 & EO6).
      pose proof (u8_step hp (ac_pay F) (ac_cfg F) d6 (set_pc c5 (u8_pc c5)) REL7 DI6) as S4.
      destruct (u8D d6) as [hi d7] eqn:EU7. cbn [fst snd] in S4 |- *.
      destruct S4 as (UHI & REL8 & DI7 & MF67 & EA7 & EH7 & ET7 & EB7 & EP7 & EC7 & ES7 & EAN7 & EO7).
      set (c7 := set_pc (set_pc c5 (u8_pc c5)) (u8_pc (set_pc c5 (u8_pc c5)))) in *.
      (* ==== +0x864 .. +0x8b4: dsl_u8 #3, s1 := lo, dsl_u8 #4, the u16 % 16385, avail_out := oc, jal deflateParams ==== *)
      apply implM_prefix'.
      pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7' & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
      pose proof (u8_pre_ofA hp F d5 st2 m7 c5 LA7 LBL7 AOK V7 REL6 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & PRE7 & _ & _).
      assert (PB7 : u8ro psegs m7 (mv_prog c5) (to_bytes (d_prog d5))) by (pose proof REL6 as (G1 & _); rewrite G1; unfold u8ro; exact PAY7).
      unfold P_V_OFF in V7, PRE7.
      eapply evt_cut.
      { eapply (dsl_u8_spec (ac_sp F + 504) c5 (to_bytes (d_prog d5)) m7 FR2 fc2); [exact V7| exact PB7| exact MEMI7| exact PRE7]. }
      intros ms8 (v11 & v12 & v13 & m8 & -> & MU8 & WM8 & MI8 & V8 & PB8).
      rewrite (ret_pc_even P_U4_RET_U8C) by (unfold P_U4_RET_U8C; cbn; lia).
      eapply (u4_s5 _ (ac_sp F) m8 FR2 fc2); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
      eapply evt_cut.
      { eapply (dsl_u8_spec (ac_sp F + 504) (set_pc c5 (u8_pc c5)) (to_bytes (d_prog d5)) m8 FR2 fc2);
          [exact V8| exact PB8| exact MI8| apply u8_pre_next; exact PRE7]. }
      intros ms9 (v11' & v12' & v13' & m9 & -> & MU9 & WM9 & MI9 & V9 & PB9).
      rewrite (ret_pc_even P_U4_RET_U8D) by (unfold P_U4_RET_U8D; cbn; lia).
      pose proof (u8_val_range c5 (to_bytes (d_prog d5))) as BRL. rewrite <- ULO in BRL.
      pose proof (u8_val_range (set_pc c5 (u8_pc c5)) (to_bytes (d_prog d5))) as BRH. rewrite EP6 in UHI. rewrite <- UHI in BRH.
      rewrite <- ULO, <- UHI.
      assert (CAO9 : rw_cells psegs m9 (pv + 32) [C4 ao]).
      { eapply rw_cells_transport; [| exact MU9| exact WM9| cbn; lia]. eapply rw_cells_transport; [exact CAO7| exact MU8| exact WM8| cbn; lia]. }
      eapply (u4_s6 _ pv lo hi _ _ ao m9 FR2 fc2); [lia| lia| exact BRL| exact BRH| exact MI9| exact CAO9| ].
      intros m10 w20 Ew20 MU10 WM10 MI10 CAO10.
      (* ---- the relation at m10: V's pc word twice (m7 -> m9), then the avail_out cursor (m9 -> m10) ---- *)
      assert (MU79 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m7 m9) by (eapply munch_trans; [exact MU8| exact MU9]).
      assert (WM79 : wmono psegs m7 m9) by (eapply wmono_trans; [exact WM8| exact WM9]).
      assert (BAND9 : PCONSTS_any F m9).
      { eapply pconsts_transport; [exact BAND7| exact MU79| exact WM79| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (ST9 : stk psegs m9 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST7| exact MU79| exact WM79| cbn; lia]).
      assert (MC9 : MINVC F d7 st2 m9 c7).
      { eapply (minvc_step1240 F d5 d7 st2 m7 m9 _ c5 c7);
          try first [exact AOK| exact MC7| exact BAND9| exact MU79| exact WM79| exact MI9| exact ST9| (unfold P_V_OFF; exact V9)
                    | exact REL8| exact (di_wf _ DI7)| reflexivity].
        all: try congruence.
        all: unfold P_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia. }
      assert (HPS7 : h_p (nthN slot (d_h d7) h_empty) = Some (ZO_def z ds)) by (rewrite EH7, EH6; exact HPS5).
      assert (PWS7 : nthN slot (pws c7) 0 = pv) by exact PWS5.
      assert (CNI10 : rw_cells psegs m10 pv [C8 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; lia]. eapply rw_cells_transport; [exact CNI7| exact MU79| exact WM79| cbn; lia]. }
      assert (CAI10 : rw_cells psegs m10 (pv + 8) [C4 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; lia]. eapply rw_cells_transport; [exact CAI7| exact MU79| exact WM79| cbn; lia]. }
      assert (CNO10 : rw_cells psegs m10 (pv + 24) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; lia]. eapply rw_cells_transport; [exact CNO7| exact MU79| exact WM79| cbn; lia]. }
      assert (MC10 : MINVC F d7 st2 m10 c7).
      { eapply (LibRepCur_def_frame_r2 F d7 st2 m9 m10 c7 slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2 + 16)) w20 AOK MC9 SLT HPS7);
          [| exact WM10| exact MI10| ].
        - rewrite PWS7. eapply munch_weaken; [| exact MU10]. unfold sub_fp, cur_ivlsR. intros x Ox. cbn [outside] in Ox |- *.
          destruct Ox as (O1 & O2 & _). repeat split; lia.
        - rewrite PWS7. unfold zs_curwR. rewrite Z.add_0_r. split; [exact CNI10| split; [exact CAI10| split; [exact CNO10| exact CAO10]]]. }
      (* ---- the model's level / strategy / out_cap are the machine's (choiceD 11 / 5, boundedD 16384) ---- *)
      assert (LV : -1 + Z.of_N (Z.to_N b0 mod 11) = b0 mod 11 - 1) by (clear - BR0; rewrite N2Z.inj_mod, Z2N.id by lia; cbn; lia).
      assert (STR : Z.of_N (Z.to_N b1 mod 5) = b1 mod 5) by (clear - BR1; rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (OCV : Z.of_N (Z.to_N (lo + 256 * hi) mod ((if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) + 1))%N
                    = (lo + 256 * hi) mod 16385).
      { clear - BRL BRH. replace (if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) with 16384%N by (vm_compute; reflexivity).
        rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
      set (oc := (lo + 256 * hi) mod 16385) in *.
      assert (OCR : 0 <= oc <= 16384) by (subst oc; pose proof (Z.mod_pos_bound (lo + 256 * hi) 16385 ltac:(lia)); lia).
      unfold BlkKeepC.WK in WK2. cbn [fst] in WK2. destruct WK2 as [LF2 SYMLO].
      pose proof (LibRepCur_def_rdi_r2 F d7 st2 m10 c7 slot z ds AOK MC10 SLT HPS7) as RDI.
      (* ==== the model: gzh <- hd_get ;; deflateParams_pm (no refusals in the r2 op) ==== *)
      apply evt_done. cbv beta zeta. rewrite ?LV, ?STR, ?OCV.
      apply implMD_hd_get11. cbv beta zeta.
      set (gzh := hd_lookup (zt_heads (d_t d7)) (ds_gzhead ds)) in *.
      destruct (deflateParams_pm gzh ds (mkZCall [] oc z) (b0 mod 11 - 1) (b1 mod 5)) as [ds' zr] eqn:ESP.
      (* ==== deflateParams(s, level, strategy) (the DU site, sp = SPF) ==== *)
      assert (SO_10 : rw_cells psegs m10 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { assert (SA : AddrU.img_lo <= PDSL_STATICS /\ PDSL_STATICS + 24 <= AddrU.img_hi) by (unfold PDSL_STATICS; lia).
        eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; clear - SA Z1 Z2 R5z; lia].
        eapply rw_cells_transport; [| exact MU79| exact WM79| cbn; clear - SA AL ALO CE; lia].
        eapply rw_cells_transport; [exact SO_6| exact MU7| exact WM7| cbn; clear - SA Z1 Z2 R5z; lia]. }
      assert (NTH7 : nthN slot (d_h d7) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}).
      { rewrite EH7, EH6, EDH5, nthN_nth, set_nthN_set_nth, nth_set_nth_same by (clear - SLT HL4; lia). reflexivity. }
      subst w20.
      (* a0 in the site's form: the slot's address word *)
      replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c7) 0)) by (rewrite PWS7; reflexivity).
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (deflateParams_siteO_r2 F d7 st2 m10 c7 slot z ds (Z.lor hnv DEF_USED) (b0 mod 11 - 1) (b1 mod 5) oc (A2 + 16));
          [ exact AOK | exact MC10 | exact DI7 | exact SLT | exact NTH7
          | exact (ZdHdrpApiU.used_set hnv)   (* revision 3: USED set in the slot's n (the model's first hstore) *)
          | exact SO_10
          | rewrite PWS7; unfold zs_curwR; rewrite Z.add_0_r; split; [exact CNI10| split; [exact CAI10| split; [exact CNO10| exact CAO10]]]
          | clear - Y1 Y4 AH; lia   (* revision 2: 0 <= sout < 2^64 (sc_out = A2 + 16, an arena payload) *)
          | exact OCR | pose proof (Z.mod_pos_bound b0 11 ltac:(lia)); lia | pose proof (Z.mod_pos_bound b1 5 ltac:(lia)); lia
          | exact (ZdRdiBlkDefU.lf2_d2_false ds _ _ LF2)
          | right; exact (ZdNoGuardU.rdi_deflate_bad_false gzh ds z 0 oc Z_BLOCK RDI)
          | exact (ZdRdiBlkDefU.symlo_c1_false ds _ _ SYMLO)
          | unfold P_U4_RET_PARAMS; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FRM2 ]. }
      cbv beta. intros ms11 PO11. unfold dpar_postO in PO11. rewrite ESP in PO11.
      destruct PO11 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc11 & m11 & -> & FRM11 & RCR & MC11 & DI11
                        & CUR11 & OLEN & OBY & OUT11 & SO_11 & PR1011).
      (* the two locals (pend / bits, zeroed at +0x7a8) carried from m5 to m11 *)
      assert (LOC11 : forall A, (A = ac_sp F + 1152 \/ A = ac_sp F + 1204) -> rw_cells psegs m5 A [C4 (Z_to_bv 64 0)] ->
                      rw_cells psegs m11 A [C4 (Z_to_bv 64 0)]).
      { intros A HA R5.
        assert (R10 : rw_cells psegs m10 A [C4 (Z_to_bv 64 0)]).
        { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; clear - HA PVT ALO CE; lia].
          eapply rw_cells_transport; [| exact MU79| exact WM79| cbn; clear - HA; lia].
          eapply rw_cells_transport; [| exact MU7| exact WM7| cbn; clear - HA PVT ALO CE; lia].
          eapply rw_cells_transport; [exact R5| exact MU6| exact WM6| cbn; clear - HA; lia]. }
        eapply (rw_cells_presP_keepO F (winVP F) m10 m11); [exact R10| exact PR1011| clear - HA; lia| cbn; clear - HA AAB AB47; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - HA Ha X. lia. }
      pose proof (LOC11 _ (or_introl eq_refl) L0') as LP11. pose proof (LOC11 _ (or_intror eq_refl) L3') as LB11.
      (* ==== the model: rc ; deflatePending14_m ds' ; the second hstore ==== *)
      rewrite (ret_pc_even P_U4_RET_PARAMS) by (unfold P_U4_RET_PARAMS; cbn; lia).
      apply evt_done. cbv beta zeta.
      destruct (deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in *.
      set (d8 := sd_h d7 (set_nthN slot (d_h d7) e2)) in *.
      assert (HL7 : length (d_h d7) = 16%nat) by exact (vw_h_len _ (di_wf _ DI7)).
      assert (EDH8 : d_h d8 = set_nthN slot (d_h d7) e2) by (unfold d8; destruct d7; reflexivity).
      assert (NTH8 : nthN slot (d_h d8) h_empty = e2).
      { rewrite EDH8, nthN_nth, set_nthN_set_nth, nth_set_nth_same by (clear - SLT HL7; lia). reflexivity. }
      (* ==== +0x8b8: s1 := rc ; deflatePending(s, &pend, &bits) (the DU site) ==== *)
      apply implM_prefix'.
      rewrite PWS7.
      eapply (u4_s7 _ (ac_sp F) pv (Z_to_bv 64 (zr_rc zr)) m11 FR2 fc11); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
      replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c7) 0)) by (rewrite PWS7; reflexivity).
      eapply evt_cut.
      { eapply (deflatePending_siteO_r2 F d8 st2 m11 c7 slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) (Z_to_bv 64 0) (Z_to_bv 64 0));
          [ exact AOK | exact MC11 | exact SLT | exact NTH8 | exact LP11 | exact LB11
          | unfold P_U4_RET_PEND; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM11 ]. }
      cbv beta. intros ms12 PO12. unfold dpd_postO in PO12. rewrite EPD in PO12.
      destruct PO12 as (w0 & w1 & w2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & w3 & w4 & w5 & w6 & fc12 & m12 & -> & FRM12
                        & PRC & PENDR & BITSR & MC12 & LP12 & LB12 & PR1112).
      exact (u4_tail_pend F d st m AOK c scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK V A16 CE ALO AAB AB47 AL AH RM1 RM3 slot hnv z ds st2 FR2 c2 pv SLT A2 Y1 Y4 Y5 b0 b1 d4 m4 LM_4 HN_4 SH2_4 MF04 m5 MU5 WM5 PR05 LA5 LBL5 HP5 m6 MU6 WM6 LA6 LBL6 HP6 pz Az tz INz Z1 Z2 R4z R5z PVP' PVT no m7 MU7 WM7 lo d6 MF56 hi d7 MF67 LA7 LBL7 HP7 m9 m10 MU10 WM10 MU79 WM79 PWS7 OCR ds' zr m11 RCR DI11 CUR11 OLEN OBY OUT11 SO_11 PR1011 prc pend pbits EPD NTH8 w0 w1 w2 g1 g2 g3 g4 g5 g6 g7 w3 w4 w5 w6 fc12 m12 FRM12 PENDR BITSR MC12 LP12 LB12 PR1112).
  Qed.

  (**     /       the budget lift. Op 4 keeps its budget under the stream facts BudKeepC.PSd (11-15 BudConc.v l.118-119
      bud_keep_params, BlkConc.v l.112-113 blk_keep_params; the r2 op 4 is the 11-15 op, so the PSd rows stay), so the lift is
      ArmBud_r2.arm_stmtPxB_of PSd 4 LR_PSD with the     field LR_PSD of sites/du/LibRepBud_r2.v (         ) *)
  Hypothesis LR_PSD : LR_PSD_stmt librep hp.
  Hypothesis BK4 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.
  Hypothesis BKK4 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.

  Theorem U_A04_proof : U_A04_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A04_stmt.
    exact (arm_stmtPxB_ofP zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 4%N LR_PSD U_A04_core BK4 BKK4).
  Qed.
End ArmU4.
