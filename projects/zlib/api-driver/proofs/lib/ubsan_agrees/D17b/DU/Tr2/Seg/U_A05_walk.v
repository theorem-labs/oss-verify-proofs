(*                       the machine pieces of ARM 5 (OP_DEF_TUNE) on the r2 UBSAN pin (api         ,            ,
   lps         ), INLINED in target_run, entry target_run+0x1120 (P_ARM_ENTRY 5 of D17b/DU/Tr2/PSpFrame).
   Route: the 11-15 D17b/DP/Sp/A5PO_head.v (op5_s0 / op5_ops / op5_chain / op5_args / op5_note / op5_post) and the tail
   pieces of D17b/DP/Sp/P_tails.v, carried to the r2 UBSan code (        UBSan section: dsl_step inlined, the plain
   shape): V = SPF+504, frame 1312, band C word SPF+56 = 0xff80, band B words SPF+224 = FNV basis and SPF+256 = FNV prime.
   r2 UBSan differences from the plain ladder: the seven operand bytes come from seven out-of-line calls to dsl_u8
   (the w2-built D17b/DU/Sp/U_u8.dsl_u8_spec), all made before the NULL test; there is no op spill word.
   Read off the frozen UBSan pin (            , symbol + offset):
     +0x1120  add a0,sp,504 ; li a1,0 ; jal want_def                                                  (u5_s0)
     +0x112c  mv s0,a0 ; then 7 x [add a0,sp,504 ; jal dsl_u8 ; mv rX,a0] into s1 s2 s3 s4 s6 s7, the 7th in a0
                                                                                                      (u5_reads)
     +0x1180  beqz s0 -> +0x1d44                                                                      (u5_test)
     +0x1184  ld t2,56(sp) (0xff80) ; the chain 1 + c mod 128 ; the three u16 mod 259 by the reciprocal ; a0..a4 ;
              jal deflateTune                                                                         (u5_args)
     +0x1224  mv s0,a0 ; fmt ; add a0,sp,504 ; a2..a6 = good lazy nice chain rc ; jal dsl_note           (u5_note)
     +0x124c  snez s10,s0 ; j +0x18ac                                                                 (u5_post)
     +0x1d44  li s10,2 ; j +0x18ac                                                                    (u5_skip)
     +0x18ac  add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944                         (u5_t18ac)
     +0x2944  the accounting tail: digest, last_rc, the rc's counter ; to +0x29a0 (P_ARM_EXIT)         (u5_tail) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A05_walk () := KReplay.lz_vm "#$D,I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!v0:5!ux$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=powC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib3Mem7mem_invC:!sjU4D17b2DU5DUImg5psegs!tZ[4Step8rw_cellsC;!t\]3Tr28PSpFrame;P_BANDC_OFF!s{l<const!tx&!yz25Logic3and!{M@Z!y@@t!vd\Exec3ev!sg\6MState2MS!sh[5!vA$3mkRC!~g@7Z_to_bvC<!w\a3Seg:U_A05_walk=P_U5_RET_TUNE!t'r8u5_chain!s~r7u5_goodK!#4^B2!w\[8PropExec7seg_rom!so\StepFast;sf_evt_stepK!#8AC1!x{AD!x{&_obligation_1K!#7B?5Instr5instr06!sRHmsize04!w+<4bool0!tFB!#8b&4tree02!sSO1!xND!sH3!#3T$2eq01I!s@;!#:b;!#=lA:fetch_wordI!v0A0!vPB2!tPZ8is_ecall!tN=prod00I!xxM!tz>!sr$1!#>0ADecodeC:d!s-$_any!|8d?sf_install_load!{qA6bv_add!#@#H4sext!uh<3nat!#A`-!sE71!wB=list00!t|A:bv_extract!#C[?1!y9K6BvBase@le_bytes_to!za$K!yyY>!#F9&resul!ue$!vv?3Sem4core00K!sOJ1!wpI9bvmap_set!yfhload8_direc!xn=!x0%2I!#=`ZCells4cell00K!skf!#A%<4lnot!#B~k8P_VH_OFF!v8B1!wQd=sf_addr_ztobv!uU<6of_natC!#7i68eq_trans!|wA;bv_unsigned!#>Cc9b_addsext!#H}_D!t_'_!#=U&add!vrd6!vr$!wbe7sf_refl!w<<ind_r!vjd5v_an!#N^<4lan!v2\7ZBridgeBinr64!xn+_lit!syc6zr_litI4!u-&9micromega:ZM!s1';!uC%!t,$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#@^=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#>Q<!v>%!t8J5!t8E7!wo<8B!uq&C!z@@CZ!sT$Checker_sound!sXA=!sX0C!zT<4fin!#BDA3Sem5alu64!#J}Galuop0:!#Nadalu_and!#LnM:!#6+c8sf_congT!tDN8!v5N1!v5d8!v5$ddi!w#ev_slliw!#<`@8bv_swrap!#=m<shiftl!y[I32!vLN3!szFlow32!#JEIz!#>%]!vU,w!vU%!y8N<!#<Mflui!wpA9bv_!#AP%!sNDconca!v&e5b_lui!v$N!{fe4v_or!#g-<lor!#>RbA!#?G-_l!#41J!zq%9!uWd6alu_o!#Bpd6v!#3,$!|QD2w0!t;[!#dV%6w0!#Bk^!#4@0tiu!xM=b2z!xj>tb!#eCAbv_wrap!#G276!#G2$!yTc;zr!yJ$_lit!#DY?1!t8d!vL&_b2z!z`N5!wmd9alu!tI%!#lI?3!x~gaddiw!#7Zf!so$!#4XM;!#7Zfmul!zm=mul!xqc6zr_lor!~BE7mul_div!#gGHul!#@9g5m_mul!w:NB!w:g!#T']4StepF!#T}6!#S$e!#FN$dd!#5|grliw!#BoAr!~rN7!|pg!tc%!x0fsub!|D=op!#E`<3sub!ulN2!xBisub!#9G77f_equa!~`=7add_0_r!#:,;sym!sc<9add_assoc!u<[!#=S%;lit!{I$lit!}bN!#8+\!#N&&:sf!#a%$MR!srd!#Nv&!#^nhbtgt!|l=moduloK!#T,?!#[y/3!#VGC5Psatz06!sOK2!tLN!sRO1!#@@?!#YJE!sIF5!}u=di!#gc<7div_mod!#\_E7!#ZWH!#yB85False00!tW<=mod_pos_bound!wxK4!v7>3P!#|^$!vXC6!$&Nq6u5_l1!s|x64!v7K5!sOK7!$,Dusw32!$/Curecip!vuv!t|u!ws$or!$:UV2DU2Sp6USpTac:byte_cases!~==eqb!t7d8zforall!#>`<6eqb_eq!vGr9P_U5_ARGS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** r2 UBSan code points of arm 5 (symbol + offset)                    *)
(* ===================================================================== *)
Definition P_U5_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1120)).      (** = P_ARM_ENTRY 5 *)
Definition P_U5_RET_WD : Z := (addr! (AddrU.f_target_run + 0x112c)).     (** ra of the jal want_def *)
Definition P_U5_TEST : Z := (addr! (AddrU.f_target_run + 0x1180)).       (** ra of the 7th jal dsl_u8: the NULL test *)
Definition P_U5_ARGS : Z := (addr! (AddrU.f_target_run + 0x1184)).       (** s live: the arithmetic *)
Definition P_U5_RET_TUNE : Z := (addr! (AddrU.f_target_run + 0x1224)).   (** ra of the jal deflateTune *)
Definition P_U5_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x124c)).   (** ra of the jal dsl_note *)
Definition P_U5_SKIP : Z := (addr! (AddrU.f_target_run + 0x1d44)).       (** want_def gave NULL: rc 2 *)
Definition P_U5_T18AC : Z := (addr! (AddrU.f_target_run + 0x18ac)).      (** the loop registers re-set, then P_ACCT *)
Definition P_U5_FMT : Z := AddrU.a_target_run_36.                         (** "def_tune g=%d l=%d n=%d c=%d rc=%d\n" *)

Lemma P_U5_ENTRY_arm : P_U5_ENTRY = P_ARM_ENTRY 5.
Proof. vm_compute. reflexivity. Qed.
Lemma P_U5_ACCT_eq : (addr! (AddrU.f_target_run + 0x2944)) = P_ACCT.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** the seven operand reads (seven dsl_u8 calls)                      *)
(* ===================================================================== *)
(** V's cell record after [n] dsl_u8 reads, and the [i]-th byte read *)
Fixpoint u5_vs (v : vmc) (n : nat) : vmc :=
  match n with O => v | S n' => set_pc (u5_vs v n') (u8_pc (u5_vs v n')) end.
(** a notation, not a definition: the walk's registers then hold the very term the continuations name (no delta step in
    unification:    's 2 s limit) *)
Notation u5_b v P i := (u8_val (u5_vs v i) P) (only parsing).

Lemma u5_vs_prog : forall v n, mv_prog (u5_vs v n) = mv_prog v.
Proof. intros v n. induction n as [|n IH]; [reflexivity| cbn [u5_vs]; exact IH]. Qed.
Lemma u5_pre_vs : forall vA v P n, u8_pre vA v P -> u8_pre vA (u5_vs v n) P.
Proof. intros vA v P n H. induction n as [|n IH]; [exact H| cbn [u5_vs]; apply u8_pre_next; exact IH]. Qed.
(** keep [u5_vs v n] folded in the walk (its unfolding duplicates V's record n-fold) *)
#[local] Arguments u5_vs : simpl never.
Lemma u5_b_range : forall v P i, 0 <= u5_b v P i < 256.
Proof. intros v P i. apply u8_val_range. Qed.

(** the values the arm passes to deflateTune (the 11-15 t5_good / t5_chain) *)
Definition u5_good (lo hi : Z) : Z := (lo + 256 * hi) mod 259.
Definition u5_chain (c : Z) : Z := 1 + c mod 128.

(** the u16 mod 259 by clang's reciprocal, SYMBOLICALLY (     no 2 s sentence; the 11-15 t5_cases2 enumerated 65536 cases).
    The r2 UBSan code: [sllw hi,8 ; or lo] (the u16 x), [mul x,64777 ; srlw 24] (the quotient), [mul 259 ; sub ; and 0xffff].
    The one arithmetic fact: x * 64777 = 2^24 * (x / 259) + (27 * (x / 259) + 64777 * (x mod 259)), the last term < 2^24. *)
Lemma u5_l64 : forall y, 0 <= y < 2^64 -> Z.land y 18446744073709551615 = y.
Proof. intros y H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma u5_l16 : forall y, 0 <= y < 2^16 -> Z.land y 65535 = y.
Proof. intros y H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma u5_w32 : forall y, 0 <= y < 2^32 -> bv_wrap 32 y = y.
Proof. intros y H. unfold bv_wrap. assert (E : bv_modulus 32 = 2^32) by reflexivity. rewrite E. apply Z.mod_small. exact H. Qed.
Lemma u5_sw32 : forall y, -2^31 <= y < 2^31 -> bv_swrap 32 y = y.
Proof.
  intros y H. unfold bv_swrap, bv_wrap.
  assert (E1 : bv_modulus 32 = 2^32) by reflexivity. assert (E2 : bv_half_modulus 32 = 2^31) by reflexivity.
  rewrite E1, E2. rewrite Z.mod_small by lia. lia.
Qed.
Lemma u5_lor : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (bv_swrap 32 (Z.shiftl hi 8)) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite u5_sw32 by lia. rewrite u5_l64 by lia. apply lor_bytes; lia.
Qed.
Lemma u5_recip : forall x, 0 <= x < 65536 -> Z.shiftr (x * 64777) 24 = x / 259.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 24) with 16777216.
  pose proof (Z.div_mod x 259 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as R.
  set (q := x / 259) in *. set (r := x mod 259) in *. clearbody q r.
  symmetry. apply (Z.div_unique (x * 64777) 16777216 q (27 * q + 64777 * r)); [left; lia| lia].
Qed.

(** [e = u5_good lo hi] for the register term [e] zstep leaves (a function of the bytes [lo], [hi]) *)
Ltac u5_good_solve lo hi :=
  unfold u5_good;
  rewrite !(u5_lor lo hi) by lia;
  let x := fresh "x" in
  set (x := lo + 256 * hi);
  let HX := fresh "HX" in
  assert (HX : 0 <= x < 65536) by (unfold x; lia);
  clearbody x;
  rewrite (u5_l64 (x * 64777)) by lia;
  rewrite (u5_w32 (x * 64777)) by lia;
  rewrite (u5_recip x HX);
  let E := fresh "E" in let R := fresh "R" in
  pose proof (Z.div_mod x 259 ltac:(lia)) as E; pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as R;
  rewrite (u5_sw32 (x / 259)) by lia;
  rewrite ?(u5_l64 (x / 259)) by lia;
  rewrite ?(u5_l64 (x / 259 * 259)) by lia;
  rewrite ?(u5_l64 (x + - (x / 259 * 259))) by lia;
  rewrite (u5_l16 (x + - (x / 259 * 259))) by lia;
  lia.
(** rewrite the register value(s) that are [u5_good lo hi]: the [and ..,0xffff] results holding [hi << 8] *)
Ltac u5_good_fix lo hi :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with Z.land _ 65535 => idtac end;
      lazymatch e with context [Z.shiftl hi 8] => idtac end;
      let H := fresh "H5" in
      assert (H : e = u5_good lo hi) by (u5_good_solve lo hi);
      rewrite H; clear H
    end
  end.
(** the same for the chain byte (the 11-15 t5_find1) *)
Ltac u5_find1 x :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with x => fail | _ => idtac end;
      lazymatch e with context [x] => idtac end;
      lazymatch e with u5_chain _ => fail | _ => idtac end;
      let f := eval pattern x in e in
      lazymatch f with ?g _ =>
        let H := fresh "H5" in
        pose proof (byte_cases (fun a => Z.eqb (g a) (u5_chain a)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as H;
        cbv beta in H; apply Z.eqb_eq in H; rewrite H; clear H
      end
    end
  end.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
(** +0x1120: want_def(V, NULL) *)
Lemma u5_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_want_def) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U5_ENTRY, P_U5_RET_WD in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep. exact K.
Qed.

(** one [jal dsl_u8] with V at [vA]: apply the w2-built U_u8.dsl_u8_spec and come back at its ra *)
Ltac u5_call V PB MI PRE :=
  eapply evt_cut; [ eapply dsl_u8_spec; [exact V| exact PB| exact MI| exact PRE] | ];
  let ms := fresh "ms" in let PO := fresh "PO" in
  intros ms PO; unfold dsl_u8_post in PO;
  destruct PO as (?y11 & ?y12 & ?y13 & ?mN & -> & ?MUc & ?WMc & ?MIc & ?Vc & ?PBc);
  rewrite ?ret_pc_even by (cbn; lia).

Definition P_U5_R3 : Z := (addr! (AddrU.f_target_run + 0x1150)).         (** ra of the 3rd jal dsl_u8 *)

(** +0x112c: s0 := pv ; the first three dsl_u8 reads into s1, s2 and a0 *)
Lemma u5_reads_a : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (u5_vs v 3) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_R3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (u5_b v P 0))
                      (Z_to_bv 64 (u5_b v P 2)) y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 (u5_b v P 1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U5_R3) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V0 PB0 MI0 PRE K. unfold P_U5_RET_WD, P_U5_R3 in *.
  pose proof (fun n => u5_pre_vs (SP + 504) v P n PRE) as PREn.
  assert (PBn : forall m0 n, u8ro psegs m0 (mv_prog v) P -> u8ro psegs m0 (mv_prog (u5_vs v n)) P)
    by (intros m0 n H; rewrite u5_vs_prog; exact H).
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call V0 (PBn m 0%nat PB0) MI0 (PREn 0%nat).
  change (set_pc (u5_vs v 0) (u8_pc (u5_vs v 0))) with (u5_vs v 1) in Vc.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc (PBn _ 1%nat PBc) MIc (PREn 1%nat).
  change (set_pc (u5_vs v 1) (u8_pc (u5_vs v 1))) with (u5_vs v 2) in Vc0.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc0 (PBn _ 2%nat PBc0) MIc0 (PREn 2%nat).
  change (set_pc (u5_vs v 2) (u8_pc (u5_vs v 2))) with (u5_vs v 3) in Vc1.
  rewrite ?u5_vs_prog in PBc1.
  pose proof (munch_trans _ _ _ _ (munch_trans _ _ _ _ MUc MUc0) MUc1) as MU.
  pose proof (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WMc WMc0) WMc1) as WM.
  exact (K _ _ _ _ Vc1 PBc1 MIc1 MU WM).
Qed.

(** +0x1150: the last four dsl_u8 reads into s3, s4, s6, s7 and a0 *)
Lemma u5_reads_b : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) (u5_vs v 3) -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (u5_vs v 7) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_TEST) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9
                      (Z_to_bv 64 (u5_b v P 6)) y11 y12 y13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 (u5_b v P 2)) (Z_to_bv 64 (u5_b v P 3)) x21
                      (Z_to_bv 64 (u5_b v P 4)) (Z_to_bv 64 (u5_b v P 5)) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U5_TEST) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (u5_b v P 2)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_R3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V0 PB0 MI0 PRE K. unfold P_U5_R3, P_U5_TEST in *.
  pose proof (fun n => u5_pre_vs (SP + 504) v P n PRE) as PREn.
  assert (PBn : forall m0 n, u8ro psegs m0 (mv_prog v) P -> u8ro psegs m0 (mv_prog (u5_vs v n)) P)
    by (intros m0 n H; rewrite u5_vs_prog; exact H).
  (* mv s3,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call V0 (PBn m 3%nat PB0) MI0 (PREn 3%nat).
  change (set_pc (u5_vs v 3) (u8_pc (u5_vs v 3))) with (u5_vs v 4) in Vc.
  (* mv s4,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc (PBn _ 4%nat PBc) MIc (PREn 4%nat).
  change (set_pc (u5_vs v 4) (u8_pc (u5_vs v 4))) with (u5_vs v 5) in Vc0.
  (* mv s6,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc0 (PBn _ 5%nat PBc0) MIc0 (PREn 5%nat).
  change (set_pc (u5_vs v 5) (u8_pc (u5_vs v 5))) with (u5_vs v 6) in Vc1.
  (* mv s7,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc1 (PBn _ 6%nat PBc1) MIc1 (PREn 6%nat).
  change (set_pc (u5_vs v 6) (u8_pc (u5_vs v 6))) with (u5_vs v 7) in Vc2.
  rewrite ?u5_vs_prog in PBc2.
  pose proof (munch_trans _ _ _ _ (munch_trans _ _ _ _ (munch_trans _ _ _ _ MUc MUc0) MUc1) MUc2) as MU.
  pose proof (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WMc WMc0) WMc1) WMc2) as WM.
  exact (K _ _ _ _ Vc2 PBc2 MIc2 MU WM).
Qed.

(** +0x112c: s0 := pv ; the seven dsl_u8 reads into s1 s2 s3 s4 s6 s7 and a0 *)
Lemma u5_reads : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (u5_vs v 7) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_TEST) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (u5_b v P 0))
                      (Z_to_bv 64 (u5_b v P 6)) y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 (u5_b v P 1)) (Z_to_bv 64 (u5_b v P 2)) (Z_to_bv 64 (u5_b v P 3)) x21
                      (Z_to_bv 64 (u5_b v P 4)) (Z_to_bv 64 (u5_b v P 5)) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U5_TEST) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V0 PB0 MI0 PRE K.
  apply (u5_reads_a Q SP pv v P m F fc); [exact SP0| exact SPB| exact V0| exact PB0| exact MI0| exact PRE|].
  intros m1 z11 z12 z13 V1 PB1 MI1 MU1 WM1.
  apply (u5_reads_b Q SP pv v P m1 F fc); [exact SP0| exact SPB| exact V1| exact PB1| exact MI1| exact PRE|].
  intros m2 w11 w12 w13 V2 PB2 MI2 MU2 WM2.
  exact (K m2 w11 w12 w13 V2 PB2 MI2 (munch_trans _ _ _ _ MU1 MU2) (wmono_trans _ _ _ _ WM1 WM2)).
Qed.

(** +0x1180: beqz s0 -> +0x1d44 *)
Lemma u5_test : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 -> evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_SKIP) fc None m (seg_rom psegs))) ->
  (pv <> 0 -> evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_ARGS) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_TEST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KS KL. unfold P_U5_TEST, P_U5_SKIP, P_U5_ARGS in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B. try clear B. exact (KS eq_refl).
  - br_f B. try clear B. exact (KL PNZ).
Qed.

(** +0x1184: the chain 1 + c mod 128 ; the three u16 mod 259 ; s1..s4 and a0..a4 ; jal deflateTune(s, good, lazy, nice, chain) *)
Lemma u5_args : forall (Q : machine_state -> Prop) (SP pv b0 b1 b2 b3 b4 b5 b6 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_BANDC_OFF) (const_cellsC SP) ->
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 -> 0 <= b5 < 256 -> 0 <= b6 < 256 ->
  (forall (z5 z6 z15 z16 z17 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_RET_TUNE) (Z_to_bv 64 SP) x3 x4 z5 z6 (Z_to_bv 64 0xff80) (Z_to_bv 64 pv) (Z_to_bv 64 (u5_chain b6))
                      (Z_to_bv 64 pv) (Z_to_bv 64 (u5_good b0 b1)) (Z_to_bv 64 (u5_good b2 b3)) (Z_to_bv 64 (u5_good b4 b5))
                      (Z_to_bv 64 (u5_chain b6)) z15 z16 z17
                      (Z_to_bv 64 (u5_good b0 b1)) (Z_to_bv 64 (u5_good b2 b3)) (Z_to_bv 64 (u5_good b4 b5)) x21
                      (Z_to_bv 64 b4) (Z_to_bv 64 b5) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_deflateTune) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b0) (Z_to_bv 64 b6) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) (Z_to_bv 64 b2) (Z_to_bv 64 b3) x21 (Z_to_bv 64 b4) (Z_to_bv 64 b5) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_ARGS) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_U_A05_walk ()) [] "#/}jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2g0000S10p-0pB1000g0017S11Q!s%:g001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g003`S1=Q12Q13Q17!s\%>O1!tb%S1?g004BQ!t=$4nS1@!t4$!t+&AO1S1BQ1<O2!sh'!t0$CO1S1DQ1<!s%bg005SS1Eg005oS1FQ!ud4!s%C@!s%$!t}&GO1S1HO1S1IO1S1JO1!s>%K!s/%!s$3fQO2Q!tK$6MS1LfRQ!tP6@!s/'!v&$MO1S1N!so22g006jS1O!sf'!t]&P!s6$:O1O2S1Q!sM$7Gg008KS1RfJ!s7$9SQ1RfKQ1LfTg00:Y!s<$;nfTO1O4g00=DS1S!tt%=_S1TfS!sH$>=S1UfS!u$-!xd$VO1S1WO1S1XO2O2S1YQ!s%6!wJ3>YS1ZQ1Rfbg00?ZS1[g00@\S1\g00A^S1]Q1;g00BDO2Q!s3$faO2S1^fTfSf4f3!s;%Q!x/<@!s%4!wq$_O1S1`O1S1aO1S1b!vU%c!wn3S1dO2S1e!tI&`O2S1fQ!tc'CaS1gfY!w+%hQ!s@-E9S1if_f^!v%%j!tt'if]f\!s:%k!s:,[fZ!s:%lQ1hf2f1f0Q1jQ1kQ1lfH!tJ&[O2S1m!s3&ZO2S1nfGfFfEfDfCfBfAf@OOfW!v-:!uz2!s>+`!uh3!ur/oO2S1pfVg00FPS1qQ1<O1S1rfXg00G2S1sQ1RO1O7O3i203z17pB1120i213z16!s3$1i223z15!s3$2i232z!s?%3i242z!s>%4g00H;S1tQ1Rf^Q1\fQ!u_&]O2S1ufPfOfNfMfL!s=&\O2S1vQ!v-+UO2S1wfKfJfIfH!v6%Q1n!sD&YO2S1x!s3&XO2S1yfD!s5&WO2S1z!s3&VO2S1{!vm'f?f>f=f<OOS1|fS!vx4@!vx-!s55!wA/!}L&}O1S1~O1S20O1S21O1S22O1S23!sF$24!w?&25!wN-2S26fRQ1rfTQ!w7&g00IHS27Q1C!t]$!tB54!xZ4!s22K!t7%8!xc429!s95:g00IkS2;Q1CQ2:O2O3S2<g00J^g00KJg00L6S2=Q27Q1B!ta$GO1S2>Q2;!s7&!s}$!s^$?!sL'P!sD-8!sD%!sA$3Q!vB%@!so$JO1S2AQ2;Q2@Q2A!sj%BO5S2!ur%6O1S2DQ1[g00LVS2EQ1<Q!s+@g00MC!{1%2Fg00N0S2GQ1<f<O2Q2FO4Q!s5%GO2S2H!s8-Q1eO2S2I!ss'F!s='{O2S2J!sP$!sd+PO2S2K!tL1!sW+xO2S2L!sW$S2M!sX&KO2S2N!sR2f@!tc&S2OO4S2P!t/+QO2S2Q!u[7!sa'E!sa+R!tG'mO2S2S!sO3B!sO+T!t,+NO2S2U!t#9D!sV+V!s8&IO2S2W!sN3>!sN+XO4!v:$1r!wb=!s\'F!s\+Y!u,'vO2S2Z!sO3C!sO+[O4S2\!s=&OO2S2]!w@:yO2S2^!s]&_!sX&JO2S2`!t,3?!t,+a!xF,Q1uO2S2b!u7>Q1nO2S2c!sc&d!s<'wO2!t13A!t1+e!w?+MO2S2f!t$:zO2S2g!sZ&h!sX&HO2S2i!t&3=!t&+j!wC%O4!#4r5!~l$25O1S2kO!#3y,l!#3y1O7S2mg00NRS2nQ1=Q1DO1S2o!t;$DQ2<O2S2pO2g00NlS2qQ2og00OFS2rQ1RQ26O2Q2pO3dQ2ng00PHS2sg00PhS2tO2S2uQ2qQ!s9$QHS2vQ2<O1Q2t!sW%Q1=g00RHS2wg00RhS2xQ1!tu$yO1S2zQ2GQ2yg00STS2{Q!sD$Q2CQ2DO4O2S2|O2!t,$zg00T4S2}!t,&|O3dg00TeQ1R!u_'fTg00V6S2~!vG$ug00V[S30Q2@Q1;Q2BO3O3S31g00WFS32Q!s%7g00WeS3!#7}$34O1S35O1S36O1S37O1S38!sA%9g00XDS3:Q1>O1g00Xd!#?#$YM!s-&kf0O1O4i252bspB0125Q1e!#4u$ZkS3;Q!v3$\3S3<Q1!zr${Q!s1$g00\\g00]EQ1B!y1$?f0!}5=!s+%jQ2i!yM%3=Q2fQ2hO4Q!#3m+!{3&fLO2S3>Q2eO4S3?!zz+RO2S3@!sS'\Q!}=,RQ2`Q!|W%S3A!~hE!#6v$S3BQ2bQ2VO4S3CQ2KQ!#5W+!#=I%^O2S3DO2S3E!sq:S!sq&FQ2JQ!#58$!#5-'_Q2WQ!#4L$S3GO4S3HO4O5fTQ!xn%26!|@&2!t1$IO3fSQ1rO5fUO4O2i261x!w[$6Q3;Q10Q2mO2S3Jg00^5Q1RfTQ1Lf]Q1FQ2!x_$KO2S3Lg00_FS3Mg00_fS3Ng00`kS3O!t;%g00b0!s^$g00bNO2O1O2O1Q3MQ3NQ3OQ1eO1S3Pg00c`S3QQ3NO1O3O3Q39Q1eQ31f8!|D%!s@$Q2G!s^$PO2!}V$d@Q31!te%2AO2S3RQ1LQ!tc$eOQ39!#Ju%eoS3SQ1<!sS$!#3<$Lg00fMS3T!|%%O2S3U!#=&$!#Hj%Q3R!sb$g7Q1uQ2@!|=$g00hBS3V!t>&O6g00iT!s4$Q3KQ39!tz$1!sC%5O5O:g00j\Q3JO1O;g00keS3W!{X%lCS3XQ1w!#<y$3Y!x3$qQ1<f0!vZ+mJS3ZfVQ1dO2O2S3[O3i271b!wn$7Q3WQ11fU!t@$q!y^+Q3Zf0!sY$S3\O2S3]Q!s_%81z!s_$!vp%!sT-U!t/+^O2Q!v2&wO2S3_g00mhS3`fUg00o;S3a!t>%3Qg010BS3bO1Q3:Q3bO1g010nS3cQ11f1O2S3dg011LS3eQ11!sE$1jS3fg012NS3g!s;'39S3hg013XS3iQ3ig0148S3jg014XS3kQ!sQ&Q3hQ!sG$Q!sB$5<S3l!sB;`S3mQ11g016KS3!wZ$1TO2S3og016nS3pg017US3q!sA$5O2S3rO4g0188S3sO7S3tQ!t,9Q!t$$Q3rg018XS3uQ!t-&XO2S3vO4Q3sO7O7S3wQ1qQ3iO1Q!u;9Q!t2EQ3ug019?S3x!s7$!t8%PO2S3yQ1;O3S3z!t@-{O8g019b!sz,jO2S3|g01:Df0f2Q2nQ2sQ2=O2S3}!#:G&1;6f0f2O2Q2=O!w|$;b!vQ%f1O3O4S3~i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!z-$<S40!su$SQ1EQ1Tf0O2S41Q1Uf0Q!#Si%42!sE,1O2S43Q1Uf1Q1QO2O2!#Y]$pB1!ss$4f0fVf2O2i2=7__arith!tE$=O2O2O6!{s2Q3_!{F&Q3^O3e!sE6!{Y&eO2S45!sP43Y!s5%g01<AS46g01<iS47!}s&3S48g01=US49!~-'!tS+48Q3^Q1<eO3Q!#Oz$_!#8{;3=Q2IQ2hO4S4:Q2QQ3?O4Q3@Q!#9\&3HO4fTQ2lfSQ1rfU!#>#&Q!#MV8@!#O/3@!#Me3!s++H!#M8%4;O1S4<!#MP34=!s95!#M'$CQ4>O2O3S4?g01>^S4@Q47!#MW,@!#[=$4!s'$B!#MA+!sy$!#MA&!sQ%MO1S4C!sI-<!sI0!#NE'2!t@&DO4S4EQ2DQ1[!vp6!ve%!s8&!#F<&3[O2Q2eO4!v{,S4F!v~'S4GfT!#R~5!#E&/4H!wH2O7!|h$!#Dr&4?O2S4I!#C2%oQ!#Dh%lO2Q4IO3dQ!#DS&Q2vQ4?!#DN-!#D1&Q!#D+'!uV$O4O2S4J!#D+&Q2}!s^%4J!}g%?JS4K!{=$<!#=U%!v/8!s+0XQ2WQ2FO4!z5$_O4S4LQ!#A&'3!#HL&!}d$MQ2T!#Oy,SO2S4!#OG&!#@]%!s{%YQ2NQ2OO4O4S4O!#ATD!#C%%4PQ3EQ2RO4S4Q!{b+!#AT-_!#3-$R!sn:Z!sn&SQ2gQ2[O4!#C8,M!#C8,4!u=$fUQ4HfTQ1rfV!x2,O2i2>1tpB012>Q46Q47Q1{!~B$Q3[f0O5!}z+!y<$!xu4!}?=!#Wu4!#X/=b!|s/U!}-5V!s95W!}A'W!|#%Xg01@TS4Yg01A@S4Z!|s-~O1S4[!|s-V!|s91FQ!tL$!sA&!#Wl%bO1S4\!#Wl%4\!t=%]O4S4^!}>0!|a%!wm/!y>0M!xK/!vP-!s%2!#cM%S4_!ub,`O1S4aO2S4bO2S4c!z,&Q3EQ3G!xL$T!#P'6!#P4-4O1S4dO1S4eO1S4fO1S4g!vn+2S4h!~?BXO2S4i!~?24HO2Q4i!~?4X!~?B^!~?+j!~?0XO1Q4jO3dQ!~:G!}s7!#Cj+W!#;J%O2!~$&S4kQ4NQ4OO4S4l!wr3!};%!s8&dQ4M!#60&4RQ!|Q,h!|Q6!|L-ZQ1eQ!#P~'4]O3O3S4mQ4bQ!#H^$4m!#H^'Q45!yd%2!s9,1d!s9&g01AlS4nQ1e!z4$]O3Q3V!sF+6O5Q!#G}%1C6S4oQ1zQ3T!{3$!{\+7O1S4p!{A&4p!zv%qO2S4rO2S4s!u`$!#HN01D?S4tQ1Cg01DfS4ufX!s`%2O2S4vO3!#HV/W!#HV2!sa$Q4uf0!s\-wQ!s_+!#HV0!sT+W!sT-x!#H^+zO2S4yQ3`fWQ3afWQ40Q44f0fXf4O2!#A6;!s}'Q4y!s~+Q4x!#A>2!sM0r!sM64s!s5&30Q1C!v=%EFS4zg01EnS4{g01FZS4|Q1zO1g01GBS4}!wC$CQ4qO3S4~!xn$50g01GmS51Q1zQ4q!u$-50Q4x!#Ac/!#]`&!z_Ec!z_2S52!zb9!#7J6!#7S4!#AW1!#Al47O1S53O1S54O1S5!#j5$56!#7@357!s958!#7S%58!zD$59g01I6S5:Q4{!#An0}O1S5;O1S5<!#7;+!sy$!#An0@Q4AO1S5=O1!sN-6!sN&4qO4S5>!#A]5!~b%!#7E5!#c6&4vO2!#6^%!#=b$!vu&!#AW4!#6>/5?!~x4!#6>/59O2S5@!#6>2hO2Q5@!#6>259!#6>@!uP$O4O2S5A!#6>-!s^$5A!#6>J!s+0aQ2`!#AR+MO4!vF,4S!#6Z2X!#6Z,[O4O4S5B!#A_%TO2S5C!zr63B!#6S+!#A\D!#C-$S5DQ4RQ2YO4S5E!#8</4c!#7}&5!#8I'fO2S5G!sx:b!sx&HQ2^!#]+$5I!xn-d!#CM+O4S5JO4fVQ5?fUQ1rfW!#8>5!~u'Q4zQ4{Q4|Q1yO1Q!~S%Q4vf0!#7K,IbQ4ug01JiS5KQ13Q1NO1S5LQ27Q5L!ym$8O1S5MQ2;Q5LQ5M!|7%NO2Q4[O2S5OO1S5P!ty$!#7Z-!#>09!s%%W!}@3O1S5QO2S5R!#7q'!#78$5R!y^%!xS+5OO2Q5R!#5e+5P!s5&!#5e,KQ!~3$LQ2@Q5NQ1]Q2@Q1TO2O5O3S5Sg01L9Q5NO1!#5H+SQ5R!#5H/a!wp05BQ!yT;!zB/!#92'Y!#82%S5!z7$U!#LX'O4S5V!}v$!x9:!#5m3!#5p7!s%%!#vV'S5!vr4S5X!#54&X!w{%Yg01M@!#4[,HO1S5Z!#4V,W!#4V%5NO2S5[!#4V/!u+%!s2&FQ!{6+!zl3G!w~'S5\!zw+!ua$!y/6@Q4fO1S5]!u-+2S5^!{C4!#4a0YO2S5_!#4a15?O2Q5_!#4a3Y!#4aA[!#4a'`!#4a/YO1Q5`!#4aWO!}i$!#4a&dO4!yQ,5H!#4a2Y!#4a,V!y5%a!#4a%UO2S5!#rt&!#3m-4P!z39Z!z3+cO2S5d!#E9'O4S5e!#51B!#6e$S5fQ5GQ3BO4S5g!#6k/4c!#6T'!#s,%Q1^O2S5i!sx93E!sx&jQ2L!#Pa$5k!|I-F!#6w-O4fWQ5^fVQ1rfX!#5-5!}X$!#4k/MlS5lQ5U!#us$5mQ1!#Dg4O2S5nQ3ZQ5c!#LJ<!s%~!s%B4!$/R=!s$kS5oO2S5pf[!y2%q!#GU0!v;$TQ!sK%r!#Ga25nf0!#Fw&m!zf&!sh+8!#H?%Z!s\5Q5pf0!sT3!#H4-5nQ5r!$3j%5s!#H++!x9$tQ3`fZQ3afZ!#H+'[f7!#H+1!sX%5!|5$ug01OOS5vQ5T!#7},!t:,uQ5t!t^%sO3S5weQ5w!#9:'m!s<$eQ46g01PaS5x!ym&3S5yg01QMS5z!z$'!#9&+yQ5s!#9&/!}c+!|{-5hQ!|/+!{e25\!#8c,{!{h9!#b1E!#8l:!s>1!#En$|!y-/}!yA5~!s9460!#9=%60O2O3S61Q4@Q5x!#9>%!#G6/~!#G6/!sA0}!#GQ25|O1S62!sI&62O2O3O4S63!#GD55aQ!#5_@5q!#5B,Q1rQ!vm&!#GD4!#9a/64!#3v3!#9a/6!sK$5!#9a2^O2Q65!#9a261!#9a@!uP$O4O2S66!#9a-!s^$66!#9aWeQ3>!#9a'3FO4!vF-j!#9a2Z!#9a,RO4S67O4S68!#9d%VO2S69!sc'!#8H,5DQ4M!#8H%!#GGD!#;@$S6:Q5iQ4PO4S6;!#;F/4c!#;/%!tm/fbO2S6<O2S6=!t#94R!t#&>Q2cQ2Y!#gZ$!sE%4S!|Y$!#;1&6?O4fXQ6!xo$rfY!#Xc85xQ5dQ1mO3Q5q!#9N/RUS6@g01S]S6AQ5KQ2@!#_],!|a%:O1S6BO1S6CO1S6D!#_m%6D!|2%EO2S6FO2Q!#:12!sH$S6G!#7&&S6H!tF%!zi'TO2S6I!s^+Q6@f0Q!sq$!s[,!sX1LQ1T!sH$O2Q6H!#6c%6G!#Z^-!#6$$6IO2!sO&S6JQ3V!s_+!#5$&6J!t4$!#5n&6@Q6I!tK,eQ6Ag01TBO6!#\D%6A!#\D+6EO3O3S6KQ4nQ6A!v+$EO3!t&,KQ6G!#6+/c!xR068Q!z=;!{-/!#=d$!#A%'[!#A%%Q5oO2!$FE$!#Oc+6L!zn%!y#;!#gLB@!#6K0!s%:6C!#6+-M!#6?4N!s95O!#6R&O!yF%PQ4YQ!#gB/_O1S6Q!#6?+!sl$!#6?,T!sA-M!sA&6EO4S6R!#q<;!s+0e!vu&6GO2S6S!#3L367O4Q69Q!vc2!#I;5!#I>$eO1S6TO1S6!#jG+2S6V!};4!#6`0PO2S6W!#6`164O2Q6W!#6`3P!#6`AR!#6`'X!#6`/PO1Q6X!#6`WTQ4M!v:+4S!v2%!zp&>!#6`2[!#6`,YO4S6Y!#q_'WO2S6!$>m&!#5i/f!{F?\!{F0]O!#JH/6[!#76C!#8m%S6\Q6=Q5DO4S6]!#8s/4c!#8\%^!#791cO2S6_O2S6`!t&95G!t&&aQ2SQ3B!#Z:-5HQ5\!}>+bO4S6cO4fYQ6VfXQ1rfZ!#7<56KQ6G!#71+Q4oQ1uQ4rO2S6d!tC$!#6I/!vC+^!#Lf&6eO2S6f!#g61]!#Eu+4wQ!sE+!#ft9]!ss+gO2S6hO2Q3UQ3`f]Q3af]!#Ef'^f:!#flF3U!#fl+6h!#fl;3U!#fl+!sM/6d!s5&!#Zu5u!#Zu'S6iQ51!vK$!#fE-6iQ6h!#6q/d!yB=!s+%TQ!~i-!{U'!{,$6ZQ6[O4S6j!~l$!x<:!#fSB!#3;0!s>2!#f;%6k!#6/4l!s95m!#6B&m!#6B$nQ!#f6-!#]I$!#5w%l!#e~3NO1S6o!sI-k!#ey-6p!#6B/!ui%!|t>!#6H%fO!$Nk%!|y&Q5bQ!|e$6`Q6bO4!vQ$!#Ei4!#6/0q!|-4!#6/0nO2S6r!#6/2VO2Q6r!#6/3n!#6/Ap!#6/'s!#6//nO1Q6s!#6/W[!yX/5H!yP%!vf&a!#6/2\!$:}$6tO2S6uO2Q3B!#38$v!#65%XO2S6w!sf'!#4h,6:!#6556g!#5~$^O!#Fe-x!sy%y!x3B!#86%S6zQ6`Q5fO4S6{!#8</4!#EO$S6|!#6%1!u:$}O2S6~!t&95!$&<%70Q2ZQ4P!#[Z/jQ5\!#7y&71!y=$ZQ6qfYQ1rf[!#faG3D!#fa+6f!#6A1f!#6A$7!#Ed5!#5L'a!#5L&73O2S74!#6A1`!#6A/!sE+!#6A9`!ss+5O2S76!#U4+fO2S77Q3`f`Q3af`!#6L'af=!#6LF77!#6L+76!#6L;77!#6L+!sM/7!s5'!#6L5f!#6L+78Q51!vV$!#6L-78Q76!#6L/e!y1'y!~~H!vD2_!vD+9!zk%F!#30$5f!#6t%|O4Q6~Q71O4S7:!y+9Q!#vCG!#6n7!s2$5!$`n&7;!#6`37!$9347=!#6s%7=O2O3S7>Q!#v'153O1S7?!#6X+7<!#6{3!tK%6O1S7@O1S7AO1S7!$9F,!tZ$!#73'7C!#FO56vQ!~u+!w3874!vq&S7D!#76/x!#Q|&!vq&!#762!#79$TO1S7E!up+2S7F!}F4!#7>/7>O2S7G!#7>2qO2Q7G!#7>27>!#7>@7!$U~'7H!#7>-!s^$7H!#7>WV!#7>/jO4S7I!vb,70!#7A2]!#7A$7JO2S7KO2Q4P!#4P$L!#7A%YO2S7M!wV'!#6$-\!#7A6e!#7A$_O!#GF,7NO!$_hIQ76!|1+~Q6:!#9M14c!#90%!#7=/eO2S7OO2S7P!t%96=!y9&QQ2b!y9+!s|&>Q5\Q2R!#VS%7RO4f[Q7FfZQ1rf\!#vxH^!#7=+74!#Vc/UHS7SQ6u!#V^35!#~x$!s4,!|w%T!vT$1!#iX4VQS7Ug01VnS7VQ7J!s]-!zv$W!#Vi'7X!#V7/7UQ7V!#Uq&uO2g01WKS7Y!{u'!sj$S7Z!so'[Q7XQ!$Ru$!sE+!t\$!s6+Q7ZO3S7\dQ7\g01X1!sB/!#gI1!tL/!z2+^!z2&]O2O2f0!tH%!sW07]!uV3^!#h[0!ux$!t96f0!s_1Q!s_-!#:c$7W!#:F'!{V$3`Q7Jg01XMS7_!{u$Q3QQ!$S-1YYS7`!$Na%!$R|$!$P2;!$P/?oQ3p!$O|&!uy$a!$Ot%!s^A7aQ3uQ!$PI,Q3|Q3~!$OC$!$O7$!$O-$!$NS'!t,$Q1UQ1d!$NR%f0!#<f%3O2O6Q7Zf0O6i2?1H!s>$?!#;E&[!wO06t!wO3bO3eQ!{:%!s@+g01Z7!s80O6!#k+$[CS7cQ6u!#\/+7TO3S7dO3S7eg01[oQ6uQ2@!s>$!#<s+eQ7b!#<s/!$he07LQ!#4B'!#3N7!#<s1b!#<s'f!#<s77NO4S7g!#9$%!~b:!#\6H4!#=63!s/%MO1S7hO1S7i!#<^4j!s95k!#<q&k!~x%lQ4YQ7c!#<N%!$NV-!sd$!#<i+!sA0i!sA&7TO4S7m!#[z;!#8s7!|9$!#8^$Q7MQ!v>2!#<@2@Q!#<80n!#6A3!#<80lO2S7o!#<817FO2Q7o!#<83l!#<8Am!#<8'p!#<8/lO1Q7p!#<8WR!#<8-6>O4S7q!z4,7QQ4MQ5D!#:++fZO2S7r!zTNc!zT+sO2S7t!#;A1S7u!#;D+!sp,f!#:k%v!#<m579!#<m$`!#<m%3BO4S7wO4S7x!#<p:7DQ7PQ6\O4!xq04c!#lF$7y!#<]1!|P$S7z!u_96!$#F%7{Q3E!|n+!sE%6aQ5\Q2Y!#<X$|O4S7}O4f\Q7nf[Q1rf]!#l287cQ7KQ7dO3Q7W!#Ld,5lQ76!$$'$7~!tN$!#Ld/!v1&3!#{;$80fbO2S81O2S82!#{c475!sN&3Q!#{c<6<O2S84!vz$!sk+!#{f&a!s_5Q80!#{f%!sT-!#{f183fa!vq$85!#MX+^O2S86Q3`faQ3afa!#MX'bf>!#{f776O2S87Q5vQ75!#{a687Q86!tY%5O3S88eQ88!#MH'~!s<$e!#p@%!vt%3S89Q5z!w&'!sy+89Q85!#7C/g!ym7!|;1!#3X%^O2!|C&S8:Q7rQ7xO4S8;Q1rQ!x{;Q!#{bA!s%/!#\y:!s8$7@O1S8!#L],S8!$^d48>!s95!#LV$CQ8?O2O3S8@!#{b0!#\r,!sd$!#{b,!sA/!$^}38<O1S8A!sI&8!%,8$8BO4S8!#L{0!v>%!|~6!}+'!v|%8!y\$D!#3K$!~2-!}y$7zQ!}%$8EO4S8Ff\!#7g3!vK-4dO1S8GO1S8HO1S8I!v++2S8J!}c4!#8#/8@O2S8K!#8#2nO2Q8K!#8#28@!#8#@8!#M9'8L!#8#-!s^$8L!#8#WY!#8#/aO4Q!#7\'7{!#6S/!#F<%Zf!$h`$!#AA0O2Q5f!{0%!%/n&[O2S8N!wi?!#8P1d!#8P&8OO2S8P!#8P&!x'&S8Q!#R^3FQ2U!#6a$8!%0&&85!#=>%S8S!#N$<6z!xr$vO4S8T!#:g0c!#mI$8U!#891g!tj%V!uH96~!tV&WQ4R!#Nk170Q5\!#`u&8XO4O4f]Q8Jf\Q1rf^!#}B;74Q6<O3Q82!$`M,gQ!zn$!z74!#BoE4!#3'6!#3$'@!sV7!s%'5;O1S8Y!~j3Z!s3/[!sD1O1S8\!s95]!#3E&]!~@%^!#xU3AO1S8_!#32,\!#3M0!$B\,!tB$2!$`q-8ZO1S8`!#P]%8`!t3%aO4S8b!#Cw5!#6v$!wm&u!zV0!vh&!v+7!s5&a!uT3!uZ'cO2S8dO2S8eQ7w!zD'8EO4!#3p5@Q!#3X0f!#3XA^O2S8g!#3X18JO2Q8g!#3X3^!#3XAb!#3X'h!#3X/^O1Q8h!#3XD8MQ!~B+8QQ4MQ!}+?!|<+!#C35f!#C3$!vY$iO2S8jO2S8k!~a&!}b%Q7MQ!}N$8VQ8XO4S8l!|Y%f!|Y@4ZQ5R!#N3+8aO3O3S8mQ8d!$`Z%8!$`Z,!$;i%RO2S8ng01]:S8o!|335=O1S8pO1S8qO1S8r!xi'sO2!$,\-5QQ!s9&4nQ5R!zR$a!$a7$!sA'6!#CI/tQ6}O2S8t!vH$!#CI58O!#By%ufeO2S8vO2S8w!#CI5s!sN&x!#CI=7O!#GB%!sh+!#CF&d!#CF6u!#CF&w!#CF;xf!{^$yO2S8z!#CI'!uJ%{Q3`fdQ3afd!#CI'efA!#CI8tO2S8|Q5vQ7s!#CI7|Q8{!t\%zO3S8}eQ8}!#CI&8t!s<$!#CI'!vt$3S8~Q5z!w&'!#CI+~Q8z!#CI/h!{J?8e!{J-!z?;!#C,B@!#3S3@!sP14Q!#Bz&S90O1S9!#3m492!s953!#6\%93O2O3S94!#B{/!#hr-!sd$!#6T+!sA01!#B{27@O1S95!sI&95!t'%6O4S97!#6T6!vP-!~X88wO2S98!#;y$99!#B~'!vz7!#Bx5@Q8HO1S9:!uq+2S9;!~b4!#66/94O2S9<!#662fO2Q9<!#66294!#66@!ul$O!sx$=!#66-!s^$9=!#BhV3B!#Bh-70O4S9>!z7-W!#Bk8`!#Bk3S9?O2S9@O2Q6:O4O4S9A!#Bq%\O2S9B!sx'TQ8e!we4]!wZ&CQ8D!#A?$9D!#7wK8zO2S9!$Qy$Q8VQ8R!#D~14c!#DU&9!#8S/fhO2O2S9!$a#97P!td&HQ5G!#D;$9!#ZB-QQ5\!#Z:%O4S9JO4f^Q9;f]Q1rf_!#B>;8PQ7OO3Q8w!#hu/]XQ5R!#hr24_O1S9K!#?>%9K!{h%LO2S9MO2S9N!ty$!#7V%4b!#76'!#5v$4b!#g^%!#Fs01LQ8nQ9M!#7'%4b!#w]+9N!s5&!#k$/ZQ4|Q5RO1!#:l&CQ9LO3O3O3S9Og01^aQ5RQ9L!#55,9OQ4!#au0!$Vz09AQ!y&+!xD8!#9t-!#H{'e!$6c/fO2S9P!x2%Q!wr&R!#=L'8eQ9!y`$SO4S9TQ1rQ!wj;!#666@!#6,3!#RL:!s>'!$|_$S9!$,;%S9!%#[49!$a349!$a3&9!$a3$9Yg01_j!#EM59W!#Eh;9!%#v&9LO3S9Z!#5t/!ur%!s2&FQ!{U+!{32!#\\%!{3%[O4S9\f^!#Df5!#5V0]!{U4!#5V0YO2S9^!#5V19;O2Q9^!#5V3!$a9A!uN$!#5V$_!#5V/YO1Q9_!#5VV4P!#5V/QO4S9`!zX,9H!#5V8a!#5V5a!zW$6\O!#bm+]O2S9b!{LTf!#QI&9c!#B+$9dfgO2S9eO2S9!{\$!%Tt%9h!#5G'!#6T5K!sK&iQ8k!#5X'j!#6T:99Q9GQ9CO4!#8N/4c!#7w'k!#6;/i!tq%l!uU97z!tK&mQ5i!#RQ$9n!#RQ,{!#f:+O4O4f_Q9]f^Q1rf`!#6859OQ4b!#QE,iQ!z[$!z<4!#QEE!#A@4!s>-!}r,o!}_5p!s95q!}r'q!}r%r!#Pe/!#lu-!sd$!#m88!t:$!}s&4S9s!#m8;!#=0=1LQ9?Q8o!zN'2S9t!#<y'Q9BQ9S!xf%9[O4!~56!#@p'GO1S9uO1S9vO!~E-w!~EBrO2S9x!~E3]O2Q9x!~E4r!~EBs!~E+y!~E0rO1Q9y!~EK!}~24M!}R'9bQ!{l19kQ!{,+!zc3!#Z6%9z!{i%{!zi%w!zi=!#O`$9@!#O`+!#;r$S9|Q9t!#O`%9|!w~,!#K@$9@O2!x-/Q9tQ4nQ9@Q2@!sh$Q3V!xQ1!%19-`VS9}Q82Q8dO2S9!#kP4g01a]S:0Q8iQ8c!y7$:1!#N}18!#~y3:0f0!sU$S:!sX$3Q!s[+!#NB0:0Q81!t#+4!#N@'8!s6$5Q3`Q81g01b:S:6Q80fbQ7_!#m-$!#~%2Q!#}|r5oO2S:7!#}|G:7!#}|S5o!#}|$5o!#}|1S:8O3Q3afb!#Q,'cf?!#Q,,4!$<+3:0Q:5!ve&Q:4!$;|2!sE%!vx&dO2S:9!sP49~!s5%g01cAS::!xj%ckS:;!y6&4S:<g01dWS:=!yI'!tV+:<Q:4!#C=/j!|iE!#472a!zd,S:>O2S:?!#;`+!}4&S:@Q1rQ!|_;!#R$B!#C#4!#88-!#85,7AO1S:A!#7[,:B!#7n3:C!s95D!#8%%:!$a_$:Eg01e^S:FQ:;!#am,}O1S:G!#7s+!sq$2!$jx7!tG$!sA,!#bK-!to$!t5$HO4S:I!#8Q/!vH%!#4Y7!w@%:1O2Q!#4P$!vl$!#C:5!#7s-:J!#4l3!#7s/:EO2S:!#mT29wO2Q:!#mT3:E!#7s@!uB$O4O2S:!#mT/!s^$:!#mTW5D!#C:/{O4S:MQ!#BF'9m!zO3!#C='b!#C=3!zh/NO2S:OO2Q7v!#CJ,^O2S:!$:49!#CJ=g!#Kp/hO2S:QO2S:RO2S:!%g{%:T!#BP+!#CD4!#L@%:UQ9E!#Ba&:VO4S:W!#CG9RQ9lQ9i!#>/$!s:&HQ4c!}1&S:X!#CG/j!#7T$Y!uR98V!tN&ZQ6=Q8RO4S:[Q4!#;b&!#DH$5fO4S:\!z8&`Q:Jf_Q1rfa!#;_5::Q1;Q:;Q8jQ8dO4Q:1!$#/,3XQ:?!%[V$:]!tQ$!#bd/3ZQ3ZQ:N!#6m%dO2S:!w`$_!#bb4:>!#8B%!$Lz,3]Q!sQ+!%ec2Q:!#Wu$O2S:a!#:Y':?O2S:bQ5vQ:>!#aA33ZQ:!yd%O2Q:aO!%]z4:bQ!%]o%!sE/:]!s5&!%RI$!ui%3S:cQ49!uw'!#73+cQ:a!#73/k!wD&!xq/:XQ!x2+:[!zR0:0Q8y!#9F%O2Q!wo%S:d!wr9!#atE@!#6c3!s%$4;O1S:e!#6C4f!s95g!#6V&g!#5G$hQ!%]S-!#G>-!sd$!#GY8!t:$2O3Q4DO4S:i!#GY;!~w8:_!~C,:PQ:V!#D;$!v6&!#6<2!#6?$uO1S:!$82+2S:k!{Q4!#6D0!~R$l!#6D1:JO2Q:l!#6D3h!#6DAi!#6D'm!#6D/hO1Q:m!#6DWf!#6D-8WO4S:nQ!#5@':ZQ4M!~U$!#5`'_O2S:o!sw7!#5`?h!#5`/iO2S:!#R<$:q!#3h%r!#4f'!#5]43@!sK&sQ98!#4w't!#Q{;hQ:YQ:U!#?O$!xf+4c!x^&S:!#vm/fk!tX%v!uL99!$jV%:wQ6`!#7O$!|m3v!|m+S:x!t?'H!#S<&S:y!tD%zO4faQ:kf`Q1rfb!#JV97Q:O!%^:$:_!#aS/fJQ6!zv%S:{!tk$!#5t/1Lfc!#5y%!#;5-c!#;5=!#6G-|!u5%}!$KF':~!$KF/1Lfb!#5l&_O2S;0!sW$;1Q!sO7:!&?]$;2Q:~!#6h%;2O2Q;1g01gQQ:^fbO2O6!#=6+84Q!sy'3Q3Vfb!s5%!#5]&;3Q;2!#6A,{!s5&!$zx%!v6$3S;4g01he!vF'!sd,4Q;2!#6C/!#WX6!{a2!xT0|O2S;5O2!{t':oQ:tO4S;6Q1rQ!xI;!#F@H!#W14!s>-!%1z+S;!%R24;!&<,4;9!#6[%;9O2O3S;:Q4@!#W6,!%lU,;8!#6[0!sA/7!#6v84BO!%1p$;;!#6n/!u~%!vZ&uQ!|[2:w!#6t&}O2!|R%:xQ!{~%!vX$!#6n2@Q!#6f/;<!|B4!#6f/;:O2S;=!#6f2kO2Q;=!#6f2;:!#6f@!uP$O4O2S;>!#6f-!s^$;>!#6fV6:!#6f-9HO4S;?Q!#6F'!v=+!#@v-!}{/d!}{I;@O2!v~&!#7W'`O2S;A!th7!#7W?i!#b]&;B!#B#$;CfjO2S;DO2S;EO2S;F!#5n$;G!#6l'!#7`44!%3#%;HQ9Q!#6}&;IO4S;J!#7c8:TQ:vQ:s!#=,$!s:&ZQ4c!}0&S;K!#7c/l!tt%L!uX99l!tN&MQ4MQ9iO4S;N!#7f29P!#7f+;O!sc&!#9#$6\O4S;!#j0%fbQ;<faQ1rfc!#[;;6_Q;5O3Q:}!#FW,9}Q9f!#T]$;Q!ti$!#7a/:0Q:Q!#YZ$;RO2S;S!#FO19e!#FD+:3Q!sF+!#Yw39e!sm&TO2S;U!#FG'9fO2S;VQ3`Q9eQ:6Q9dfgQ7_Q9cQ5oQ!#WL&g!#WL'hfD!#WLB;V!#WL&;U!#WL5;VQ!#WA%!sE/;Q!s5&!#J$'!v7%4S;WQ:=!vE'!#7`+WQ;U!#7`/m!wg&!yW/;KQ!xp2;!%oO1LfdQ!|,%O2!#?M$;OQ!xG%S;X!xJ9!#G2Q!s%8@Q!#Vv+S;YO1S;Z!#7Y4!$9v4;\!#7l&!%rI$;]Q!#Vt-!#G--;[!#Vl0!$F&,!t:$2O3Q:HO4S;^!#GI;!#4<7;SO2S;_!#3V&;AQ;I!#BR$!vP&!#7\2!uu7!&Ph%;`O1S;aO1S;bO1S;cO1S;d!ug+2S;e!|h4!#810]O2S;f!#811;<O2Q;f!#813]!#81A!%rY';g!#81/]O1Q;g!#81W\!#81/mO4S;h!vR$N!#72'aO2S;!%SE9!#72=j!#Gc/kO2S;jO2S;!s0$!#57&m!#65&S;n!#7/55C!sN&oQ9g!#Tx$;pO4S;q!#Gl::rQ;LQ;H!#@{$!y1+4c!#9V/!#7+%m!#6;$!$'/7FQ:Y!tK&s!}K3e!#;35e!#;3G!~%&:!$Fj+;UO!&LM&!#9#$!#9e$O4S;tO4fcQ;efbQ1rfd!#W?>:R!#W?$;S!#7f0;E!#7f%u!uK$!#7f2;j!#6w%vO2S;!$:s2;D!#7f0w!#7f:;D!sm&xO2S;y!#7f'!#<`$zQ3`Q;DQ:6Q;CfjQ7_Q;B!#7f-j!#7f'kfG!#7fCz!#7f'y!#7f6z!#7f'!sE-;u!s5&!vO+!v7%4S;{Q:=!vE'!#7f+{Q;y!#7f/n!y:6!|8%!s2&M!#=62:p!v3&|!#7d'O4S;}Q;iQ!z~'!xQ;!#7jE!#HM9!#7S$!%S$4<0!s95!%r\$CQ<!#f?$<2!#7S/!#fc-!sd$!$:Z8;~!#7S-<!%Rx6!uj%!s2&!#fx&;wO2S<4Q;pO4!v'0!#7E2@Q!#6p/<5!{u4!#6p/<2O2S<6!#6p2eO2Q<6!#6p2<2!#6p@<!%Rm'<7!#6p-!s^$<7!#6pV7v!#6p-:ZO4!v;-!#3p&!|R$:U!yH$<!%R[&bO2S<9!t#7!#7-?k!#7-/lO2S<:O!vC$;!#56$<<!#61&S<=!#dU+!t&+5!%r\%<>Q:SQ9CO4S<?O!$:A;;GQ;rQ;o!#<j$!s:&MQ4c!{i'<@!#7'/n!t[%!#Ic9:v!tK&B!#7'2f!#7'5f!#7'OsO4S<CQ;!&A[&!#8v$8RO4S<!$a\$<EO4fdQ<5fcQ1rfe!#7%>;k!#7%%!$:{0inS<FQ;UQ3!&,9020O1S<!#q5&<G!}9%HO2S<IO2S<J!uw$!#7W/!xA$g01k7S<KQ7YQ1CQ3ZQ;R!uQ$O2!sl%!vl$L!#h&4;!%dn%<MQ!&,Q7!sy'f0!sp+S<NO2S<OQ!sv+!%6K6!tZ+<M!tR0P!#8V+UO2S<QQ5vQ;!%d$4!sl3QO2S<R!so+Q<PO!%6B7<KQ<RQ<I!sM6<J!s5&!$=c,g01kWS<SQ4|Q;UO1Q!&,G'<HO3S<TO3O3S<Ug01lCS<VQ;UQ<H!#8c,<UQ<P!#8c/!#b00<8Q!}U+<=!#8]2<:!#8]$<W!t|%!|P$S<XQ1rQ!y};!#8U6!#y21!#Z3:!s>'2!#8:%Y!s,%!#I<4<!#I<4<!#I<&<!#I<$<]Q5:Q<S!z{&!#y&-<!#I<0!sA0!#I<&<HO4S<!#I<0!un%!s2&@Q!~\+<C!vV&<LO2Q!}<%!v:$!#8d2!#8g$cO1S<!&=C'O2S<`!}`4!#8l0]O2S<a!#8l1<5O2Q<a!#8l3!#H^A<!#H^'<b!#8l/]O1Q<b!#8lV8!$xF/:wO4S<c!ym-BQ<4Q:s!#FH+f!yj$!%MI7!#8d?l!#8d/mO2S<e!}m%!$x0%<g!#7m'!{03!#T\%<hO2S<i!#F='!tE+69!si&jQ:q!#8D'kO4S<l!#9&9mQ<AQ<>!#;S14c!#;K'!#{`/fo!ty%n!um9;!&s$%<o!#9&2g!#9&5g!#9&N!#;l$p!#;l+!#:x%CO4S<q!zl&eQ<`fdQ1rff!#9#5!$J~-!#4<%SO1Q!#4-$Q<L!#I7,<FQ;yQ!#8^$rQ!#8^8Q!#8Y/v!#8Y0S<sO2S<t!#8\5x!#8\%u!#8\+<OQ!sQ+!#87@u!t0-vO2S<w!#8:+yO2S<xQ5vQ;x!#8:CxO2S<y!#8:,w!#8:<y!#8:,!sM-<r!s5&!vw6y!vw+S<zQ<V!vm$!#7z/zQ<w!#7z/p!|y'!zi-<mQ!z&+<p!yk0!wJ6|!#<}2O2Q!y2%S<{!y59!#87B!#Io7@!#84,!$]0%S<|!#7t4!%v@4<~!#8/&~O2O3S=0!#8//!#ZE-<!%uj0!sA0|!#8/-=1!#ZE;!#4p1!#8/%tO2S=2!#4{&<dQ<k!#E%$!vC&!#8@2@Q!#88/=3!|q4!#88/=0O2S=4!#882`O2Q=4!#882=0!#88@!uS$O4O2S=5!#88-!s^$=5!#88V9C!#88-;MO4S=6Q!#7p'<oQ4MQ;H!#88,dO2S=7!sw7!#88?m!#88/nO2S=8O2S=9O2S=:!#6$$=;!#6~&S=<!#8>2=8!#8>$==O2S=>!#8>5!&X]%=?Q;FQ:UO4S=@O4S=!&t^;<<Q<nQ<jO4!y004c!#:z/!#8;%!#l@$=!$Y%9;r!tK&C!#8;2h!#8;5h!#8;O!#;C+<!'#k+!#:6$!#:t$O4S=DO4ffQ=3feQ1rfg!#8@Hw!#8@,t!#8@0<i!#8@$=!uX%!#8@A==!#8@1=FO2S=G!#8@4<h!#8@$=H!#8@/!sQ+!#8@?=H!t0-!tl$J!#8@'<iO2S=KQ5vQ<h!#8@B=KO2S=L!#8@+=J!#8@;=L!#8@+!sM/=E!s5&!vw5<i!#8@+=MQ<V!vm$!#8@-=MQ=J!#8@/q!yo6!}A2!#8@@<W!wJ3NO!#>k&O4S=OQ=7Q!{s'!yF;!#8QE4!s57!s/$!#IU%=P!#893=Q!s95R!#8L%=R!#8L$S!#8L/!#[>-!sd$!$C>8!t:$!#8L+T!#8L5!uo%!s2&!#3]&=GO2S=UQ=@O4!v00!#8>2!#I['bO1S=VO1S=!$ay+2S=X!}#4!#8N0SO2S=Y!#8N1=3O2Q=Y!#8N3S!#8NAT!#8N'Z!#8N/SO1Q=Z!#8NWi!#8N/sO4!vK-!#4z&!|t$;o!y]%!$;#%feO2S=\!t#7!#8V?n!#8V/!~h$]O2S=^O2S=_!#6C%`!#7>&S=a!#[Q56w!sN&bQ;l!#Y7$=cO!#[Q;<gQ=BQ=?!#=v$!s:&oQ4c!|%+d!#88/q!|L%e!uR9<A!tK&f!#882i!#885i!#88N!#;@$gQ=!#83&!#:'%UO4S=h!ty%iO4fgQ=XffQ1rfh!#86G=>!#86+=G!#ka0<w!&$e$=j!uV$q!#ka13ZQ<!%#8$!&1#$2S=k!#7{5!#Ig$S=lQ!$Wg66DO2S=mO2S=nQ!sf+!#l-3=l!t2+o!#7}+wO2S=pQ5vQ<v!#7}3:0Q=p!s\&Q=o!#kP5=p!%#r&!u\$q!sP4=j!s5&!#_%'!v1%4S=rQ:=!v?'!#7`+rQ=o!#7`/!z21=[Q!{}+=a!#7ZA:0Q=]Q8c!x{&!#7b,!%+l$!{=%S=tQ1rQ!xj;!#kmB!s22!#5-0!s>%8q!#7:$u!s,%v!#7T4w!s95x!#7g&x!#7g$y!#l#/!#Y{-!sd$!#Z>8!t:$!sA,!&1>-8!$f0%S=zO4S={!#8&/!v1%!s2&dQ!}d+=g!#4c&kO2Q!|D%!vU$!#8#2@Q!#7o0|!|`4!#7o0yO2S=}!#7o2XO2Q=}!#7o3y!#7oA{!#7o'~!#7o/yO1Q=~!#7oV:U!#7o-<BO4S>0!zH-fQ=UQ<>!#I?,fO2S>1!#5;8!#7g=o!#7g/pO2S>!#e@$>3!#5o$>4!#6m'!{cD>2!{c7>5O2S>6!#IY47!%yn%>7Q<;!#7d&>8O4S>9!#8J8=;Q=eQ=b!#:v14c!#:n&>!%{c/fr!tO%;!v59<n!tN&<!#8J2j!#8J5j!#8JOjO4S>!#o_,!#:@$:sO4S>>!{+&hQ=|fgQ1rfi!#lr><tQ6GO4Q=k!#8:0=J!#5\$>?Q!#8:9=F!#8:+S>@O2S>A!#8=4=I!#8=$>B!#8=+=nQ!sQ+!#8$3>B!#8$&>C!#8$'=JO2S>DQ5vQ=I!#8$6>D!#8$&>C!#8$5>DQ!#7u%!sE/>?!s5&!v++!ul%4S>EQ:=!uz'!t<+>EQ>C!#7u/s!wG&!yi/>:Q!y&+>!#js33ZQ=N!#;k-O2Q!wz%S>F!w}9!#7ZB!#Ya1!#7W4!%>x&>G!#7?3>H!s95I!#7R%>IO2O3S>J!$5$;!sd$!#Ya8!t:$2O3Q=zO4S>K!#Ya;!#4$1!vM%>AO2S>L!#43&>1Q>8!#C9$!vC&!#7H2!#7K$VO1S>!&Cq+2S>N!{i4!#7P/>!yn$O!#7P2|O2Q>O!#7P2>J!#7P@!u[$O4O2S>P!#7P-!s^$>P!#7PWs!#7P/oO4S>QQ!#70'><Q4M!~m$!#7P'gO2S>!'1{:!#7P<p!#7P/qO2S>SO2S>TO2S>!%R^%>V!#5v'!#7SDS!#7S7WO2S>X!#7S5!#Xa%>YQ<f!#6m'Z!#Ht:=`Q>;Q>7O4!yR04c!#:T/!#7M%s!tI%!w18FQ=B!tH&\!#7M2k!#7M5k!#7MIS>]O2S>^O2!#:{->C!up+!#9N%H!#7S$S>_O4fiQ>NfhQ1rfj!#7X>=G!#7X$>A!#7X0>6!#7X%`!uQ$!#7X5>W!#7X-aO2S>b!#7X4>!%eo%>c!#7X0b!#7X;c!sx&dO2S>e!#7['>6O2S>fQ5vQ>5!#7[7f!#7['e!#7[6f!#7['!sE->`!s5&!v/+!uo%4S>gQ:=!u}'!#7[+gQ>e!#7[/t!xx6!|d2!#7[5!#LH,S>hO2S>iO2S>j!#<|%kO4Q>RQ!zr'!x?;!#7rH@!#7r64Q!#HA%>!&BT4>m!s95n!#7m&n!#7m$o!#7m/!#Gc-!sd$!#Y&8>l!#7m/p!#7m;!s+/:!$23&>bO2S>q!#4o/Q>1Q!vL:!#7{2@Q!#7s0r!|+4!#7s0!zt$s!#7s1>NO2Q>s!#7s3o!#7sA!&Bb'>t!#7s/oO1Q>t!#7sV;H!&Qk-=C!uz%!z2&!#4,&>eO2S>uQ=?O4S>v!#7~'!z0$!&6Y?!#7~7q!#7~/rO2S>xO2S>yO!&7,%>z!#6I'!#7{Dx!#7{7!%S%$!tb28!$VO%>|Q=:!#7=%S>}!#7x:>4Q>[Q>Y!y6%!s:&<Q4c!#:|%S>~!#7{/t!tI$?!'c'7FQ=e!tK%?1!#7{2l!#7{5l!#7{J?!s'$3O2!#;K$>!$R$&!#9q$;oO4S?!#7v$?5O4fjQ>rfiQ1rfk!#7v>>X!#7v%b!$v`0>^Q4bO2S?6!uL$!#7v/!u;%?!tm&4!%t~$?7!#7s5]!#7s$?8!#Yd23Zf0!s`$S?9O2S?:Q!sf+!$vr3?8!t2+;!#8,+^O2S?<Q5vQ>]!$vr6?<!s\&Q?;!#8,2!sE%!so%!u\%=!sP4?6!s5&!$k4$!v-%3S?>Q49!v<'!tD+?>Q?;!#85/u!y27!s+-;H!#855>{!#85,??O2S?@O2S?A!}n4!}R$>wQ>}O4S?BQ1rQ!xd;!#YkH4!#8R3!s8-2!$FK'S?!%-~4?D!s95E!#8M%?EO2O3S?F!$wa0!$gi,!sd$2!$h+7?!%/G0!'LD'4[O!$h+$?G!#8`/!u~%!}u&~Q!}V2!}E+?7!|R-?!%DD&j!#8O3!#;E,;aO1S?HO1S?IO1S?J!ub+2S?K!|u4!#8g/?FO2S?L!#8g2rO2Q?L!#8g2?F!#8g@!uh$O4O2S?M!#8g-!s^$?M!#8gWo!zH6!#7$7!#8+1r!#8+/sO2S?N!#7I6?O!{</!%SK$?Q!{9,f!{1%!wl+>q!wd$!#9s'iO2S?!#JsE?!#sL$!#6z$S!#7x'!sI0O!#8|69!#HT%?TQ=_!#8A%O4S?U!#8|9VQ?0Q>|O4S?V!#<3/4cQ=!$?N$?!%GZ/fu!uk%X!u;9>!$J7%?YQ4M!#;T$>!%;R&!#9}%>O4S?Z!zi&kQ?KfjQ1rfl!#8%5!#4^$?3Q4bO3Q?7!$GD/mLS?[Q=9!#RB$?\!tP$!#8'/1LQ=]g01nSS?]Q3ZQ>!#{N$!}A$2S?!&AX&7S?_!#8}%!s_,8Q?]!#7G&!t/$`O1S?!#7c%bQ!sX&!#8j$@!#8j%c!#8j2!tP$Q?]f!$Rc$2Q?^!#8i7!t?+?c!tk'dO2Q?`Q5vQ>@!#8c,?bQ?dO3!$/J'!%G0&=9O2S?eQ!tp%Q3V!sw$a!$XU2g01o0S?fQ?eQ?`!ta%d!#8x,\!s5&46g01oMS?g!w$&3S?hg0209S?i!w;'!tc,hQ?d!#9&/!$ud&!z7/?WQ!yM2?Y!{90!#?8&fm!#?C5m!#?CI!#=`-O2!zA+?ZO4S?j!z3;!#9PE!s55!#9_1!sJ/VO1S?k!#97$!#K+,S?!#J~4?n!s95o!#9j&o!#9j$pQ4@Q?g!#9421FQ!sd$2!%Ap7?!#KT0!#lo-?!#KT%O4S?q!#9o0!#303!~w2!#9o%!#T@&O4Q?XQ!vw+!#9o2@Q!#9W0r!~K4!#9W0pO2S?!#K@2?KO2Q?!#K@3?p!#9WAq!#9W'!#K@/!s^$?!#K@W<>!#9WYs!#9W/tO2S?u!#9W7v!#9W-wO2S?xO2S?y!#9Z'><O4S?zQ!#9='?YQ?A!{N$!#9]'jO2S?{!u<7!#9]1uO2S?|!#9`'}!#8\&!sL1v!#9`7!$Zy%?~Q>3!#8z&@0O4S@1!#9c9z!yA$TO4S@2!#;m/4M!#;m/!#9`%!tE$S@3!u>9>[!tN%@4!#3J8n!#3J5n!#3JYYO4Q>!#G,&!#;c$!#Md%@5!{_$lQ?rfkQ1rfm!#:e8?gQ=^Q>iO3Q?^!#Ke,?[Q>T!#U5$@!#Ke51LQ>xQ!#:[$??!#:[-@!#Kj'S@8!#:[2>S!#:[,!t&$9O1S@!$`J$@;Q!sX&!#:[$a!#:[$@<!#:[5!tK$!#:['@7!#:[:!t?%@<!tk'=O2Q@9Q5vQ>a!#:[,@;Q@=!#:[5>TO2S@>Q!tp%Q3VQ>S!s3%!#Lz0?fQ@>Q@!$kk$!sp%!t#&6!s5&!w1%!vq%3S@?Q?i!w#'!tT,?Q@=!#:L/!zI'!zx5!zg2!z$/1LQ>2!wb&>d!wb-!#Ha%O4Q@3Q@5O4S@@!y:9!#nOZ!#9x1!sM'6!%TR%S@!%Th-@!%Th4@!#Lh4@!%Th&@!%Th$@E!#9i0!#nP,@!%T[1!$|m,@!%T[0!s\0A!#9i'@F!#^<;!#5/1!w6%@7O2S@G!#5:&?{Q@0!#XN$!vw&!#9l2!#9o$IO1S@!#qM+2S@I!}Z4!#9t/@EO2S@J!#9t2rO2Q@J!#9t2@!%TqA!u[$O4O2S@K!#9t-!s^$@K!#9tWj!#9tYt!#9t/uO2S@L!#9t6@M!#9t,@NO2S@OO2S@P!#9t+\O4S@QQ!#9T'@4Q4MQ>Y!#9t,kO2S@!#LSE@LO2S@S!#9t&@T!#8m+U!sO1M!tl%!&Bm1FQ:!&#R%@WQ>U!}'&S@X!#^Z:?SQ@3Q?~O4!y{7=!#D\%!#9|1w!tJ%!%UF9?0!tP&Z!#9|8o!#9|5o!#9|SS@[O2S@\O2!#=4$>!$EN&?1!#Ng+O4S@]O4fmQ@IflQ1rfn!#:&;>yQ?@O3Q@7!#:&0?|Q?xO2S@^!uV$!#:&2@L!#5F%@N!#5F'S@_O2S@`!#:,+a!#:,2?u!#:,+!t,%bO1S@!%in$@dQ!sX&1Q3ZQ?w!#:,%e!#:,5!tN$!#:,+`!#:,:!t?%@e!tn%fO2S@gO2Q@bQ5vQ?w!#:0-dQ@g!#:05?|O2S@hQ!ts%Q3VQ?u!s3%!#:04hQ@b!t_%g!#:0,^!s5&!w7%!vw%3S@iQ?i!w,'!tT,iQ@g!#:0/x!z,6!},2!#:&1?N!#>f&P!wb-jO2S@!}G$l!}[&S@mQ@RQ!|4'!yI;!#:9E!#M#=!#:90!'D0$S@!#LW,S@!%xy4@!%xy4@!%xy&@!%xy$@r!#:4/!#L\-@!%xy0!%#N-@o!sA0!#qh-@n!#:4+!%y96!vK%!s2&UQ!#41'@!#Xc&@`O2S@tQ=bO4S@uO4!vu,S@vfm!#::3@Q!#:20w!}b4!#:20rO2S@!%xr2@IO2Q@!%xr3@!%xrA@!%xr'@!%xr/!s^$@y!#:2V=?!#:2Yu!#:2/vO2S@z!#:27!#go-@!%S{$@}!#:/'?1O4!wi-!#7,&@gO2S@~Q>|!{Z$A!&lH%flO2SA!$<-E@z!tR$2FO4SA2!#9,'!sI0{!tZ$A!#Kf1FQ:o!s^&4!#^B&O!$LU;?}Q@YQ@W!#@e$!u;&4Q@G!}d'A5!#:+/x!tB%6!u89?X!tH&7!#:+8p!#:+5p!#:+TA8!tT%9Q?TO4Q?!$w$&?YQ4c!{p%A!%k@$A;O4fnQ@wfmQ1rfo!#:/;@SQ@OO3Q@`!&--,xQ!|P$!|14!#4J<!s/;!s%'7hO1SA!&H;&A!&d3,SA!&d,4A!&d,&A!&d,$A@!&-#/!&GJ'1FQA!&d,0!#li-A!'2?&7TO4SAA!#3lA!s8&T!#8-2@[!wj-2SABO2!wE%@VQ!#3~0!#3{5!v,'?HO1SACO1SA!#oP+2SAE!#43@A@O2SAF!#432wO2QAF!#432A!&c`A!ux$O4O2SAG!#43-!s^$AG!#43DA0Q!}y2A2Q4M!}X%!}E+A!#;h3@z!#@L&|!#;h+AHO2SAIO2SAJ!}b$SAK!vk'!z|&AE!z|@4ZQ@\Q7dO3SALQAB!&-'%AL!#?:2@\!|v02QABQ4nQ@\!&~D&Q3V!xU16!#ze-@`!#x/$AM!uo$q!#ze4AH!}[/NO2SAO!#zh4@_!#B@$AP!#B@+?:Q!sQ+!#zS3AP!#zS&AQ!#zS'@`O2SARQ5vQ@_!#zS6AR!#zS&AQ!#zS5ARQ!#zH%!sE/AM!s5&!#lh$!ui%3SASQ49!uw'!t9+ASQAQ!#Al/y!y>E!y&2A8!wX/O2!y[+!xt%SAT!xw?!#g\E!s;2!#T\,!s/&IO1SAU!#3v$VO1SA!&F'4AX!s95Y!#4I&Y!#4I$Z!#z4/!'>l-!sd$!#gH8A!&FZ95Z!s{%[O4SA\!#4_/A!&FU,A5Q!#:$:!w,%AOO2SA!&Pu%A^Q!#9$,!#8o$!vu$!#AX4!#4K0_!}54!#4K0ZO2SA`!#4K1AEO2QA`!#4K3Z!#4KA\!#4K'a!#4K/ZO1QAa!#AXWb!#AXYv!#AX/wO2SAb!#AX6Ac!#AX,A!$00$Ae!#AX+YO4SAf!{r,A7Q@t!wO$!#Ta'mO2SAg!x9?!u3%Ab!#AM,h!|[3!#?N'q!#?N5q!#?NUi!}S2@W!#Bb1A!#N]$!u$2;!$fl%Aj!~M4b!#8Q%A!#`?+SA!%t}$A!#M8'AmO4SAn!#C88@TQA6QA4!#EM1@l!#EB'!$#k/fyO2SApO2SA!$s306z!u@1!&IO$Ar!#WF%!'{M&@4Q4c!#:7%s!|A&oQA_fnQ1rfp!#{{;AI!#{{$AO!$4{0@g!#9<%!&hC/AQ!#8v5!&kl$SAu!#8v0Q!#8v;u!w}&vO2SA!%1M+@gO2SAxQ5vQ@f!#8y7x!#8y'w!#8y6x!#8y'!sE-At!s5&!#8y%g!#8y%yQ49!u\'!#8y+yQA!%0z0!'1<&!xU/AoQAq!{kE!#<[%k!zh/z!x+%{!z7&|Q!x7-!w~%SA}!x%9!#g'K!#9;4!s>$A!&MT&A!%T%4B!%T%4B!%T%&B1O2O3SB2!#90/!'&t'1FQB!%T%0!#fL-A!%T%&A[O4SB3!#fO;!#4#-!vl2AQO2SB4!vQ%B5!#4C,AgQAm!#Bb%!vT%!#8r2!#8u$CO1SB!+KQ+2SB7!{~4!#8z/B2O2SB8!#8z2_O2QB8!#8z2B!%TPAB!%TP'B9!#8z-!s^$B9!#8zV>7!#8zYw!#8z/xO2SB:!#8z6B;!#8z,B<!s:%=!#8z'@4O4SB>Q!#8Z'6zQAJ!{0$!#8z'nO2SB?!|5EB:!#8z+B@!#8z;r!#8z5r!#8zTBA!sU,SBBO2SBCO2SBDQA!uJ$E!tj1;!up%F!u73;!'bg%BG!u#3B:!#91%B<!#91+BH!tU$!#8H%BI!#U=:A2QAqQAjO4SBJ!#<x0~!#<x/!#9'%!#3U$BK!w+E!v[%B!#Ip-BLO2SBMO2SB!$Ir%BO!ut1A!#<<+?!#GZ&@ZQ4cQ>YO4SBPO4SBQO4SBRO4fpQB7foQ1rfq!#9e5ASQAQ!#9Z1k!#9Z$BS!u#$!#9Z&!&zW5@j!#9Z$BT!#9Z0w!#9Z:BT!#KR&B!%wR+@kO2SBVQ5vQ@j!#9W6BV!#9W&BU!#9W5BV!#9W&!sE/BS!s5&!#9W%!uK$3SBWQ49!uY'!t9+BWQB!%vt0!$&]6!|h/A^!|h-B?QBIO4SBXQ1rQ!w<;!#K5E4!#9+0!#8r'VO1SBY!#8[4!%TC4B[!#8n&[!#8n$\!#8n/!'rs-BZ!#8n0!$3],!t:$!#8n+]!#8n/BX!|43!{{/!{M2AwO2SB!,=U%B_!|?,SB`QBKQBQ!s3%afp!#8t3@Q!#8l0b!{,4!#8l0\O2SBc!#8l1B7O2QBc!#8l3\!#8lA]!#8l'd!#8l/\O1QBd!#8lWY!#8lYx!#8l/yO2SBe!#8l7f!#8l-!':c$Bh!#8l+ZO4SBiQ!#8L'A|QAlQ@W!#8l,!~+$!&Wd6!#8l2e!#8l,k!#8l;s!#8l5s!#8lUl!#Jh0SBm!#74%n!td1!'Nb$B!&BN1FQ<!%VV%Bp!#8f3e!#8f&g!#8f,!$d]$!zg'rO4SBs!#8i9h!{+$GO4SBt!#<g/@t!#<g/!#8i%!#hD$Bu!w%E!#8i%q!u~/!$5j$B!%6J%Bx!ut1l!u+$!#LJ$!&2i&A7Q4c!$IY$B!&95&qQBbfpQ1rfr!#8`6yQAw!#fE,{Q!}S$!}44!#fEB!s2'!$A>$O1SBz!#4\4{!#4\&{!#4\$|!&lz0!#e^,!sd$2O3Q4qQ!&~%%TQ!'gp%T!sc%}O4SB~!#4Z;!#3w$!w8/BOQAq!{g$SC0Q?yQBPO4SC1O4SC2O4SC3!#4D5!s%/@Q;`!u?$C4O1SC5O1SC!#4a-C7!#4aA|O2SC!#FO2BbO2QC!#FO4|!#4aA~!#4a&C!#FO0|O1QC!#FO?!{D5!{3/!#IS%!{3$SC:Q!z|2BxQ4M!z5+!y|-C7!y|=!#eP$Ap!&l`+B}O3SC;O3SC<!s?$SQ1<QC!}b,fy!+D-$C=O2SC>!sJ8!#?9%ApO2!y,%2QC>Q4nQApQ2@!t2$Q3V!sp&O6g021BSC?Q11!|V+O1SC@QC=fyg021_SCAfyO1O6O6!{y-!y0$C7!{yR!#O{-!y]-7!$7V%SC!$7R,SC!$7L4C!$7L&C!$7L$CE!&v9;C!$7L0!#b0'7B!s<$!|:$C!$7/<!#@y1BN!xm+G!#@|'CHQ1rQ!|7%I!#=U7!{r1J!{rACEO2SC!&dp2C7O2QC!&dp3C!$6}AC!$6}'C!&dp/!s^$C!&dpK!#;t14M!#;t&BjQBr!#JM-!{}8BK!#L,$CM!|$'SCN!|''J!|'CBMQ!{u%OQBM!{Q'O!#:Y,L!{v&PO2SCQ!sK9!{v%BM!{v-QQ4nQBM!{v-!sq'O6Q!{r+C@QCPQBLQCAQBL!{g5IfpQ!xA4!#8bE!{m-9!#X,,SCR!{U5S!{U'S!{U%T!{U1!#F/,!sd$2O3Q8B!{B&U!{B0!zj%!we0!#F2,B_QA]!#>,&CVQBKQ!#8S$WO4SCX!#8S8@Q!#8>$Y!{J/Z!{JB!wv$[!{J3JO2QC[!{J4T!{JBU!{J+\!{J0TO1QC\!{JZBw!{J&SC]!{M5!sY&!#8k0!#wc%O4QBuQ!{G,Z!#8LCO!{G&^QAO!zz'!'&E'LQAN!{G&_O2SC`!sK9!#8?%O!{G-`Q4nQAO!{G/!sq&!{G3_QANQCAQAN!{G5XfpQ!x>4!#80E!#O944Q!,xT31SC!'VQ3SCb!{V'b!{V%c!{V0!#rY-!sd$!$5&,!#O=&6o!#8,,d!#8,5!#7f$!x%&EQ!#Y9'BGQB^!#XX%O4SCeQ1rQ!{f%f!#8&8!{^0g!{^BcO2SCh!{^3ZO2QCh!{^4c!{^Bd!{^+i!{^0cO1QCi!{^E!{?%!un&nQ!#JM'Bp!{1$!+dV,!{[>A{!#;Y'j!{^1g!{^Dw!{^&kQAw!{9'k!{^-v!{^&lO2SCm!sK9!{^&w!{^-m!{^$w!{^0v!{^8lQAv!{^$v!{^5ffpQ!x>4!#IcH!s%$!#@S+SC!$cb4C!$cb&C!$cb$Cp!{J1!'B>,C!$cb&96!{7&!$c20C!+m],!#7[$!s2&0!#^U/BD!#rw%!wf$!#IF:@QC4!to%r!tz,sO2SCt!{ABpO2SCu!{A3gO2QCu!{A4!$c:AC!$c:'Cv!{A0pO1QCv!{A`B4!#;$'wO4SCx!v\-j!#@K+!#@:$!s2%A7Q4M!~s+!{D%t!#@ECC!{D&yQBC!zw'y!#@E,B!{D&zO2SC{!sK9!#@E%C!{D-{Q4nQBC!#@E/B!{D8z!t5$AQ1L!#V5&!sk&SC|g022@!w1$|QCzg022\Q!#hK+Q1TO3O4!{y&!$L61CsQ2!%;m$1!$M33!#5o-!yW+O2SC!&m6'!#d9%C}O2!,hx%CtQ3IO3SC~g023?!t-+!#bs&C~QC}!#bs/|!wj'!x&IBm!#7w+D0!x,9!~74@!#:c0!#:f14!s;<A!'yI3!s$/SD!s96!+u4$CQD2!~i$D3g024J!~h&!wX'!~m+!sh$!#;9&3!$=b$D4Q!#TG5!#Mz-@Q!'o12!tN,5Q2;QD4QD!']{$D6O2SD!']{6C]!#Y_%C}O2SD8QCw!#8n$D0O4SD9fqQ1p!{~4SD:!#30/D3O2SD;!#302tO2QD;!#302D3!#30@D!'],'D<!#30-!s^$D<O3dg0256!#3+;!uF&~O2!uC0fq!z[-0QD4Q1;QD6O3O3SD=!~Y6!t/,!u}$!sJ?D:O2!#dcT|!#]z/!#dcLy!#dc/zO2SD>!#dc6D?!#dc,D!&m#$!#d`&A7!#OQ$!tY%!#q=1!#c`'D>!#ay%D@!#ay'!#`C,DA!t6%BQA!}A&C!%p-3!s+%!#a60D>!tZ+SD!+rD0!#e9-t!#e95t!#e9S!sR-!t{$EQBG!$0{1D?!t^%!u$1<d!tp&FQA]!#AH&DG!#vH:B@QBuQBp!#pC$!s:%!#V^$!#hU-!t@%f!$OT$DH!vJ9D!%-j$QBuQAjO4Q@}!sH3@!%cd%DIQDE!#C^'SDJO4frQD=fqQ1rfs!#:h5C~QC}f0O5g026BQ!zm;DCQD8Q!ud'!s~%f0!s}6i2@1y!t&$@QD=Q1pg027LQCsQ1oQD4QD6Q2!+F\$oO2O5O4!#9t%1!#^5$:0Q1X!$Oc%DK!#vj&1!xs,0!z@&!|,<!{\2!{Y,!zp8Lg028USDMQ1Lfz!tM&y!tM%N!%P:$!#x/&!t]&!u3$DN!#48$11f0QDNO3SDOeQDO!u>$!,{S$bg0295SDPg029aSDQQ11g02:JSDR!sJ$4O2SDSQ!s4&3O2SDTO3g02;3SDUQ!sW$QDT!sG'7O2SDV!sG%_SD!&LP$!t7$QDP!sT'!sQ%2Q33O1O2SDXQDTO3SDYQ!sx66O2SDZO3Q!ss'!'M@$O3O3!+LG+2<KSD[!sV$cQ11f!v8$\f!'M^'O4!'M`+f!'Li8!'Mw\!+Pb$!-Ip%2SD]!'MO%SD^!sfAD]Q3uQ!,wb,!,w_+!ts:!,x%D!t~Dg02<iSD_!s7$rg02=LSD`!s4$vQD!,^j$D!+O5HD!+O5$!'Po$QO2SDb!uA+O8O8!'PF:!zi$<i2A4__x!~A%ASDc!ve$1Q1SQ!,w+'!,wK$DdQDd!+Oy,Lf2!{j&3!sF%eO2Q1UQDe!tU$O!,w^+!,wd'!s+$ASDff0f{f|fWfXO4!&h,$i2B5heq_x!s5$B!tN$!,xs%!st%SDgeQDg!~_&:0f!'U;$SDhQ!~X52!~X0<N!~8@QDMf!#;0&i!}y+!t6%!t+F!#3^&f0!#3MFQ!t13g02=oSDjf1!tQ&k!t@If0!t8Mg02>L!t/$!'X1Bg02>m!{:V!z<$!u6%lg02?QSDmQ3o!zG'6!'Wc;!u_%6DQ1!#5#$@8!yG%!+V_+!#6:%1Q1LQ:0Q6DQDk!w{%!t@%O2!s_%U!x3$!'ZbD!}RCuQDl!}/+!'Yi:UQ1T!tL$!tv-!|%+Di!{p&i!to&!yc'jf3!vC&n!xS64!xS/f0!zrD4!sr&o!zr3!t'?=m!st8!sj3:0QDn!t-&p!su:!$sz$!sl?1Lf3Q?]QDp!#7:$q!sp,?9!sU5!sF-f0!sE/!#4A%!#;s%!#:>'g02A<SDr!s1&eQ1!#CX,SDsQDXO3!#:t%tQDW!#:V-!y6+!#:O$D\f!#:T&3O2O4SDu!#:JC!-13ADmQ!#8-$!#7~$DlQD]O3!#:G&@!tu+vO3!#:I'!#9P,!#8A?!#9-+BFSDx!t4-]QDlO!+-z$Dy!tR$!#:w'!#8XA!#8P$i2C4__x!w@%C!w@,!w\'!};'f!u2$zf!}5$!xB&1Lf1Q?]Q:0!#6N%O1O2f3O3!#8R4!s+$C!xT$QDj!{1+{f4f2!#8a&Q3ZQDq!yq$g02Bi!y6&!xx7!#@5&5O2SD|QDt!#@8%!sM4SQDY!sB+!#@R+SD}!y#,u!#@4|!wS+!xNBv!#45/O7SD~!#?|BD!#?|eQDy!zI'E0!tqByQ3uQ!-9O%yQ13Q18!vj$!#?aL!z/%!z#3!-7o'2O2Q1U!y`'2SE1!#8X3f2!yv$2O3SE2!#@%1!zF%!#6n%E!#Fb$E4O2SE5Q1UQE4Q1OQ1P!,h+$!#@<=!zh0{f4f1f2O5SE6!#8F%2O6!zg&5o!zg$D?SE7!zj0!ysP!xXg!x'Jz!wsdE1Q!w?%!vs,Q!vkEQ!v[4p!#9<$E7Q!#9d$!~B0PQDT!#8B-EU!s-%F>Q!#?[%!#82$E8!~k18O2!s7'r!s+$sQ!#L1$S!+2O$Q!#M/3!t5,Q!ss,V!s/'ZQD|!s`2!#Lt4!xPh!#KvB!#9Q43rO3Q!#9A-E9!t3D!yR9!#MEH!#K&,SE:!#4$f!#Lk$rQDlO3SE;!#5~GE;!{-6!{0\!#3d$2Q1LQDz!#3]&<!#4?+3O2SE=Q1Uf3!#KZ&E>!#3|+E3!#C|$E3!{k9!#3^<f4QD{f1f2f3O6SE?!|'2n!|',nQ!#;G;V!{R4|O3!s:'XQE8!zy-!sc4Z!s/'|!#;o+!sX2!#;s,E@!{Tp!ziE!yx/{!xR`E<Q!wz%!x7'!wqMQ!w_0!#O\$DnO2g02Fg!wa0!v>~!v>E!}8V!#Do$!#=b/`O1O3SEAO2Q3pQ3r!}EH3rQ3uQEA!}Ei!wq+1EQ?]!#=D%1F!tj%2SEBO1f!}%%f3QEB!x5Xi2D1R!s5$Di2E1E!s1$EQ<KQDhQ<G!xK$H>f1f!'a;$!#ap$Dh!s>$IV!#Ut%!#967DTQDS!#9ZADT!}[&!#9D3SEC!yY+3d!#EfZ!-UwF!#7p0D!#7pn!#Uk$8c!#6G$E!#:8'F!#7{AE!#E00C!#E'/!ycA!vt$g!#T8,hO2SEGQ1U!wr$!yY+9!#lB&!y</f0f2f!yq$H!#7$1h!#7$+!x`$!wdP!vsE!v0Jz!u}V!ur,!-XY3Q!u]/SEIi2F2HX!s9$F!s+$6QBeg02JlSEJfyf!wW%!#YT1!z[F!#F+,w!u/CSEKQ11Q42QDd!tz/SELf0fzfVO!'Jl%QEKQ!s:$yfU!s:'SEMO4!#~f%1QBvQ1ifyfxO2SENO3SEOeQEO!#W@&ifzfyO2!s2$ZQ1Rf~!#vtD?T!#vtYz!#vt/{O2SEP!#vt6EQ!#[;+O2SER!#vt,DI!$\='pO2SE!-z[&!$WU0!+b>$SETQA!&G^$D8!#s-8!u?/EPO!#vR'EU!#vR;uQ!#vR4u!#vRbEV!#uN$!t^0!zj$!u$3=7!tp&WQA{!#uo%!#vO;kQDHQDF!#zG-!$Bd$!#yd$!vQ0}!tW%!%|k9ET!tE&YQDH!#xN$A!'W~3@!'VY%EZQEV!#x>%O4O4fsQ1pfrQ1rft!#uP,!#^d3x!#jh%!%Xf$E[Q!#^f'DLQDMQDK!y&%!s_'!sH&!#sf$K!#sf-KO3SE\eQE\QDcQDf!|E${fVfW!#YM&!s+$BQ!#jm%EI!~P1:QEJfxfwQEM!|r+xfT!|r,]!|r/LQ1ifxfwO2SE^O3SE_eQE!%}[&EN!|l+p+01@!|oF~!|oZ{!|o0|O2SE`!|o8a!|o/O2SEb!|o+EZ!|o+qO2SE!,s0&E!$h/01if|!$bN$O2SEd!y$$!|vK`!|v+!|s<v!|s6v!|sde!{r%!t[0a!|s8\!{/&fQBN!|;&!|s;DDQEXQEWO4Q!#4<+OQ!#4&+!|s/~!tW%!%5e9E!$%f%EhQEX!$%?%!,}&1FQA6!sK&iQEe!~_+O4ftQ1pfsQ1rfu!|s?w!|s&!$fm$Ej!|s3E[!|s2j!|s,E[!|s-E[O3SEkeQEk!|s+yfzfUfV!|sHAbQEJfwfvQE]!|s+wfS!|s,l!|s-AzQ1ifw!u,$3SEmeQEm!|p'^!|p0A!|pE@W!|pZ|!|p0}O2SEn!|p8o!|p1!|m,i!|m+r!z65!|p2{!$~'$O2SEp!|>6if}!$/,$O2SEq!yF$!}9KnO2SEr!}<Cw!}<6w!}<ds!|;%!t^0o!}<7>1!{P&t!|\,!}<;EUQEgQEfO4Q!#4a-Ep!#4H&!t=-p+01@!t?5!tE'E!&R&%Eg!#<%%h!sH3A!sH's!~z+O4fuQ1pftQ1rfv!}65g02LB!#`?$MNSEu!}C%!w1,0!w14\!w&Y!t=%f0O1Q1g!#tJ$i2G1a!s>$GSEvQ!-zR+2MkQ!/3y9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%x9!$Hx8!s$~!s$~!s$~!s$~!s$~!s$6Q1TQEvO3!/0_$fvQElO4!#5Q$QEvfvO1!s@$Q!#_T%S!sA'u!#^#$Q!$0D,2f1!#}U&SEw!#w#&f0!sG%!s[%2f1!s[&SEx!sR%QEx!sR&3f2!sg'g02O5!t1%f1n20010!s#$12!s-%0i2H1mpB012Hi2I1n!s1$I!tu&EwpB112H!s+$I!$#p$!#9;'x!#=F5x!#=F]SEyQ1gfxO1f1!$$m'!s:+O3!#E'&gfy!,h4$!#Bb'!&ggE!%A=1!#BbK!#M[$!#Be,p+01AO2SE!%rB7E{!#Bh9!#=d'Bu!s:$!#Bv'u!#BvC~!#S3$O2SE|!#Bv6!t`$!#?L'O2SE}QEf!#B|L!%s#+QET!sJ,>R!tw0!sT'!&eq7?!sR%QEdQDF!#Ao>!tP8!#Ft1}!#Ft/~!vg0!#B50B!ue%~!u'-w!v|1t!tz+EhQE|QEW!#B}6CO!#B}<!%wG%E~QEtO4QE!+|}1FQDH!vZ+!#G:$O4O4fxQ1pfwQ1rfy!#B}4!/$|'!#I{F~!z<3@O2SF0!z<7F1O2QER!{J0F1!zP/QEr!sD&F0O2O5!~/0y!~/6y!~/^!,mu$J2H5pB212J!s+$!#lw$JQBLf0O6!s3'v!s3-DA!s3,OBi2K3sf!#m;$KOB!s$,!s8'!s-3!s@=!s-~!s-$!s8G!sz]!#da%^Q1[Q!/fP+g02OUO2!/X?3O3ei2L1K!z/$Li2M3RB6!s3$Mi2N3RB5!s3$Ni2O3RB4!s3$Oi2P3RB!zc%Pi2Q3RB!#IX$Qi2R3RB!/Cc$Ri2S3RB0!s3$Si2T2BC!s2$Ti2U2MI!s2$Ui2V3SPB!s3$Vi2W3SP!sX%Wi2X3x3!sr%Xi2Y3x3!s@%Yi2Z3x29!s3$Zi2[3x28!s3$[i2\3x27!s3$\i2]3x2!uD%]i2^3x2!uD%^i2_3x2!uD%_i2`3x2!t6%`i2a3x1!sg%ai2b3x1!sg%bi2c3x1!sg%ci2d3x1!sg%di2e3x1!v,%ei2f3x1!v,%fi2g3x1!t%%gi2h2x!t$%hi2i2x!t#%ii2j2x!s~%ji2k2x!s}%ki2l2!$=B%li2m2!/GZ%mi2n2fc!s2$ni2o1F!s1$o!s+$Hi2p2b!t#%pi2q2b!t#%qi2r2b!t#%ri2s2b!t#%si2t2b!t|%ti2u2b!t3%ui2v2b!w5%vi2w2pv!s2$wi2x2SP!s2$xi2y1Q!s1$yo").
Qed.

(** +0x1224: back from deflateTune (rc in a0): s0 := rc ; dsl_note(V, fmt, good, lazy, nice, chain, rc) *)
Lemma u5_note : forall (Q : machine_state -> Prop) (SP : Z) (g l n c rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc c (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_U5_FMT) g l n c rc x17
                   g l n x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 c rc x11 x12 x13 x14 x15 x16 x17
                   g l n x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_TUNE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U5_RET_TUNE, P_U5_RET_NOTE, P_U5_FMT in *.
  (* mv s0,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s2 ; mv a3,s3 ; mv a4,s4 ; mv a5,s1 ; mv a6,s0 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** +0x124c: back from the note: snez s10,s0 ; j +0x18ac *)
Lemma u5_post : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_T18AC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_U5_RET_NOTE, P_U5_T18AC in *.
  (* snez s10,s0 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x18ac *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** +0x1d44: li s10,2 ; j +0x18ac *)
Lemma u5_skip : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_T18AC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_U5_SKIP, P_U5_T18AC in *.
  zstep. zstep. exact K.
Qed.

(** +0x18ac: add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 (P_ACCT) *)
Lemma u5_t18ac : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_T18AC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI PC K. unfold P_U5_T18AC, P_ACCT, P_VH_OFF, P_FNV_BASIS in *.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in PC. destruct PC as (PCC & PCA & PCB).
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** the accounting tail +0x2944 .. P_ARM_EXIT (the 11-15 P_tails, r2 UBSan: one entry, rc in s10, op in s5)       *)
(* ===================================================================== *)
(** what the tail writes in V: n_ok .. last_rc [V+88, V+120) and the digest [V+160, V+168) *)
Definition u5_tail_fp (SP : Z) : list (Z * Z) := [(SP + 504 + 88, SP + 504 + 120); (SP + 504 + 160, SP + 504 + 168)].

(** the digest as zstep leaves it (a land with the all-ones mask, the outer mod dropped by Z_to_bv) *)
Lemma u5_dg : forall d op rc, 0 <= d -> 0 <= op ->
  Z_to_bv 64 (Z.lxor (Z.land (Z.lxor d op * 1099511628211) 18446744073709551615) rc * 1099511628211) = Z_to_bv 64 (acct_digest d op rc).
Proof.
  intros d op rc Hd Hop. unfold acct_digest, P_FNV_PRIME. rewrite Z_to_bv_mod64'.
  assert (X : 0 <= Z.lxor d op) by (apply (proj2 (Z.lxor_nonneg d op)); split; intros; lia).
  change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma u5_tail : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (k : pconst) (af rp op rc : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= op < 2^64 -> 0 <= rc <= 2 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + 504) v -> PCONSTS m SP k af rp ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 504) (acct_vmc v op rc) -> munch (u5_tail_fp SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR RCR MI WF V PC K. unfold P_ACCT, P_ARM_EXIT, u5_tail_fp in *.
  pose proof (munch_refl [(SP + 504 + 88, SP + 504 + 120); (SP + 504 + 160, SP + 504 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. pose proof (wf_n_ok v WF) as R1. pose proof (wf_n_liberr v WF) as R2. pose proof (wf_n_skip v WF) as R3.
  unfold zu64 in R0, R1, R2, R3.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_FNV_PRIME in PC. destruct PC as (PCC & PCA & PCB).
  vat_open V.
  (* ld a0,664(sp) ; xor a1,a0,s5 ; li a0,1 ; ld a2,256(sp) ; mul ; xor s10 ; mul ; sw s10,620(sp) ; sd a1,664(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite ?u5_dg by lia.
  (* beq s10,a0 ; bnez s10 *)
  zstep.
  destruct (Z.eq_dec rc 1) as [E1|N1].
  - subst rc. br_t B1. try clear B1.
    (* +0x2980: ld a1,600(sp) ; add ; sd ; sw a0,616(sp) ; j +0x29a0 *)
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold acct_vmc. cbn [Z.eqb Pos.eqb orb]. rewrite ?u5_dg in V by lia. vat_close. exact V.
  - br_f B1. try clear B1.
    zstep.
    destruct (Z.eq_dec rc 0) as [E0|N0].
    + subst rc. br_f B2. try clear B2.
      (* +0x2970: ld a0,592(sp) ; add ; sd ; j +0x29a0 *)
      zstep. zstep. zstep. zstep.
      eapply K; [| exact MU| exact WM| exact MI].
      unfold acct_vmc. cbn [Z.eqb Pos.eqb orb]. rewrite ?u5_dg in V by lia. vat_close. exact V.
    + assert (E2 : rc = 2) by lia. subst rc. br_t B2. try clear B2.
      (* +0x2994: ld a0,608(sp) ; add ; sd *)
      zstep. zstep. zstep.
      eapply K; [| exact MU| exact WM| exact MI].
      unfold acct_vmc. cbn [Z.eqb Pos.eqb orb]. rewrite ?u5_dg in V by lia. vat_close. exact V.
Qed.
