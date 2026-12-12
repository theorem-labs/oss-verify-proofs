(*                        (api r2          UBSAN, pin             ubsan         , lps         ): the proof of segment U_S03_L,
   D17b/DU/Tr2/Seg/U_S03_L.v (frag_L0x_stmtP + frag_L0_stmtP; statement md5                                 , the w2 copy and the
   tr-plan copy agree).                 11-15 plain                        (frag_L0x_proof l.186, frag_L0_proof l.200) and
   D17b/DP/Sp/P_tr_L.v (tr_LH l.146) with the r2 UBSan values (       , UBSan section: dsl_step inlined, plain shape).
   The r2 UBSan loop head, target_run+0x274 .. +0x29c (11 instructions, read off the pin, symbol + offset):
     +0x274 ld a0 <- V.step_max ; +0x278 ld a1 <- V.budget ; +0x27c bltu a1,a0 -> +0x284 ; +0x280 j +0x2a6c (budget spent) ;
     +0x284 add a0,sp,504 (&V) ; +0x288 jal dsl_frame_hdr ; +0x28c ld a1 <- V.budget ; +0x290 sw zero -> V.nbits ;
     +0x294 add a1,a1,1 ; +0x298 sd a1 -> V.budget ; +0x29c bne a0,s7 (s7 = 255) -> +0x2d8 (dispatch), else +0x2a0 (VM frame).
   UBSan differences from the plain route: V at SPF+504; the loop head carries no flag in a0 (the statement's registers);
   dsl_frame_hdr is NOT a leaf on UBSan (a 32-byte frame below SPF, saved ra/s0/s1/s2, calls dsl_fetch): its contract is the
   11-15 UBSan one (U_frame_hdr.dsl_frame_hdr_spec), the site dsl_frame_hdr_spec_r2, so the walk's footprint holds
   (SPF-32, SPF) and the walk hands the stack fact [stk] over to its exits (the 11-15 UBSan tr_L0 shape).
   Section hypotheses (        R1, R3,    ,    ):
     AMP                    : arm_machP ..   (11-15 D17b/DP/Sp/P_fr_loop.v:46;      P_S03_L takes AMP as in 11-15)
     dsl_frame_hdr_spec_r2  : site                                          (11-15         D17b/DU/Sp/U_frame_hdr.v:83)
     minv_reframe_r2        : site                                    (           ; 11-15 D17b/DP/Sp/P_fr_lib.v:444)
   Local pure lemmas (   ), under their 11-15 names, each with its 11-15 source in a comment. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2 minv_reframe_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S03_L.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_S03_L_proof () := KReplay.lz_vm "#$2\I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!v7a7VmCells3vmc!v5Y!sp'5VmRep6vm_relI!sod5vm_wf00!y&,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!ya?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!wOW4!{O$Prelim7zlengthC!|Bg_prog!spf5d_cf!so`!zl'8mv_arena!y482eq!yN49Datatypes3nat00C!sE;6!vW%I45stdpp9bitvector;definitions2bv00!xz>N02!u]g:mv_scratchK!uE@2!sEA1!t[g7mv!xwd!sr';!sr&_len!svg5mv_pc!zaf4d!snb!t`'9mv_op_off!tdf8d!srf!th'<mv_frame_end!vQife!tgg6mv!~~k:!sq%!yuk:mv_repeats!vOf9d!ssg!#5a-ters!wI`!#<a$2zb!uUf7d!t^e!#3--step_max!tif:d!sth!~B/budget!~Bi!sre!y'/steps!x>i!sqd!#9:-n_ok!tef6d!spd!y|/n_liberr!y|i!stg!y|/n_skip!y|i!sre!th'=mv_saw!vXm<d!svj!#7_-last_r!#>[f9d!ssg!}Z/n_chk!}Zi!sqd!z-1fail!z-k!src!th/failed!thi!sre!{p/alloc_ba!#;@`!{p,!svi!tp'<mv_out_byte!#8df;d!sui!tn'>!tn&writt!#C<`!tp&=d!swk!z>/diges!#>-i!sre!th'6mv_rn!#TRi!sob!#>&-liv!{tg6d!spd!#]4%hs_re!#5/f3d_h!vDg4mv!soi7mv_bi!#Kgg6d!spd!#;'/!tej7d!sq%!#cuf6vmc!#b=15Lists7ListDef6Forall!#[+>!#`=+1!#\u8or00I:!t{U6Common3Dsl8Dsl!wZ%handle00C!swl_kind!suk3h_!#7[f9d_sched32!ssi!#<3$n!#3@d=!#3@$_!#aT&!#_U94prod00K!zan1C!ys78eq_ind_rC4!#h}%9micromega;ZifyClasses7rew_iff!#iL;6of_nat!smB5mkrel!tX87iff_sym!t034Znat5Nat2Z7inj_iffK!#f+:1!sc>9is_nonneg!u:<>pow_po!sN'!}D84True!#mJ=:pow!sf&!#d{;4list01I!vJ5:ZM!vU,!t#$!xd$!#hU=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#kI<!v>%!t8J5!t8E7!t8<6option02!x9<8B!v;&C!{&@CZ!sT$Checker_sou!xn?boo!#;o/!sF81!t@A=!t@0C!{^<4fin!#Nqg4zu64!~HB2K!u&@!~H02!xND5Psatz06!sOK!tLO1!#3N?3!sD@1!vmj32!xqB!#ujg4zi31!vaK4!|\>3Pol01!#}g?3!#4>E6!~6I!#5UF3!#<N76!#>$$!#H\gNHANDLESC=!ssU4D17b2DU3Tr22Pf=U_S03_L_proof4SegL9!#AZ%w!#tVg4h_wf!#?}A;!#@l%_rev".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* =================================================================== *)
(** ** Local pure lemmas (   ) *)
(* =================================================================== *)
(** 11-15 D17b/DP/Sp/P_fr_lib.v:87-116: reduction whitelists for the D-state and the cell record, and [vm_rel] field by field *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbn_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.
Ltac vm_rel_from REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbn_in E1; dvcbn;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:37 (over the site's footprint form, [Forall]) *)
Lemma wbelow_disjoint : forall W lo hi A n, Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W -> (A + n <= lo \/ hi <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:43 *)
Lemma wbelow_outside : forall W lo hi x, Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) W -> (x < lo \/ hi <= x) -> outside W x.
Proof.
  intros W lo hi x HW Hx. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:56 *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:118 *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:199 *)
Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_lib.v:209 *)
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

(** 11-15 D17b/DP/Sp/P_frame_hdr.v (hbyte_range; U_frame_hdr.v:45), over the site's [hbyte_r2] *)
Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte_r2 pl payload pc) < 256 /\ pc <= snd (hbyte_r2 pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte_r2. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

(** 11-15 D17b/DP/Sp/P_frame_hdr.v (frame_hdr_fun_bounds; U_frame_hdr.v:53), over the site's [frame_hdr_fun_r2] *)
Lemma frame_hdr_fun_bounds : forall pl payload pc0, 0 <= pc0 <= pl ->
  0 <= hdr_raw_r2 pl payload pc0 < 256 /\ pc0 <= hdr_pc_r2 pl payload pc0 <= hdr_fe_r2 pl payload pc0 /\ hdr_fe_r2 pl payload pc0 <= pl.
Proof.
  intros pl payload pc0 H0. unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2.
  pose proof (hbyte_range pl payload pc0 H0) as [R1 P1].
  destruct (hbyte_r2 pl payload pc0) as [raw pc1]; cbn [fst snd] in R1, P1.
  pose proof (hbyte_range pl payload pc1 ltac:(lia)) as [R2 P2].
  destruct (hbyte_r2 pl payload pc1) as [lenb pc2]; cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3].
    destruct (hbyte_r2 pl payload pc2) as [lo pc3]; cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4].
    destruct (hbyte_r2 pl payload pc3) as [hi pc4]; cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo + 256 * hi) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_loop.v:140 *)
Lemma hbyte_fetchZ : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte_r2 (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold hbyte_r2, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_fr_loop.v:147 *)
Lemma fetchZ_snd : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

(** 11-15 D17b/DP/Sp/P_fr_loop.v:150 *)
Lemma frame_hdr_fun_hdrZ : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun_r2 (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold frame_hdr_fun_r2, hdrZ.
  rewrite (hbyte_fetchZ prog pc) by assumption. pose proof (fetchZ_snd prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZ prog p1) by (try assumption; lia). pose proof (fetchZ_snd prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZ prog p2) by (try assumption; lia). pose proof (fetchZ_snd prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZ prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.

(* =================================================================== *)
(** ** The r2 UBSan machine walks of the loop head (target_run+0x274) *)
(* =================================================================== *)
(** 11-15 D17b/DP/Sp/P_tr_L.v:130: the record after the loop head (header, budget++, nbits := 0) *)
Definition l0_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc_r2 v payload in
  VMC (mv_prog v1) (mv_prog_len v1) (mv_pc v1) (mv_op_off v1) (mv_frame_end v1) (mv_cfg v1) (mv_cfg_len v1) (mv_repeats v1) (mv_terse v1) (mv_step_max v1)
      (mv_budget v1 + 1) (mv_steps v1) (mv_n_ok v1) (mv_n_liberr v1) (mv_n_skip v1) (mv_saw_liberr v1) (mv_last_rc v1) (mv_n_chk v1) (mv_n_fail v1)
      (mv_failed v1) (mv_alloc_base v1) (mv_out_bytes v1) (mv_out_written v1) (mv_digest v1) (mv_rng v1) (mv_arena v1) (mv_live v1)
      (mv_h v1) (mv_bits v1) 0 (mv_scratch v1).

(** 11-15 D17b/DP/Sp/P_tr_L.v:144, r2 UBSan: dsl_frame_hdr's (V+16, V+40) and its frame (SPF-32, SPF), budget (V+72), nbits (V+580) *)
Definition lh_fp (SPF : Z) : list (Z * Z) := [(SPF + 520, SPF + 544); (SPF - 32, SPF); (SPF + 576, SPF + 584); (SPF + 1084, SPF + 1088)].

(** the budget-spent half of 11-15 P_tr_L.v:146 tr_LH (exit 1): +0x274 .. +0x280, memory untouched *)
Lemma tr_LX : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> VAT psegs m (SPF + 504) v -> vmc_wf v -> mem_inv psegs m ->
  mv_step_max v <= mv_budget v ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_step_max v)) (Z_to_bv 64 (mv_budget v)) x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
         F (Z_to_bv 64 P_UNREACHED) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI EXH K.
  unfold plregs, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_LOOP_HEAD, P_UNREACHED in *.
  pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. unfold zu64 in R1, R2.
  vat_open V.
  (* ld a0 step_max ; ld a1 budget ; bltu a1,a0 (not taken) ; j +0x2a6c *)
  zstep. zstep. zstep. br_f Br. clear Br. zstep.
  exact K.
Qed.

(** 11-15 D17b/DP/Sp/P_tr_L.v:146 tr_LH, the live half (exits 2 and 3), r2 UBSan: budget test, dsl_frame_hdr (a call with its
    own frame below SPF: the 11-15 UBSan contract), nbits := 0, budget++, branch on raw == 255 *)
Section Walk.
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.

  Lemma tr_LH : forall (Q : machine_state -> Prop) (SPF cfg cfgl lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre_r2 (SPF + 504) v payload ->
    stk psegs m lo SPF -> lo + 32 <= SPF -> mv_prog v + mv_prog_len v <= lo ->
    mv_budget v < mv_step_max v ->
    (* exit 2: a VM frame (raw = 255) -> target_run+0x2a0 *)
    (forall (m' : word -> option byte) (y12 y13 : word), hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = 255 ->
       VAT psegs m' (SPF + 504) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_VOP_HEAD) fc None m' (seg_rom psegs))) ->
    (* exit 3: a library op (raw <> 255) -> the dispatch target_run+0x2d8 *)
    (forall (m' : word -> option byte) (y12 y13 : word), hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) <> 255 ->
       VAT psegs m' (SPF + 504) (l0_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo SPF ->
       munch (lh_fp SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_HDR_RA) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v))) (Z_to_bv 64 (mv_budget v + 1)) y12 y13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DISPATCH) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                    F (Z_to_bv 64 P_LOOP_HEAD) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB V PB MI PRE ST LO32 PLO BLT K2 K3.
    unfold plregs, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_LOOP_HEAD, P_VOP_HEAD, P_DISPATCH, P_HDR_RA in *.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
    pose proof (munch_refl (lh_fp SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold lh_fp in MU.
    pose proof (wf_step_max v WF) as R1. pose proof (wf_budget v WF) as R2. pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4.
    unfold zu64 in R1, R2, R3, R4.
    vat_open V.
    (* ld a0 step_max ; ld a1 budget ; bltu a1,a0 (taken) -> +0x284 *)
    zstep. zstep. zstep. br_t Br. clear Br.
    (* add a0,sp,504 ; jal dsl_frame_hdr *)
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx (SPF + 504) v) by (vat_close; exact V) end. clear V.
    call (dsl_frame_hdr_spec_r2 SPF (SPF + 504) v payload lo); [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| lia| exact PLO|].
    clear V1. try clear PB. rename PC into V. rename PC0 into PB. rename POST into ST. rename MI0 into MI.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    vat_open V. unfold hdr_post_vmc_r2 in V. vmcbn_in V.
    (* ld a1 budget ; sw zero nbits ; add a1,a1,1 ; sd a1 budget ; bne a0,s7 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v)) 255) as [E255|N255].
    - br_f Br. clear Br. rewrite E255.
      eapply K2; [exact E255| unfold l0_vmc, hdr_post_vmc_r2; vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
    - br_t Br. clear Br.
      eapply K3; [exact N255| unfold l0_vmc, hdr_post_vmc_r2; vat_close; exact V| exact PB| exact ST| exact MU| exact WM| exact MI].
  Qed.
End Walk.

(* =================================================================== *)
(** ** The segment *)
(* =================================================================== *)
Section SegL.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 D17b/DP/Sp/P_fr_loop.v:46 (   ) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** sites (R3) *)
  Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.
  Hypothesis minv_reframe_r2 : minv_reframe_r2_stmt librep hp.

  #[local] Abbreviation MINV := (MemInvP librep hp).

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:163 *)
  Lemma arena_head_range : forall st L m head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) -> 0 <= head < 2^64.
  Proof.
    intros st L m head [|[b t] ar] [|[[b' A] sz] LA] CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & Esz & -> & A0 & TR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & _). cbn in R4.
    pose proof ATOP_hi. lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:175 *)
  Lemma hs_rel_wf : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:182 *)
  Lemma vm_rel_wf : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U_S03_L_proof ()) [] "#-OXp%1p%2p%3p%4p%5p'2p'3g0000S10Q10g000Ng001ZS11g002cS12g003dS13O3g004gg0061Q12Q13p,2hpf3f2f1f0O7g007:S14!sC%f2!sW$8DS15g008_S16g009;S17f5O2g009YS18f5g00:5S19g00:RS1:g00;0S1;g00;US1<O1O1S1=Q1:Q1;!s%4!sE&>O1S1?O1S1@O1S1AO1S1BO1S1CO2S1DO2O2S1EQ1EQ18g00<:S1F!uh%=BS1GQ1!uJ&f5O4O2Q1DO2Q18Q!sK'>LS1H!sK,6!sK-5Q16Q17g00?US1If6O1!sb&!s2$!sL$!ue$@bS1Jg00A<S1Kg00A[S1Lg00B;g00B^S1MQ1?!uD%Ng00C<S1Of7O1!sc$DKS1PQ!s%~!s%~!s%%g00DjS1Q!uX%RO1S1SO1S1TO1S1UO1!s$7S1V!s?9!s$mS1WO3!x4$J!xY%EIS1Xf8O1f;!s?1FUS1Yf8O1!y+%Q!yL/9O4O2!sU1GeS1Zf8O1g00HoS1[!sT1!sR0J7S1\!sR&KES1]!sR>LQS1^!sR&MbS1_!sR>NjS1`!uB$:!s?1P5S1a!uB/H!uB@QDS1b!tB&RSS1c!tB>S`S1d!sR&TmS1eg00V2S1f!sZ11!s\1W=S1g!s\&XMS1h!t0>Y[S1i!sR&ZiS1j!sR>\5S1k!sR&]BS1l!sR>^MS1m!sR&_YS1n!sR>`cS1o!sR&b3S1p!sR>cAS1q!sR&dOS1r!sR>e[S1s!w_%eg00fmS1t!vW@h=S1u!t'&iLS1v!t'>jYS1w!sR&kfS1x!sR>m1S1y!sR&n?S1z!sR>oKS1{!u'+10YS1|!u'?11eS1}!t'%137S1~!t'=14GS20!sR&5XS21!sR>6gS22!sR&8:S23!sR>9KS24!sR&:YS25!sR>;eS26!sR&=0S27!sR>>9S28!sR&?ES29!sR5g01@OS2:!#<2&g01AXS2;!sP0g01B_S2<f8O1O4!t0/ChS2=!t0&E4S2>!t04!sO&F>S2?!sO&GKS2@!sO2O2!s$Wg01HVS2Af9O1f7!t;%Q1Xf:O1f=!v&-Q1Yf;!#6+7<!#3h1Q1Z!sP%[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f;!tr4a!tr/H!tr?b!sP%c!t-=d!sH%eQ!#5C-<!{e2Q1g!sM%h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!#3q-!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!#3D+Q!#3?-<O4Q2<f;!#3:/Q2=!so%>!so4!sE%?!sE%@!sE2!~jE!s$7!w0-Yf<O!~_7=!~_6!sP$[!sJ1!sH/\!sH%]!sH=^!sH%_!sH=`f<O1f>!s:0a!tr/H!tr?b!sP%c!t-=d!sH%!~_1=!~_6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~_/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~_:=!~_%<!~_4<!~_2!so&!sE%?!sE%@!sE2!~KE!s$5Q2Af=O1f0!w4'Yf>O!~c7?!~c6?O!~c1@!xO2\!sH%]!sH=^!sH%_!sH=`f?O1fA!s:0a!s\%!~c4@!~c6!sP$c!t-=d!sH%!~c1@!~c6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~c/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~c:@!~c%?!~c4?!~c2!so&!sE%?!sE%@!sE2!~QE!s$5!w--Zf@O!~31A!ww2\!sH%]!sH=^!sH%_!sH=`f@O1fB!s:0a!s\%!~34A!~36!sP$c!t-=d!sH%!~31A!~36!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~3/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~3:A!~3%@!~34@!~32!so&!sE%?!sE%@!sE2!}yE!s$3Q2AfA!#=n-ZfBO!~71C!w{2\fCO!~71D!sH2^!sH%_!sH=`fCO1fE!s:0a!s\%!~74D!~76!sP$c!t-=d!sH%!~71D!~76!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!~7/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!~7:D!~7%C!~74C!~72!so&!sE%?!sE%@!sE2!~#E!s$3!w+-\fDO!}g1E!wu2^!sH%_!sH=`fDO1fF!s:0a!s\%!}g4E!}g6!sP$c!t-=d!sH%!}g1E!}g6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}g/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}g:E!}g%D!}g4D!}g2!so&!sE%?!sE%@!sE2!}WE!s$1Q2AfE!#<v-\fFO!}k1G!wy2^fGO!}k1H!sH2`fGO1fI!s:0a!s\%!}k4H!}k6!sP$c!t-=d!sH%!}k1H!}k6!sM$h!so=i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}k/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}k:H!}k%G!}k4G!}k2!so&!sE%?!sE%@!sE2!}]E!s$1!w&-^fH!}C2I!ws2`fHO1fJ!s:0a!s\%!}C4I!}C6H!}C2!t-3d!sH%!}C1I!}C6H!}C2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}C/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}C:I!}C%H!}C4H!}C2!so&!sE%?!sE%@!sE2!}5E!s$/Q2AfI!#<--^fJ!}G2K!ww2`fKO1fM!s:0afK!}G8L!}G6K!}G2L!t-2d!sH%!}G1L!}G6K!}G2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!}G/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!}G:L!}G%K!}G4K!}G2!so&!sE%?!sE%@!sE2!};E!s$/!w$-`fLO1fN!w<0afL!|w8M!|w6L!|w2M!xW2d!sH%!|w1M!|w6L!|w2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|w/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|w:M!|w%L!|w4L!|w2!so&!sE%?!sE%@!sE2!|kE!s$,Q2AfM!#;>-`fNO1fP!w@0afO!|{8P!|{6O!|{2P!x[2d!sH%!|{1P!|{6O!|{2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|{/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|{:P!|{%O!|{4O!|{2!so&!sE%?!sE%@!sE2!|qE!s$,!v~-afP!|a8Q!|a6P!|a2Q!xA2d!sH%!|a1Q!|a6P!|a2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|a/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|a:Q!|a%P!|a4P!|a2!so&!sE%?!sE%@!sE2!|WE!s$'Q2AfQ!#:\-afR!|e8S!|e6S!|e2T!xE2d!sH%!|e1T!|e6S!|e2!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|e/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|e:T!|e%S!|e4S!|e2!so&!sE%?!sE%@!sE2!|]E!s$'!v|-bfT!|52U!wm2d!sH%!|51U!|56T!|52!so3i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|5/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|5:U!|5%T!|54T!|52!so&!sE%?!sE%@!sE2!|,E!s$%Q2AfU!#9r-bfV!|92W!wq2dfW!|95X!|96W!|92X!so2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!|9/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!|9:X!|9%W!|94W!|92!so&!sE%?!sE%@!sE2!|3E!s$%!vz-dfX!{i5Y!{i6X!{i2Y!x:2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!ui+t!ui?u!sM%v!so=w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{i/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{i:Y!{i%X!{i4X!{i2!so&!sE%?!sE%@!sE2!{cEO!#8z%Y!#8z-dfZ!{m5[!{m6[!{m2\!x>2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{m1\!{m6[!{m2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{m/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{m:\!{m%[!{m4[!{m2!so&!sE%?!sE%@!sE2!{iEO!#8V0gf\!{@2]!wi2i!sH%j!sH=k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{@1]!{@6\!{@2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{@:]!{@%\!{@4\!{@2!so&!sE%?!sE%@!sE2O!{>G2Af]!#8,-gf^!{D2_!wm2if_!{D2`!sH2k!sH%l!sH=m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!{D1`!{D6_!{D2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!{D/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!{D:`!{D%_!{D4_!{D2!so&!sE%?!sE%@!sE2O!{DG!vv,if`!zt2a!zt4`!zt2!sH3m!sH%n!sH=o!sH%p!sH=q!sH%r!sH=s!sH%!zt1a!zt6`!zt2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zt/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zt:a!zt%`!zt4`!zt2a!zt1`!zt2a!ztIQ2Afa!#78-ifb!zx2c!zx4c!zx2d!zx4c!zx2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zx1d!zx6c!zx2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zx/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zx:d!zx%c!zx4c!zx2d!zx1c!zx2d!zxJ!zP/d!zP2e!zP4d!zP2!sH3o!sH%p!sH=q!sH%r!sH=s!sH%!zP1e!zP6d!zP2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zP/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zP:e!zP%d!zP4d!zP2e!zP1d!zP2e!zPGQ2Afe!#6H-kff!zT2g!zT4g!zT2h!zT4g!zT2!sH3q!sH%r!sH=s!sH%!zT1h!zT6g!zT2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!zT/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!zT:h!zT%g!zT4g!zT2h!zT1g!zT2h!zTH!z+/h!z+2i!z+4h!z+2!sH3q!sH%r!sH=s!sH%!z+1i!z+6h!z+2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z+/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z+:i!z+%h!z+4h!z+2i!z+1h!z+2i!z+EQ2Afi!#5X-mfj!z02k!z04k!z02l!z04k!z02!sH3s!sH%!z01l!z06k!z02!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!z0/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!z0:l!z0%k!z04k!z02l!z01k!z02l!z0F!y`/l!y`2m!y`4l!y`2!sH3s!sH%!y`1m!y`6l!y`2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y`/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y`:m!y`%l!y`4l!y`2m!y`1l!y`2m!y`CQ2Afm!#4h-ofn!yd2o!yd4o!yd2p!yd4o!yd5p!yd6o!yd2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!yd/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!yd:p!yd%o!yd4o!yd2p!yd1o!yd2p!ydD!y</p!y<2q!y<4p!y<5q!y<6p!y<2!so3w!sH%x!sH=y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y</!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y<:q!y<%p!y<4p!y<2q!y<1p!y<2q!y<AQ2Afq!#3x-qfr!y@2s!y@4s!y@5t!y@6s!y@2t!y@4s!y@2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!y@/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!y@:t!y@%s!y@4s!y@2t!y@1s!y@2t!y@B!xp/t!xp5u!xp6t!xp2u!xp4t!xp2!sH3y!sH%z!sH={!t[+|!t[?}!sM%~!so<20!sH$!xp/!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xp:u!xp%t!xp4t!xp2u!xp1t!xp2u!xp?Q2Afu!#30-sfv!xt5w!xt6w!xt2x!xt4w!xt2!sH3y!sH%z!sH={!sH%!xt1x!xt6w!xt2x!xt4w!xt2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xt:x!xt%w!xt4w!xt2x!xt1w!xt2x!xt@!xG/x!xG2y!xG4x!xG2!sH3y!sH%z!sH={!sH%!xG1y!xG6x!xG2y!xG4x!xG2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xG:y!xG%x!xG4x!xG2y!xG1x!xG2y!xG=Q2Afy!~;/ufz!xK2{!xK4{!xK2|!xK4{!xK2!sH3{!sH%!xK1|!xK6{!xK2|!xK4{!xK2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!xK:|!xK%{!xK4{!xK2|!xK1{!xK2|!xK>!w{/|!w{2}!w{4|!w{2!sH3{!sH%!w{1}!w{6|!w{2}!w{4|!w{2!sH32!sH%3!sH=4!sH%5!sH=6!sH%7!sH=8!sH%9!sH6!w{:}!w{%|!w{4|!w{2}!w{1|!w{2}!w{;Q2Af}!}F/wf~!x#1p+01!%zs3!s;%!x,0p+01!%ol3!sN+!x30!sQ'!x62!sS+~!s{?20!sN'!x?-!sN72!sN+3!sN@4!sN+5!sN@6!sN+7!sN@8!sN+9!sN9!xZ9!sI&Q2<!sf&!x`1!s{+>!s{7!xf&!sK+@!sK5O!}gA!xA$A!xA5B!xA7A!xA8B!xA9A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xA7A!xA5B!xAEB!xA+A!xA7A!xA5B!xA4A!xA5B!xA9Q2A!sD%!~0-!xH$C!xH5D!xH7D!xH8E!xH9D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xH7D!xH5E!xHEE!xH+D!xH7D!xH5E!xH4D!xH5!%e;9!wo3E!wo8F!wo9E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!wo7E!wo5F!woEF!wo+E!wo7E!wo5F!wo4E!wo5F!wo7!}7&F!}7/!wv$G!wv8H!wv9H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wv7H!wv5I!wvEI!wv+H!wv7H!wv5I!wv4H!wv5!%Yr7!w@3I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@7I!w@5J!w@EJ!w@+I!w@7I!w@5J!w@4I!w@5J!w@5!|6&J!|6/!wG$K!wG5L!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wG7L!wG5M!wGEM!wG+L!wG7L!wG5M!wG4L!wG5!%N;5!vn3M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vn7M!vn5N!vnEN!vn+M!vn7M!vn5N!vn4M!vn5N!vn3!{5&N!{5-!vu%O!vu5P!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vu7P!vu5Q!vuEQ!vu+P!vu7P!vu5Q!vu4P!vu5!%BB3!vD3Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vD7Q!vD5R!vDER!vD+Q!vD7Q!vD5R!vD4Q!vD5R!vD1!z9&R!z9/!vK$S!vK5T!vK7T!vK5U!vK7T!vK5U!vK7T!vK5U!vKEU!vK+T!vK7T!vK5U!vK4T!vK5!%671!ur3U!ur5V!ur7U!ur5V!ur7U!ur5V!urEV!ur+U!ur7U!ur5V!ur4U!ur5V!ur/!y=&V!y=/!uy$W!uy5X!uy7X!uy5Y!uy7X!uy5Y!uyEY!uy+X!uy7X!uy5Y!uy4X!uy5!%&$/!uH3Y!uH5Z!uH7Y!uH5Z!uHEZ!uH+Y!uH7Y!uH5Z!uH4Y!uH5Z!uH,!xA&Z!xA/!uO$[!uO5\!uO7\!uO5]!uOE]!uO+\!uO7\!uO5]!uO4\!uO5!$uj,!tv3]!tv5^!tvE^!tv+]!tv7]!tv5^!tv4]!tv5^!tv'!wE&^!wE/!t}$_!t}5`!t}Ea!t}+`!t}7`!t}5a!t}4`!t}5!$iM'!tLAb!tL+a!tL7a!tL5b!tL4a!tL5!sK$!vI+b!vI$!tS=d!tS+c!tS7d!tS5e!tS4d!tS5!$\|%!su3e!su5f!su4e!su5!sK%!uH%f!xk/!s|$g!s|5h!s|4h!s|5!$P\%4!s8,j!t2&jO1!t#$g01IcS2BQ10!s%$!'B#%f0O2S2CQ18f0!'Cz,BO1O1S2DO1S2EO2O2S2Fi201bpB0120S2G!&n[-p+02!#]4$!t-%2G!%];-p+02!#Xa%8!&o?4p+02GO4O2Q19Q1=Q1:g01JDS2HQ2HQ1;!s+$<!'>~'2IO1S2JO2S2KO!'Dc+!t>3H!sx$!sI%5!uc+!&C}-p+02IO4S2LO2Q16Q2L!&Z;-!sD+M!#3X'6Q2M!&/^-!sI+N!sg&N!uS9IO4!#99/6!w,$<O!%Mi/p+02JO4S2O!ss&O!sL$>O1S2PO!'2e$JiS2Q!xw&!%'I,p+02KO4S2R!x-,2D!vK%SO1S2TO3Q!s_+!sL0S!sL%UO1S2V!sL<U!sL%WO1S2X!zI,!sI/W!sI%YO1S2Z!#7-/!w=%j!t|0LO4S2[!u_&[!uB3L!vN%!sd-l!sF0MO4S2\!sd&\!t&3M!sd4n!sF0NO4S2]!sd&]!sd3N!sd4p!sF0OO4S2^!sd&^!sd3O!sd4r!sF0PO4S2_!sd&_!sd3P!sd4v!sF0QO4S2`!sd&`Q1:!|$,S2a!sa2!#w#/2RO4S2bO!|=$2b!|w+Q!|r%!s%+!ss'c!s,%dO1S2eO1S2fO2S2g!t12!#l}/2SO4S2h!t1&hQ!sT4!#Z2/2TO4S2i!sT&i!t_,1AO1S2jO2S2k!sg1!#Rd02UO4S2l!sg&l!t=4!#L#02VO4S2m!vY&m!zv-Y!u`%nO1S2o!si2!#FS/2WO4S2p!t?&p!'Pu%!sT-!#Af/2XO4S2q!sT&q!sT5!#=u/2YO4S2r!tm&r!'T$22n!'MU,2s!sp%JQ1KQ1Lg01KCS2tQ13O1!#;V12Z!#6T$!~7$BQ!sK+!s-&1!#5m+g01LTQ13!#8Z$u!tW&uQ1C!u,0g01Mc!sM+v!uT&v!uT&O2i211epB012!tY4[!#@O&!uv&!#;$/2\O4S2w!sv&wQ!#9g$!sT-!#;1/2]O4S2x!ts&x!vL$?O1S2y!t{3No!s^0^O4S2z!t4&zQ!yw2g01P<!sV0_O4S2{!sV&{!|C-!{~$|O2S2}O!#7@$QIQ!#?z82`O4S2~!#?}$2_O1fkO5!x++!wZ,~O2!x<%RYS30Q3!#=9$0O2!s'$S31!sh,O2O3g01S9!t,$g01TFS32Q10p+02c!#=q%!#=g'!'Z%$33i221z!wb$2S34g01TdS3!tX7!u51aO4S36O2S37Q1LQ!tV+`O1O2S38!#8\&g01UKS39Q37O1S3:Q39Q38O1S3;O3S3<g01UkS3=!t<$!#A$$KO1Q39!se%O1!s?$Kg01VP!#9V%39f1!sI$f0!#oJ$JQ1Kf1f0!uu$Vm!s1$2O3i231y!uP$3i241x!s1$4S3>Q37Q3:g01WPS3?!sy$:O2Q38Q3;Q!s7&;O2O<f0O4S3@Q3<Q!v1/1NQ1O!u{%!uc$AQ!'Wb$!tl&Q3AO1S3BQ1CO3S3CQ!uT?3>Q3AQ3B!tF'BO2Q1WQ1C!s7&1CO2S3DO<!~m'3EQ3CQ!whFcO4O2S3F!~F%!tk,FO1S3G!|+$@O1S3HO3S3I!tsDFQ3G!ts'GO2S3JQ1VQ3H!s:'HO2S3KO<f8O4S3LQ3Ig01WjS3M!vQ$!#Bf3d!tm%NO1S3O!~-&39Q3N!vr%PQ!s_&!w2'd!s>%QO1S3R!sV-Q!s>%SQ!t7,!#BD0f!t7%TO1S3U!s_-T!s_%V!s_&!vd:g!sd%WO1S3X!sd-W!sd%Y!sd&!{f+g!s>%ZO1S3[!sV-Z!s>%\g01XOS3]Q1=Q2fO2S3^Q18Q17Q1=O2S3_!#51&f!#3f$17Q2gO2pB1000!s+%S3`!sK&!sY%ag01Y7S3bg01YSS3c!t&%f1O3pB0000i252Ha!{e$5S3dQ3aQ3b!t6'!t'/!sF$eQ!tl&jO2S3fQ!ta,j!ta,k!ta3g!s|&!tL&j!tL,!tF'h!tF1k!tF3i!tF&!{X%j!tF,1C!tF+1D!tF3k!tF01C!tF5l!tF0!sh0!sF$m!uf'|O2S3n!uf-|!uf,}O2S3o!tI1p!ui1|!tI5q!ui1}!tI3r!tI'JO2S3s!tI-J!tI,K!ui3t!tF1J!tF5u!tF1K!tF3v!#7?$Z7S3wg01ZWS3xO1g01[CS3yQ!s3'cS3zQ10f!zx${g01\AS3|!~q$g01\_S3}g01]CS3~!s;']nS40g01^MS41Q41g01^mS42g01_MS43Q!sQ&Q40Q!sG$Q!sB$`1S44!sB;US45!u#%a@S46!~A$7O2S47g01acS48g01bJS49!sA$<O2S4:O4g01bmS4;O7S4<Q!t,9Q!t$$Q4:g01cMS4=g01d4S4>!s<$!t9%=O2S4?Q1M!#RZ$3O4Q4;O7O7S4@g01dWS4AQ41O1Q4@O8g01e9!t9,2O2S4Bg01e[f0f2Q3?g01fMS4Cg01fmS4DO2Q1JQ!s6$gMf0f2O2Q4DO3dg01h!uH%7f!tE$S4Ei264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y-$9S4FQ10Q3!#BM+!xH$4GQ18f!'p-&S4H!yB-9S4If0p+036p+030O2i2:7__arith!t2$:i2;7__sat33!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%40!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E5cstr!tv%Ei2F!s5$!sD%Fi2G!s5$!sd%Gi2H!s5$!t+%Hi2I4cstr!s4$Ii2J9vw_h_len!sG%Ji2K3SL!s3%Ki2L3H!s3&L!w4+!#='$2Q18!#Bo%!w7$eQ1X!#Ao%p+02UO6g01hXS4J!s?,O1eQ32!xz$!#VF6aO4O2S4KQ34Q!#@<%!#>c$LQ3IQ3OQ3PQ3RQ3SQ3UQ3VQ3XQ3YQ3[Q3\Q3^Q3`Q3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3pQ3qQ3rQ3sQ3tQ3uQ3v!yc$wQ3xO1Q!#3<%Q3{Q!#3$%Q3}!}$9<Q!|>'!sH;!}aAQ4=Q!}W&!}L$2IO1O3S4L!}O&Q!}E/O8Q4BQ4E!wQ$!z+%!yy%8!{z'MQ10!#G<%1!#[]+!|+$!{u$NQ18f2!|++O!#72-!|2'Pf0Q39!#?e734O4O2O1S4Qf=f\O!z;%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$!uH%F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$!z?,Q4!#^W%4K!z;,Y!z;-QO6Q4J!s:,!z6-[!#It34R!z-~!z-;!s%'g01iaS4SQ3xg01jAS4Tg01jmS4U!sD%kVS4V!sR$UO2S4WQ!s?$Q!s:&TO2S4X!s4'QO2S4YO3O3g01l?S4ZO2Q!t&$Q4T!s_1SO2S4[!s:1RO2!s71PQ1!#El$4\Q!s~%S4]O3S4^Q4ZO2S4_!|F'O3S4`O3Q!#<c+lkS4a!sr$!s+-!#<u$3O2S4bf4g01mIS4c!|1$O4f4!sL0!~i$df4Q!sG+S4eO4f1!sL0!{2$f!sL/O4!}pD3!s=P!}|@7Q48Q!#=G%?O2S4g!}t+!s^@g!s^$:!#<r'!tLY:!tL-!#gm$!+-?'4hO1S4iO2S4j!taIj!ss,4hO2S4k!s^&S4l!tq%!#5E^kQ4=Q!#528S4m!#55Bi2M4__x2!s4$Mi2N4__x3!s4$Ni2O4__x4!s4$OQ!|k-!#[H%4NQ16f2f0O2S4n!#5o&f!zG$Q16f3!#>}$!#^\%8f!#jt%!#5y&S4p!#5|-!s+$M!s+$N!s+$Of0!#jS134O4S4q!#kR1!s<%rQ4Q!#441!s?%sfZf\O!ur%!#6U~!#6U>R!#6U%R!#6U+Z!#6U,M!#6U%Z!#6U4]!#6U4t!#6U~!#6UA!#5L3XQ4^O3Q4ZO2!#4b+!#>+'!#4X/!#3O$f4Q!#3u/!#3k$b!#3fu<!~CM2cO2S4u!#3<au!sw$!~t,!~<1!}CE!};%!}3%!}'<2C!|r%2!#?U$v!}'&2!}'$!|z&!|gF4qQ4sQ4QQ4r!|-~!|-Kt!|-&t!|-,\!|--I!|-&\!|-5_!|-5w!|-~!|-TW!|7-!s/%[!#>1%!|D'!sX,]!#><%x!#><-y!|]5!|W&!|m2df2Q!#>2/b!#=J~!#=JA2HQ1>!#@q$z!#;lHz!sc$!}9i:!tAI!~_%!#<|&!}cw!#JE$3O2S4{!#;X$!}k$|!#;r$4n!~%%!vE$}!}pLr!}p'q!}p~!}pK!#q2%4w!}p,^!}p-E!}p&^!}p3p+02b!}_~!}_84FQ!#WU&5p+02oO!#U2$!v[~!v[>!uy$!#UE'b!v_,`!v_-A!v_&`p!#U@9H!#U@6~!vx~!vx9MQ!#RC1H!#RC6f?f[!#R@~!#R@E~!zo&~!w6,a!w6-=!w6&a!w65c!#9a35!~I'!#v3&!#xh$S5!#_7$2S52!#Yf~!#Yfi!#6fV!#d$$!$3S$O2S53!#6vT!si$2PO2!#8A,!#6|&!#CX\!#[A01A!#eg054!#7}B!#7b&!$6%'f0!#L;$!tz&!#7_$!#d@%!x]'5!#7[-f!yA334O4fY!#3q~!#3qCQ5!u<$8Q5!zb'eQ1b!{]-9O6g01mgS56!s?,!{b-!&Ml/!{e+7O1!{g3}O2O2!{d'8Q57Q4CQ4C!#yU%1d!#5K$1Q1e!#}3&!tq'1ef1!+YH'!s2$!st&S59i2P2E!#;U$P!$eM+!ss$a!$n]$4D!#K?$!#{=&3F!#vt/b!ze%:!#{/+GQ39Q5:O1S5;O3S5<!#{#IJQ5:Q5!#~E&5!#~E$2O4S5=Q5!#~E9c!tL%>!#~E15>O1S5?!#~E$5@!tOC5>Q5?!tF'?O!#~E'!#~:%[O4S5AQ5@!#~:FeO4O2S5B!#~:15BO1S5CQ3HO3S5D!t`DBQ5!$#n&5CO2!#~/&KO<f:O4S5EQ5D!#}>2e!v'%FO1S5G!xj&39Q5F!s>%H!#5dH!#5X-!#5p-!#5d,!#5a2!#GC%!#5f'!#Fb\53!#5?G53!#hY3dO1O3S5I!#5J,!#4<8!{~-!#6d&!|#$!$CF%!|$%f!#mX$!#3Zd!#3NK!|x'!}\&!s3$!t[&eS5J!~W$P!}V6g01o0S5K!}[$!|8%!zj%!y9%5GQ!xg~!xgm47!#;$H7Q4=Q!xTQ7O2Q3o!xB~!xB?!w_$!xB'5K!xB/L!xB%n0112000020101p+026O!#u`$!xW'!#9@%5O6g01oPS5M!s?,!#9@,h!#9=4N!#T_~!#T_9!#TV0g020Y!s-%1B!s-&c!},'4\O3Q4Y!#T^%S5O!sc&!s/8!#Th+5P!#U<%!#BiKg022AS5Q!z\V:g022eS5R!#B6&TO2S5S!zl'!szYQ!su,VO2S5T!sulXO2S5U!#D\J!s^,!wF$V!#T_,!#ih1!#CbD!$Pv&f!vB$3!s60V!s62!$Q$'f!tI$!$Pj&!$%70f!{:334O4S5WfX!#Cx~!#CxEN!#Cx%N!#LW+g!}^-1!#LW%g!}Y5j!}Y5X!#_:~!#_:<!}\&x!s/7y!|m2!#^[?!s<&2!#hC+!#^k,O4!s41!#MHZ!#h?NHQ4i!#A#$Y!#Ln4!tF:!},W5YQ5RQ!~ha!sj&T!sjf!~RI!sS&!~G>S5Z!#`/H!y_&!#Ki$4}O2!~@,2!~`22!~`22!~`/2!~`0!$'k5!#`:$f0Q5W!|P2!~o%[fWfXO!$4`$!~q~!~q@X!~q&X!~q,i!~q,1m!~q&i!~q5l!~q5\!~q~!~q7p-!#k,4_!s/7`!~wV3!~w,3!~w03!sO;b!sO1!#3>~!#3>02HQ4hO1!#3C$]!#3CK!$AQ:23L!s?7f5O6!}[B]Q48Q!#4m65Z!$5nD!#j]-i2Q4__p!#^s$QS5^!xY1vQ15f4Q4|!}s/3!}s23!}s23!}s/3Q!$gA04{Q18f3!{l&!~&2!#kD<QS5_f0!|['[O2S5`Q5[!~P$l!#[83V!~O$!uk%!~O~!~O@\!~O&\!~O,k!~O-i!~O&k!~O5n!~O5a!#>B~!#>B65^Q!w7$!w+,n!w+4U!w+~!w+Ka!w+&a!w+,m!w+-e!w+&m!w+5p!w+5b!w+~!w+Jp!w+4T!w+~!w+K!$m[%5!#p7,o!w+-a!w+&o!w+5r!w+5c!w+~!w+Jr!w+4S!w+~!w+K!$J^$Q5!$J\,q!w+-]!w+&qp!#gI6t!w/5dO1Q58Q5d!#g-0sp!#g-259i2R3E16pB112R!#fd+!sQ$!#fd0!#\W%R!sI7!#\R&!#W^$R!#W^31Z!#W^+s!uP-YO6Q5M!s:,!uP-v!uM5eQ58!yVm!#]jE!#r9o!#?WH!#Sy$a!#qWs!#^V,!#qDI!$4b%Q!$yb+!#q8'}!#=X/!#T>%v!|i4R!#T;~!#T;Ee!|e&e!#_?&Q1u!z;-U!z;&u!z;5x!z;5f!$T6~!$T6l!#wkj2e!#wk/!#[7MS5g!yX-8f0!$}D&!$\r15hf!w03!yL$Q!yL~!yLG!$ki%5f!#73+w!yL-!$ST&w!yL5z!yL5i!#;9~!#;97gQ!vw%z!vw4P!vw~!vwG!%+-%5i!vw,y!vw-!$Gv&y!#;+7|!vz5j!#;+%j!#;+0{!#;+7S3E2!z8%Sf!%jI/!#;+8S!sI7!#;+0S!#;+4J!#;++{!uP-I!#3o%{!uP5~!uM5kQ!$-?~!$-?j54!#Q0+!$'fG51Q!$'94~!zc4O!zc~!zcGk!zc&k!$'9+}!x9-EO6Q56!s:,!x9,!%3w1!x9$l!~\~!~\@!t[1!vw$N!vw~!vwG!%6{%5l!~\+20!vw-!$;y%!s:+!vw-3!vw5m!#<{~!#<{~!#<{J!#D8'o!#D87@!#CJRoO!#pS7!vz1!y>$M!y>~!y>Gm!y>&m!y>,2!y&&f|!y;&2!y;55!y;5n!$F$~!$F$=!t[2!vt$L!vt~!vtGn!vt&n!vt,4!vt'x!vt&4!vt57!vt5o!vt~!vtA7!vt4K!vt~!vtGo!vt&o!vt,6!vt't!vt&6!vt/!vU~!vU;1Ip+033!#yv$l!vO~!vOF!tZ$!v'$!$-u$!s5'!v]+4J!sJ-!zE,9!zE5p!#8P~!#8P~!#8PSs!#8Phs!#8P99!|d4J!|d~!|dG!%ML%5p!|d,8!|d'p!|d&8!y;,g0240Q1KQ37Q1KQ1JQ1Kf0Q1VO3i2T1n!v,$Tf6Q38f0O6!sG%Q38g024LO3S5qeQ5qeg025YQ36!%F0+flf5O4Q2BQ31g0279!%FK,3!zZ+>!zZ5rQ!$PQ~!$PQ~!#V%L!zZ%E!zZ7!#J-H2F!#J-4!vk1!zK$G!zK~!zKGr!zK&r!#J-'2=!y6'h!#J'$!s7+!#4`,@!y+5s!y+~!y+~!y+M!#4`'y!y+]!#4`-!%TO$!y;5@!y;4F!y;~!y;Gs!y;&s!y;,?!y;'g!y;&?!#4`/8B!#46%!$M{-`!$#E$tQ1WO3S5u!#W&%39Q5tO1S5vQ1CO3!$OFCtQ5v!$OF&vO!$Q$-!z=~!z=85P!z8O!$?7J1C!yv+S5w!yw,w!ywHJ!$>Y$!vh$!s3%1!s3$!y|2!$dB%!wa&33O1O2O1fA!z$~!z$<O4Q5ueQ5ueOQi2U2HL!s>$Ui2V:vw_alloc_!#;-$Vi2W:vw_sched3!$Zr$Wi2X8vw_nbits!s8$Xi2Y7vw_!s7+Yi2Z4vw_h!s4$Zi2[8!%@X&!s8$[i2\7vw_liv!%`@$\i2]6vw_rng!s6$]i2^9vw_digest!s9$^i2_>vw_out_writt!sr&_i2`<!s>&byte!tP%`i2a=!uC+bas!t6%ai2b9vw_n_fail!s9$bi2c!uE$_chk!s8$ci2d:vw_last_rc!s:$di2e!s_%skip!s9$ei2f;!s9$liberr!s;$fi2g7!s;$o!ss%gi2h8vw_step!ti%hi2i9vw_budge!uR%ii2j;!sK&_ma!%\3$ji2k:vw_repea!vw&ki2l6vw_cu!t=%li2m:vw_cfg!v{+mi2n;vw_pro!s;,ni2o!s_$f!w#%oi2p7!sK&!s7$pfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4!-=_'Kn300010!s#$1K112p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W!z@$q3E!$32%qi2r3E!}6&r!%_i$n2!tM,2!s/&i2s1H!sK$si2t3E27!s3$t!sX=!sS'u3E26!s3$u!sSEv3E25!s3$v!sSEw3E2!%5]$w!sS+1!sS;x3E2!%6@$x!sSEy3E2!}Q%y!sSEz3E2!$6c$z!sSC!s+$S!syE{3E1!wf%{!sSE|3E1!x-%|!sSE}3E1!x%%}!t{HR!syE~3E1!wz%~!sSD303E1!wz$30!sSE13E1!wz$31!sSE23E1!wz$32!sSE33E1!wz$33!sSE43E1!s3$34!vRHP!syE52E!wy$35!sRE62E!wx$36!sRE72E!|z$37!sRE82E!w}$38!sRE92E!w|%9!sRE:2E!w{%:!sRE;2E!wz%;!sRE<2E!wy%<!sR=i3=2SL!sL$=i3>2AR!s2$>i3?2C!s>%?i3@2P!s2%@i3A2C!sJ%Ai3B2P!s2%Bi3C1W!s1$Ci3D1!s<%Di3E1c!s1$Ei3F1d!s1$Fi3G3CFG!s3$Gi3H3PAY!s3$Ho").
Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:230 *)
  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:284, r2 UBSan frame 1312 *)
  Lemma presP_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1312) W ->
    presP F (winF F) m m'.
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winF, P_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:340, r2 UBSan spriv *)
  Lemma spriv_band : forall F s sv m, spriv F s sv m -> PCONSTS_any F m.
  Proof. intros F s sv m (_ & _ & _ & B & _). exists (ps_af s), (ps_rep s). exact B. Qed.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:362, r2 UBSan bands: the spine-private cells are [SPF, SPF+504) and [SPF+1152, SPF+1312) *)
  Lemma spriv_frame : forall F s sv m m' W,
    spriv F s sv m -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (ac_sp F) 504 -> disjoint_from W (ac_sp F + 1152) 160 ->
    spriv F s sv m'.
  Proof.
    intros F s sv m m' W ((scr & S1) & (sc2 & S2) & (sc3 & S3) & (C1 & C2 & C3) & (line & S4) & (loc & S5) & S6) MU WM D1 D2.
    unfold spriv, PCONSTS. unfold P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc2. eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists sc3. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - split; [| split].
      + eapply rw_cells_transport; [exact C1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
      + eapply rw_cells_transport; [exact C2| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
      + eapply rw_cells_transport; [exact C3| exact MU| exact WM|]. rewrite const_cellsB_size. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| cbn; lia| cbn; lia].
    - exists loc. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| cbn; lia| cbn; lia].
    - eapply rw_cells_transport; [exact S6| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| cbn; lia| cbn; lia].
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_loop.v:51, r2 UBSan frame 1312 *)
  Lemma minv_machine : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F /\ AddrU.img_hi + 65536 <= ac_sp F /\ ac_sp F + 1312 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
    /\ blk_addr (ac_buf F) < ac_cfg F /\ ac_cfg F <= ac_pay F.
  Proof.
    intros F K d st m c LA LBL (AOK & C1 & C2 & C3 & C4 & FB1 & FB2 & KR & KS) (DP & DCF & DR & DT & DSM) V REL WF CH HP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    rewrite <- DP, <- DCF in *.
    split.
    - eapply (vm_rel_wf (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      exact (proj1 (VAT_lengths _ _ _ V)).
    - unfold zlength in *. repeat split; lia.
  Qed.

  (** 11-15 D17b/DP/Sp/P_fr_loop.v:166 (the UBSan fetch precondition and the stack separation of the 11-15 UBSan tr_L0) *)
  Lemma l0_pre : forall F K (d : DS) st m c LA LBL,
    spctx_ok F K -> dconst K d ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegs m (mv_prog c) (to_bytes (d_prog d)) /\ fetch_pre_r2 (ac_sp F + 504) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F /\ mv_budget c <= mv_step_max c.
  Proof.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_budget _ WF) as BUD.
    unfold P_V_OFF in *. split; [| split; [| split]].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
    - rewrite E10, E11. lia.
  Qed.

  Ltac open_minv MI :=
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).

  (** the side goals [minv_reframe_r2] leaves, by shape (11-15 P_fr_loop.v reframe_sides) *)
  Ltac reframe_sides :=
    lazymatch goal with
    | |- pactx_ok _ => assumption
    | |- arena_blocks_of _ _ => eapply arena_chain_blocks_of; eassumption
    | |- Forall _ _ => unfold lh_fp; repeat constructor; cbn; lia
    | |- PCONSTS_any _ _ => idtac
    | |- vm_rel _ _ _ _ _ => idtac
    | |- vm_wf _ => idtac
    | |- _ <= _ => unfold zlength in *; lia
    | |- _ => idtac
    end.

  (* ------------------------------------------------------------------ *)
  (** ** frag_L0x: the budget is spent *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_L0x_proof : frag_L0x_stmtP librep hp.
  Proof.
    unfold frag_L0x_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc SP MI DC EXH.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    unfold lregsP, wz, P_V_OFF in *.
    eapply (tr_LX _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c m FR fc); [lia| lia| exact V| exact WFC| exact MEMI| rewrite E10, E11; exact EXH|].
    apply evt_done. rewrite E10, E11. reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_L0: a live iteration's head *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_L0_proof : frag_L0_stmtP librep hp.
  Proof.
    unfold frag_L0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc SP MI SPR DC LIVE VR.
    open_minv MI.
    pose proof (minv_machine F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_pre F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO & BUD).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    pose proof (frame_hdr_fun_hdrZ (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    pose proof (frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as (HB1 & HB2 & HB3).
    unfold l0_d, hdr_d.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    assert (HR : hdr_raw_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = raw) by (unfold hdr_raw_r2; rewrite HF; try rewrite EH; reflexivity).
    assert (HPC : hdr_pc_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = pc') by (unfold hdr_pc_r2; rewrite HF; try rewrite EH; reflexivity).
    assert (HFE : hdr_fe_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = fe') by (unfold hdr_fe_r2; rewrite HF; try rewrite EH; reflexivity).
    rewrite HR in HB1. rewrite HPC, HFE in HB2. rewrite HFE in HB3.
    cbv beta iota zeta.
    unfold lregsP, wz, P_V_OFF in *.
    assert (HRc : hdr_raw_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (rewrite E2, E3; exact HR).
    eapply (tr_LH dsl_frame_hdr_spec_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| lia| exact V| exact PB| exact MEMI| exact PRE| exact ST| lia| exact PLO| rewrite E10, E11; lia| |].
    (* the two exits share the closing below; [pcx] is the exit's cut point *)
    all: intros m' y12 y13 ERAW V' PB' ST' MU WM MI'.
    all: apply evt_done; exists y12, y13, x14, x15, x16, x17, m'.
    all: rewrite HRc in ERAW; try rewrite HRc.
    all: split; [rewrite E11; first [ rewrite ERAW; reflexivity | rewrite (proj2 (Z.eqb_neq raw 255) ERAW); reflexivity ]|].
    all: split; [exact HB1|].
    all: split; [| split].
    (* MemInvP at the new memory *)
    1, 4: eapply (minv_reframe_r2 (lr_frame _ _ _ _ _ _ _ AMP) (lr_vm _ _ _ _ _ _ _ AMP) F d _ st m m' _ c (l0_vmc c (to_bytes (d_prog d))) LA LBL errv);
            try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                      | exact ERR| exact UP| exact UR| exact AUX| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
    all: try reframe_sides.
    (* spriv / presP / the three remaining reframe goals, in order *)
    all: lazymatch goal with
         | |- PCONSTS_any _ _ =>
             eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold lh_fp; cbn; lia| unfold lh_fp; cbn; lia]
         | |- vm_rel _ _ _ _ _ =>
             unfold l0_vmc, hdr_post_vmc_r2; rewrite E2, E3, HPC, HFE; vm_rel_from REL
         | |- vm_wf _ =>
             unfold l0_vmc, hdr_post_vmc_r2; destruct WF; constructor; dvcbn; try assumption; try lia; (dvcbn_in vw_cur; lia)
         | |- spriv _ _ _ _ =>
             eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold lh_fp; cbn; lia| unfold lh_fp; cbn; lia]
         | |- presP _ _ _ _ =>
             eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold lh_fp; repeat constructor; cbn; lia]
         end.
  Qed.

  (** the segment: both fragment statements of U_S03_L *)
  Lemma U_S03_L_proof : frag_L0x_stmtP librep hp /\ frag_L0_stmtP librep hp.
  Proof. split; [exact frag_L0x_proof| exact frag_L0_proof]. Qed.
End SegL.
(* Print Assumptions U_S03_L_proof: in the separate check file Chk_U_S03_L.v (kernel primitives only). *)
