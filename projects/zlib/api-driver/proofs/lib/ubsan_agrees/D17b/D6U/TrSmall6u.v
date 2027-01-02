                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_TrSmall6u () := KReplay.lz_vm "#%nmC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tMD!ub>1Z!u[/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!skZ7BitsLib3BRH!w&83and00C56Stdlib6ZArith6BinInt1Z2le!v:@1!s`<3add!u'Z8DSLayout8dsl_SIZE!t4=pow!t4c=p_pending_buf!zH9or00!t6Z6MemRel;sub_franges!{T:x!{n49Datatypes6option00I!{vV6CatSim6msteps00C:!sjU4D17b3D6U6Segs6u8s6u_segs!}Wamkst!t]g7s6u_rom!|6b2BR!t\W8ZlibSpec6zmodel5Trees9bi_windup!xE<4bool!yq\9!#3%$Tac6reg_inC;!vh^9TrSmall6u3FXG9BW_CLOB6uK!u3A2!vOg9SendModel4BINV!syg<DeflateState;ds_bi_valid!t't9!t'%buf!#6F=t!tEt:ds!#4g&!|P`7TrApi6u6ubt_S8I!#8>>!#8x<6modulo!tXn1!srh7ubt_pb!ssi8ubt_win1!#:xcp!~x$ow!teh9ubt_strm!tfd6p!sn$!tdq8!#7;a6BR_out!uRc;dsl_scalars!src:dsl_arrays!#5UgTreeM!s0$tree_len!tqd9dsl!~~$A!#@G`9!s7$!wG^!sn&6mappedC!#E\7notK!#A1B2!y]b8BR_cells!u>a4cell!t{<3nat!#JP3!sE21!tOa5!u;%!z5f6ZIface7arr_ge!#:@t>!#:@+_buf!#@+m8cell2_hiC4!#:-%9micromega9SatDivModCZ_mod_nonneg!s,&!#:_;>pow_pos!sN&I!#O[<!#;K<:pow!sf&K!#R0:1!#D;;:comparison!t2>7!sL%e!#Bu<list01I!v85:ZM!s1';!s|%!wL$!#K==!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#4H<!v>%!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#KQA1!sxA=!sx0C!zt<4find!xSF!w6F3!#R|_3rdn!#;]C1!#aN:?!s<26BvBase=bytes_le_to_Z!#YP<div!x{I1!#=i78eq_ind_r!#5_73and!#\'=7div_pos!#3~?!se=Bdiv_lt_upper_b!yP%!wqC5!v%=mul!yD+!sC&:!s,%_dec;Z_lt_le_dec!#4,16Specif7sum!#U?$I!#<Qr=d!s3%_state!#ZyX!#T;=upd4!#?Prs!#?Ph!sy&5wrap8!x&<4land!#Qk<shiftr!t]n6wrap16!{y86!{y%!#D+Y:Bits!w\$2=!#\G'_eq2!#A9Bdiv!#A90!}H,5Lists7ListDef6Forall02I!#EvY!#\}$8sidecond!#da\!so'c_denot!#^]c3mkEC!#Hb;app!#B'A2!tPd2F!#`sd3F0'K!waj1K!#sT?5Instr;branch_!sX$2!tIZ!#o-,4expr0;!sok!t`l1!vtk5!vtT3!sXT5!ulk!tIU1!tIk8!sok=!x$k3!soa6region!|eV4!v%k<!#wO?3!vGk6C!t~d2ed!#XP`<cell_read_at!#=s<of_n!sF>9mod_small!#<05;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#H-8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eap!#uD<3na!#T18!#W?:2!#KHC5Psatz06!sOK2!tLN1!#KE?3!#EJ=xor!#Jl<ltb!#PkE7!#\o75False00!y%85proj2!{v=ltb_ge!sFAlt!tjF6!#Nw<add_0_r!#3'd6szwrap!#Dp]AuxA!sk%64_32!~I'!$0~>;bv_unsign!#4Q[!#C5+9symex_ret!#H?B1!#GN`9scs!#GOi=!t`%_o!#5C$!suc7pins_ok!#_|<prod00I!#;Ji0K!t7A1!#:[ev!v5e8vb_goa!#nH[!sp-f!spk7rg!sp$I!#A>g!#O`a7flat_ok!#Nr<s!#SN[!tx'sok!t0@fst!#_@J>Riscv!sE+8store_ok!w[d>!#3I$!sv'!#8a2Peano2l!#nP54Znat5Nat2Z6inj_le!#=PA7!#@r%!#8l<to!#B+?3sub!{5e!zC&!{5e;!vX&ound!#s~m2bC!#Go`9sym!#`:%1!|ybsentry00K!smh!t\b!uN-!~Zb3run!xme!uK$!t_%!~A<6length!$4_=N00!#>o@5bv_eq!#5Caregs!#34\!x6+_reg!#8Vechang!#A5e7sr_pi!$-F[!uM&5sr_i!#89binv!v~d4s_pc!sia9mem!#C-_!v2+_log!#s`V7CatExec6wbytes!#s@RZ_to_le_!sc%!u:Y!#C:-zw_u!smZ!$1K&=BR_st!$@V^!$C~@se!t'+!#sID4!uCb8!uC&b!u>t?!u>-_buf!twb<!tw%!$F3%!t{s:se!t&+!tva>!tv+!$I0x<!tx&!t+%!{0hbi_used!$2]9x!#L1[!t5'7BR_eqst!smb:upd4_congrC3!#;h$7tactics<f_equal_help!#vYm3ar!#wPn4parr!#wN;sym!#Dem:w8_land255!s|n7w8_hi16!#=Ac:!$UT$_!#I9\!#z;:1!tjd6NoVals!wo,7!#Kx%?Relation!#e|+flexivity!sTEBPreOrder_R!s]&!#^W<;le_preorder!#V_;!$<k-2!vdr0!$Mfg5BRi6uC<!z>l6WalkIB5IREGS!$OYhTI!$[{%!#AXZ!$JJ%field!$Ndhl!s1$!uUh7dvals6u!$/xrlen!xEu2iC!}sd7NoRead!$MHaB!x<%_write_!s3$!#Wt'!#e#$4List9nth_error!t=aF!x`%_others_disjoin!$V=cA!yc,_within!tua8list_up!$p4c@!v}0g!#k:[!$ow+!u\&avoids!#Kn^D!#TP$_!#K?f!$rt0va!$Rah!$fG3statu!t%uC!$Ri0_size!t3t!$Sv-!#5JY!t-@7!y|$ap!w?xgzhea!#IYt:!t%$index!u,xmetho!u,u=ds_last_flush!u0xw!zCy!t%%bit!}Vyw_mask!|Ix!$kX$!v4%!#4Ra6p_p!#w#\!sm/!{{x8ds_ins_!you<ds_hash!yry!t++!yux!t++!yxx=!v8+hif!$eBxblock_star!t-u?ds_match_!#=j$!v>xprev!t4%!t,tB!u6+availabl!z]u;ds_str!wGy>!u7+!t-y<ds_looka!#3xw>!xL'!yTzC!v<$x_chain!t3{A!t3&lazy!zez8ds_level!z[{ategy!}sxgood!v4z=ds_nice!t,~l!yU%ode!t,xd!t,}!#8H$!t-};ds_heap_len!t'}max!v8xlit_buf!#?uw!|a$ym_nex!%7Exsym_en!#M'xopt!x@x=!#SK%ic!t,x:!#;M&e!#J~xinse!#<Lu=ds_high_water!t,t7ds_s!#trd@!%4A$!#\9,!tws?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=!#9#$!u6{!t,/d!#@Vxbl_coun!#]xxhe!{^v8ds_depth!#g[`Acell!}V'othe!#jJa@!s7$_out_w!#es^!su&=!%=:$!sr'!#g`VStoreOk<!si%_grows!%#G;tra!$9Wb6s!%:Z$!$FV;eq!$1Et;set!}6'K!{&t!t#$id01C!t%yfc!#9]a!$5>%fc!$K}=9i!%<8&!u<g!%GG+5tsiz!#~j<8eqb_sp!%'P3!#~g+7reflect!$HG[!$W\39!$cCJ5!sOK7!{z^Aux=lxor_m1_mod64!$d`M3!toK4!$<;=3Pol01".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section WalkFB.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HBR0 : BR6u F mem0 S p PBL mem ds.
(* [comment removed for export] *)
Hypothesis Hbinv : BINV PBL ds.
(* [comment removed for export] *)
Hypothesis Hroom : ds_pending (tr_flush_bits ds) <= PBL.
(* [comment removed for export] *)
Hypothesis HUB : UBT S p.

(* [comment removed for export] *)
Definition bC : cfg := CFG [] [] [EVar 1%nat] [] [].
Definition VB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs bC fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Local Ltac br_finish Hms P1 Hfr :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact HB|] | fr_weak Hfr]
      end
  end.

(* [comment removed for export] *)
Lemma cell2_hi : forall segs m a v,
  cell segs m a 2 v -> 0 <= v < 65536 -> 0 <= a -> a + 2 <= 2 ^ 64 ->
  exists bs, rdn segs m (zw (a + 1)) 1 = Some bs /\ bytes_le_to_Z bs = v / 256.
Proof.
  intros segs m a v Hc Hv Ha Ha2. unfold cell in Hc.
  pose proof (rdn_skipn segs m 2 (zw a) _ 1 Hc ltac:(lia)) as H1. cbn [skipn Z_to_le_bytes Nat.sub] in H1.
  replace (a + 1) with (a + Z.of_nat 1) by lia. rewrite zw_add_nat.
  exists [Z_to_bv 8 (Z.shiftr v 8)]. split; [exact H1|]. rewrite bytes_le_single, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8%N) with 256.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. rewrite Z.mod_small; [reflexivity|].
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

(* [comment removed for export] *)
Lemma w8_land255 : forall b, wrap8 (Z.land b 255) = wrap8 b.
Proof. intros b. unfold wrap8. rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.

Lemma w8_hi16 : forall b, 0 <= b < 65536 -> wrap8 (Z.shiftr (wrap16 b) 8) = wrap8 (b / 256).
Proof.
  intros b Hb. rewrite wrap16_mod', (Z.mod_small b) by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma shr8_div : forall b, 0 <= b -> Z.shiftr b 8 = b / 256.
Proof. intros b Hb. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Theorem tr_flush_bits_run : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_bits) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BR6u F mem0 S p PBL m' (tr_flush_bits ds)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (cell2_hi _ _ _ _ C5936 ltac:(lia) ltac:(lia) ltac:(lia)) as Rhi.
  replace (S + 5936 + 1) with (S + 5937) in Rhi by lia.
  assert (Hlo : 0 <= bb mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hhi : 0 <= bb / 256 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold tr_flush_bits in *.
  destruct (Z.eq_dec bv 16) as [C1|C1].
  - pose proof Hroom as HR'. rewrite bi_flush_eq16 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
    (* [comment removed for export] *)
    run 80%nat [false; false; false; false; false; false; false; false; false]
        [RVal (EVar 36); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RFresh]
        [(10, EVar 32)] [S; PB; pend; bb; bv] [bb / 256].
    br_finish Hms P1 Hfr. st_eq.
    + f_equal; [f_equal; [lia | symmetry; apply w8_land255] | lia | symmetry; apply w8_hi16; lia].
    + lia.
    + reflexivity.
    + reflexivity.
  - destruct (Z_le_gt_dec 8 bv) as [C2|C2].
    + pose proof Hroom as HR'. rewrite bi_flush_eq8 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
      run 80%nat [false; false; true; false; false; false; false; false]
          [RVal (EVar 36); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RFresh]
          [(10, EVar 32)] [S; PB; pend; bb; bv] [bb / 256].
      br_finish Hms P1 Hfr. st_eq.
      * f_equal. lia.
      * reflexivity.
      * rewrite shr8_div by lia. apply Z.mod_small. lia.
      * rewrite szwrap32_small by lia. lia.
    + rewrite bi_flush_eq0 by lia. rewrite upd4_self.
      (* [comment removed for export] *)
      run 80%nat [false; false; true; true] [RVal (EVar 36)] [(10, EVar 32)] [S; 0; pend; bb; bv] NoVals.
      exists R, mem. split; [rewrite <- P1; exact Hms|]. split; [exact HBR0 | fr_weak Hfr].
Qed.

End WalkFB.

Theorem tr_flush_bits_run6u_ok : tr_flush_bits_run6u.
Proof.
  unfold tr_flush_bits_run6u, A6U_TR_FLUSH_BITS. intros F mem0 mem S p PBL ds ra regs HL Hret HB HI HR HU P10 P1.
  replace (zw AddrU.f__tr_flush_bits) with ((waddr! AddrU.f__tr_flush_bits) : word) by (apply bv_eq; reflexivity).
  exact (tr_flush_bits_run F mem0 mem S p PBL ds ra Hret HL HB HI HR HU regs P10 P1).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition BW_CLOB6u : list reg := [10; 11; 12; 13; 14; 15; 16]%bv.
Definition A6U_BI_WINDUP' : Z := AddrU.f_bi_windup.   (* [comment removed for export] *)

Definition bi_windup_run6u : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word),
    BRH F S p PBL -> sub_franges F (S + 5944) 4 -> ret_ok ra -> BR6u F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (bi_windup ds) <= PBL -> UBT S p ->
    getr regs 10 = zw S -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_BI_WINDUP') mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ BR6u F mem0 S p PBL m' (bi_windup ds)
      /\ (forall r : reg, reg_in r BW_CLOB6u = false -> getr R r = getr regs r).

Section WalkBW.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
(* 1.4 (      , as unit-d's plain step 5): bi_windup now stores bi_used (`sw a0,8(a1)` at        , S + 5944), a junk
   range of the layout that BRH's frame does not name; BitsLib.BR_st_bi_used keeps BR across it *)
Hypothesis Hbu : sub_franges F (S + 5944) 4.
Hypothesis HBR0 : BR6u F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (bi_windup ds) <= PBL.
Hypothesis HUB : UBT S p.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs bC fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac br_finish Hms P1 Hfr :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact HB|] | fr_weak Hfr]
      end
  end.

(* 1.4: the last store is bi_used (S + 5944); cross it with BR_st_bi_used, the rest with br_fwd *)
Local Ltac bw_finish Hms P1 Hfr :=
  try replace (S + 5936 + 8) with (S + 5944) in Hms by lia;
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ (wbytes ?M1 (zw (S + 5944)) (Z_to_le_bytes 4 ?v)) _) =>
      br_fwd HBR0 M1;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M1 ?s1 |- _ =>
          let H2 := fresh "HBR" in
          assert (H2 : BR _ _ _ _ _ _ _ _ _ (wbytes M1 (zw (S + 5944)) (Z_to_le_bytes 4 v)) s1)
            by (eapply BR_st_bi_used; eauto);
          exists R, (wbytes M1 (zw (S + 5944)) (Z_to_le_bytes 4 v)); split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact H2|] | fr_weak Hfr]
      end
  end.

Theorem bi_windup_run : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_bi_windup) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BR6u F mem0 S p PBL m' (bi_windup ds)
    /\ (forall r : reg, reg_in r BW_CLOB6u = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TrSmall6u ()) [] "#3hop%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004hS1AQ!t8$5KS1B!s~$!tK$CO1S1Dg005iS1Eg006ES1FQ15Q1DO2dO3O2g006hS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1B!tt$Q1EQ!sb&!s7%!sg&p,2raO3p,3HLbg007mp,1Fp,1Sp,1pp,3PBLO4g0090S1HQ1Hg009KS1Ig009gS1J!tH$2S1KQ!s:$:ES1Lp,1Sg00:bS1MO2S1Ng00;kS1OQ!uU&!vU&P!s6$1!s%1!sB&QO1S1R!s2%SO1S1TO2S1UO2O2S1VQ!tZ$Q1IQ1Jg00<HS1Wp,1pO1O2S1X!s?$LQ!s:'!u=&2S1YQ1UO2S1ZO2S1[!uE%=VS1\!sX$N!sX+O2!s7$Y!uT%O2S1]!sS%>0S1^p,1FQ!u]%!uH'2Q1C!t{%_O1S1`O2S1a!sC$!y,$bO3!t~$!sa:!s%%!uv%!s2/!xu$c!s~%dO1!s/%eO1S1fO1S1gO1S1h!s<%iO2S1jQ1P!t8A1Q1f!so%O1S1kO2S1l!sE$!{%$mO3!s`+!vZ13O2!u~%nO2S1oO2S1pg00?:S1qQ1>!s%$q!{A%?TS1rQ!|A&8!t7%sO1S1tpB1000S1uQ1u!vm%@6S1vg00A:S1wg00BGS1xp,2fxf6!{#$<!vD42!yB-!s5+2Q1_!uM'!s$5S1yQ1EO3S1zp,3memg00CIS1{O5Q!t='1!{p$f0Q1{O5S1|!ve$g00DUS1}Q1w!wt72!th7!s//!{5,~O1S20!te22!s'$2!s<33!y09!sO54!tc:1Q2!sP0!sT%5!~8%4mem0!~?1f0g00EWS26p,2dsO1O;S27!x1$5O1S28Q1?g00FkS29g00GKS2:!sZ$HSS2;O2g00IhS2<O3S2=!#41+3f1O2S2>Q1@f8f1O2O3!xp%i201rpB1120O2O2i212m'pB0121O2i221R!s3$2O2f0Q1VQ1p!{9$[Q1oQ!z,0!y_&Q1v!wh$!x9&:Q!xV'!x;$Q!x;&Q27Q28Q!tp+!tg%<!tg/!tb,!t\'!tW/!tN%HQ1]Q1n!tWG>!tWO@!tWM]Q1np,5Hbinvg00JH!x5%!x'%2!#5r1K[S2?!xF'2S2@Q1IQ!s8+!yX$9O1S2AO2S2BO2S2C!sh2M8S2D!sh-Eg00NSS2FQ!s=+Q1OQ1PQ!sk%GO2S2HO2S2I!sm/NoS2J!sm-K!tW$!s8'!#7J'2!s'$MO2S2N!w'GC!w'OE!w'L2CQ2N!sn$IQ2M!tWGG!tWOI!tWMIQ2Mg00PK!}k-HUBO3!}L%QWS2Og00R5S2P!#8<$bO2S2QQ1JO3g00RU!s_42FQ!#=P&g00Sa!sG9!#;T,S2Rg00Tn!sO9g00V<!sQ'g00WE!sN<XTS2S!sQ-Y[!uL6Q2OQ2PQ!sO'!uG&T!uG'ZjQ1wQ23Q24Q!#5+=!wR%!yu$p,4HBR0O<!#7z$\0!sg1!sN%!sb'2dsO8S2U!sR%]<Q1w!sI/2dsO4S2V!sE%^GS2W!{k+Hg00__!sW/p!sW+X!sE%`i!u#03memO3S2Y!sD%b1S2Z!t<,Q1MO3S2[!y]$!s>&!#=03S2\!#<g$c6S2]!y|$t!t-&f0O1g00cOS2^Q1sO1S2_O3O1Q!sN,3memf1O1Q!s@%!#7G&31x!zT$3S2`O2S2aO2S2!wM$cO2S2dO2S2eO2S2f!#3w$2UQ2f!|4GR!|4OT!|4M!tN%HQ2VQ2e!tWGV!tWOX!tWM!tN%HQ!y,,2d!t^GZ!t^O\!t^M!tU0HQ2XQ2c!t^G^!t^O`!t^M!tN%HQ2YQ2b!tWGb!tWOd!tWM!tN%HQ2[Q2a!tWGf!tWOh!tWM!tN%HQ2\Q2`!tWGj!tWOl!tWM\Q2`g00d1!#6^ae9S2g!#5\'Q1ag00f<S2hQ!s%7g00f[S2i!#E|$jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2p!#>o+O5S2q!ul$!t9/!#L^$!#?n$rQ2p!#:b+5S2s!sU4jQ2j!#@T+O5S2t!sJ4lQ2l!#Ag+O5S2ug00g:!sI-!t2&!#Ss'2hQ2i!#7H&g00h>Q2Og00iQS2v!#A9'O7S2wO2S2xO2S2yO2S2z!#6L%qQ2z!xxGo!xxOq!xxM!tN%HQ2sQ2y!tWGs!tWOu!tWM!tN%HQ2tQ2x!tWGw!tWOy!tWM!tN%HQ2uQ2w!tWG{!tWO}!tWMuQ2wg00k1!{,1!{&'f5g00lES2{!#D:,|Q1K!#HV$!s7&}!s4&2QO2!tC+000S2~g00m6S30Q1PQ1TO2S31!#D=&PO2S32!so'TO2!s?'U!sl'S3!u:&S34!sN'!s\$5g00m^S36g00n:S37!t,%f1O3pB0000i242Ha!u_$4S38Q35Q36!si'U!tt-!sF$9Q2{!#DN13:!uJ'!#E6'Q!u^,T!u^23;Q!uY%2AO2S3<Q!uN+2A!uN+2G!uN,=!s/'>!ti&!u9%2A!u9,!u3'?!u30!sk,!u3'@f1g00n^S3Ag00o8S3Bg00o^!vL'O2Q32eS3CO1S3DQ3=f5Q!s3%EQ33Q2Og010?S3Fg010_S3GO1g011KS3HQ!s3'kS3IQ2Of1O2S3Jg012IS3KQ2O!sE$2gS3Lg013KS3M!s;'46S3Ng014US3OQ3Og0155S3Pg015US3QQ!sQ&Q3NQ!sG$Q!sB$69S3R!sB;]S3S!u#%7HS3TQ2OQ1JO2S3Ug017kS3Vg018RS3W!sA$3O2S3XO4g0195S3YO7S3ZQ!t,9Q!t$$Q3Xg019US3[g01:<S3\!s<$!t9%!z9$]Q10Q19O1O3O4Q!s{%^O7S3_Q2^Q3!s}$!uS8Q!tJEQ3[!t:'!#]=4!s%2;O1O1S3`!#Z833aO1S3bO2!tm+cO7O8g01:_!tL,!uB$dg01;Af0f2Q3AQ29g01<3S3eO2S3fQ1?!s9&Sf0f!y]$eO!sY$=?!w@%f!uz$S3gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!{H$8S3h!su$!#U1%f0O2S3iQ2Ff0!{T$S3jO2S3k!sH,!zD$lQ2Ff1Q3!}c$m!{{08S3nf0!#4s,nO2i297__arith!tS$9i2:7__sat15!s7$:i2;!s7&2!s7$;i2<!s7&1!s7$<!s='=!s=&3!s7$=i2>!s7&4!s7$>!sv'?!s=&6!s7$?Q2|Q2~Q31Q34Q38Q39Q3:Q3;Q3<Q3>Q3?Q3@Q!}X$Q!}Q$p-0!y,$F!}=$Q!}E&Q3JQ!}1&Q3L!ye9!z>;g01=^S3o!sE7f3O6S3pO7S3q!{0,!zn@UQ!}#$>BS3r!{#'!z|%iO2S3sO3S3t!zD+uO8Q3dQ3g!y<%!y0%!y#%!xw%i2@4__p!y,%@S3v!uw&1HQ3i!xc%w!#7i&Lf1!t4&xO2S3y!xl/!s+$@S3zf0!sU$!#j=;!s+%d!|P5{O2!#lH$3|p,1Sp+01@O!x\%9!xK%!xy%!y,/!xz%!xo/!xdC!#;Z$B!~%$S3}O2S3~!#9/+3}!#;W+OQ1P!s7$S40!#9:'4!#Sd%S42!#9:/3}!#9:343!#9:/!sk,!#9:%44!zB5f4!#8t$45Q41f8!s3$!zSwp!y{B!yp13{O2O3S46Q3VQ!#7C%!#78$SO1O3S47!z-'48O7S49!{1J!t4%tQ3]O3S4:!t+1<O3S4;!t#&!{+C!z|&4<!z|+f1!zE%f0Q!yp,4=O2S4>!s@%Q3xQ1PO2!w`3!{1'4?f0Q1K!zJ'C!zJ'i2A!#3i%7!s7$A!z=-!z[H!s\%i2B!sm&8!s7$BO8Q1qQ3H!#['$4@Q4@Q1HQ1?Q1rQ4@O1S4Ag01>eS4B!#Df,GQ1LQ1j!#K~&O2S4C!#L,+O4g01?fS4DQ4@f0O2S4E!#`-&g01@HS4F!#\P$1AE!#g2-BQ3`O1S4GO2S4HO3S4IO2i2C2bs!w3$CO2!#6YR!{%C!zPN!#yj%!#v6$4JO2O3g01AbS4K!ym-!sQ+!v6&L!#>|'!ydA!s]$!#<]$Lf0Q4JO2!w'$Lf0!#5V$4M!s},O3!yL%f0p,1SO!#:T$!#4_T!t>'p,1S!t@$S4NQ4C!uN$BIS4OQ2OQ4C!sK$qQ!y4/4AQ!y#1!#aA$!xn'Q!x_$4I!#KH%CO2i2D1z!s3$Df1Q4Nf0O6!s{DQ4N!s|Ag01BgS4P!#5E&HO2S4QQ2FQ4HQ!y]%Rg01CB!y|-4G!#=5~!#=50!#<N,Z!#3UJS!t='wQ3l!#3%6Tf0Q2H!#A',q!#:Pt!|[:!uy2g01CcS4U!up&!|bHU!#Fy+!wg%V!|,B!#;a%4GO2f0!u^YS4WO4g01DA!xv14GQ4W!#C3~!#C3GpQ3^O7S4X!#:`IXQ3[g01Dm!vb$VQ4V!#3i'!yzI!#:N-3jO2S4YQ2Ff1g01EPS4Z!v9%!#VF$!z=3f0Q2E!z:gO5O4Q1HQ4QQ4R!~$$EmS4[Q1b!#^r,2g01FTS4\!xs$!s@0S4]Q!#z/0bO2S4^O2Q4\Q4]Q4^!#YdEp+01E!#YgMp+01G!#YjK4]p,5Hroom!ty$JQ!$%_+!#zV+4_Q4Og01G4S4`g01HUS4a!sM$g01IhS4b!xV$!s+$!#a;'!#cU+g01K;S4cg01LLS4d!#<>0!$-n%S!#Fp%2O1S4eO4S4fQ1L!sk,!#:O-gQ!ss%jg01MJ!#ck,!w%%O1S4hO4S4iQ1LQ4g!sa/jQ1JQ1JO5S4kQ4`!wFJH!wF6S4l!sR$}!#gxGf0f2O;S4m!ww9J!ww5S4n!wz7i2E1d!s3$Eg01N\S4oQ4`!w},!uK$IQ2Jf0!x0,!sV%S4pf0Q4kg01O8!sU$!#3_4g01PH!#41/O2S4qQ2E!#:_&GO2Q4Q!#\`/4r!#4>:f6!#I/%s!#@wE!#4B9!#3p?!#@Z$!|f$tQ3[Q3X!#HB'u!#4['4!#OUC!zx$FQ1b!#D:$v!s3&1!#3f0f0!~',f;O2!#3],?!#3]L!s+$AO2S4wO6!}+&4k!ws,g01Q9S4xg01QZS4yg01RcS4z!#?]'g01SjS4{p+01Fg01ToS4|!#F7$ULS4}Q2O!#Ae$}!v;$!#l0&!s5%!|_,!s6&D!s62!#4\'3F!w<$O3O3O3S4~!s,$50!sN&4H!sG,S5!s'$2g01UlS53g01W0S54O4S55O3S56g01X5S57Q2<g01Y>S58g01Z0S59!~b'!$8\$5:g01[9S5;Q!#pb9!s%UpO1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO2S5Ug01\BS5VQ1JO1O4S5WQ4}Q!xJ$]KS5XQ5TQ1kQ2lQ!uo2!sk%YO1S5ZO1S5[O1S5\O1S5]O4S5^!sm%Q!vx'^TS5_Q5]Q5V!vv'7!vv%`O1S5aO4S5b!sZ'!tD%`Q2pQ5;Q!t-%cO4S5d!sH02A!sH'!tU$eO4S5f!sj1iQ2j!sH$!tm$gO4S5h!th2_FS5ig01`8S5jQ5eQ5cO2S5kQ!sw%l!sU2aAS5mg01b3S5ng01c<S5oQ!v_&Q5eO2S5pQ5oQ5k!ub'!yW&qO2S5rO2S5sQ!w7-t!t//Q5m!tQ$!sE,u!wV+dES5vg01eNS5w!uv&1!$DS-1Q1eO1S5x!#ZB'5yO3S5zQ5wQ5k!#ia%3S5{O2S5|!vH04J!xF$iO1!xW&!x:%}O1S5~O4S60!tu1iQ5j!uY$qO2S6!uo$4S62!sK,3eQ58Q5nQ!v+%61!sQ&3O2S64!uX-65!s['u!w12fUS66g01gGS67Q3}Q67!ug$:O1S68!tO$]Q5Vg01hPS69!w/&O2S6:O2O2S6;Q!zK$6<!vb+hn!{-'!#{A$6=O1S6>Q3FQ4yO1O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6Mfl!#Tc'j7S6NQ55Q5UO2Q!s1&!uv&2S6OO3eQ!#6D,!sE$WO4eQ4x!v,$6Q5^Q6Lg01k<S6P!#{m;!#8R,:Q!#Q7$!sB-!#S%&!sK,0O3!#Pd$S6Q!#I@54qQ!#<-<Q!#<#G!#HZA4K!#;]+!#;M@S6R!u8+f0!u0%1!s>$S!#;B-O1S6T!#;C^S6UQ2P!#G@-OQ1PQ4ZQ1bg01lGS6VQ2lO1S6WO2S6XO2S6YO2S6Zg01lgS6[!sc-6Yg01mJS6\Q1HQ2@Q2F!sD0O2S6]O2S6^!sF7!tI-Q1mO2S6_O2S6`O2S6aO2S6bg01n5S6cQ2@Q6]!s+$ag01n^S6d!su$@Q3Ap-0Q2@!#Yh%oDS6e!xt$O!t;$Of!#d+$3!s4%!zn%oiS6fQ2Ff1f0O2O1i2F1y!sM$F!sS%S6g!z47Q3A!yw0O2Q6YQ6`g020GS6h!tF'!s%-1O!tR0!s181!sS'!t,$g020mS6i!t|'21PS6jQ1O!t|&4O2i2G1m!sc$Gi2H1n!s1$HS6kQ1PQ1P!tu&1PO2S6lQ6XQ6_Q!tl84Z!tlE!sJ$!tl+Q!tg'Q6jQ4Z!tb,!t]%!tX'm!xB$b!tX'bO2S6nQ6WQ1mg0224S6og022YS6p!t\,6VQ6V!tT:6p!tN'Vf0O!#Hd&3S6qQ2lQ1m!t8'!y]$rO<S6sOBOBO<O6S6t!~[=0Q1PQ!z6%u!#k<+6_!#k<'6`!#k1'6v!s/'w!#k1/6_!#k136x!#k1/!sk,!#k1%6y!#VF>6vf9!#I4$6z!#I4\!#yu\V!#IT%2AO2S6{!#IN&6|O7S6}!#{#i!#k|-:!#|6,!#WODS6~!xZ$HQ3iQ1If0!tw%70O2S71!s>$!#xe%!#3h$68O2!#WW2S72!#6V-!#r:$2S7!#WW-B!#6=,!#6aM!sb%i2I!#jl%!ss%IO4O3O6!#jr$!#c_@1LQ6NQ!#K+$GQ52Q53Q54O4S74Q5TO2S75Q1kO2O1Q2l!#d$&!#;B$!#jZ$Q6NQ74Q5]O2O3!#d?+!#<s4^!#<s0bQ6K!#;nx!za9!#P7,!#PzE5`O2S7!#rQ$X!#]jI!v2$vQ1IQ5`!#Pb?<!#Pb`Q1I!#A-&a!#A9+]O2S77!w?7b!w?1dQ6JQ!#A//aQ!$?=-!s0,fF!#A/&J!#A/4J!#A/478!x?Z6RQ!#?a$!$@i'1S79!vB_S7:Q2P!#\F-!#>>,6V!#P<$7;O2S7<O2S7=O2S7>Q6[!sY-7=Q!#?R%KQ2F!s?0O2S7?O2S7@!sF7!#?R/bO2S7AO2S7BO2S7CO2S7DQ6cQ2KQ7?!s+$CQ6d!sk$K!#?H&KO2O3Q!#?C<6g!wv7!#>q&!vd+2S7EQ7=Q7BQ!#>o^!#>&'6lQ7<Q7A!#=w_!#=F'6nQ7;!s/$oQ!#=1KqQ2p!sc%O<S7FOBOBS7GO<O6S7H!z=O0Q1PQ!w_%I!#<{+7!$;B+7B!#<{'7J!s/'K!#<{/7!$;B47L!#<{/!sk,!#<{%7MQ3DQ7JQ45Q3=Q6z!#l7$!s%+!vv7}Q3Gg0238S7Ng023dS7O!#C5$4MS7P!sM$oO2S7QQ!s?$Q!s:&mO2S7R!s:1jO2!s1'iO2S7SO3S7TO3S7UO3g0256S7VO2!#6_&O3S7W!#pt+25bS7X!su$!s+$!$<Q$3O2S7Yf6!s;06O2S7Zf6Q!#qL%O4S7[O4f1!sL04O2S7\f2!s5&5O2S7]O4O4S7^!#ai`r!s+-XQ4LO3S7_!s-&`Q3VQ!$<`%!#]&%2S7a!#?b&7b!#8y+!tIW!#s`$!t,%C!$:s+7c!s}m!vV$d!t$+e!t$D!#Au<!$6Y88O6S7fO7!t#[!$7+C!u@'QO2S7g!u@+h!t_;9O6S7iO7S7j!tb[!t#9:O6S7k!ydG7dQ7aO3Q3VQ!$1k+7lO7S7m!vF~!vF%7O2S7n!tD+o!uE;;O6S7pO7S7q!#Gch!$3M+7S7rO8!s$,S7s!$;gDJ4__x!#DE$Ji2K4__x!#>n$Ki2L4__x4!s4$Li2M4__x5!s4$Mi2N4__x6!s4$N!s+$@i2O4__p!sr%Oi2P4__p!sr%Pi2Q4__p!sr%Q!#6OA!$4o$!$-O$!#s:'7t!s3/uf!s,$!#m8$J!#4{$w!s3&5O2S7xQ!$Cb'3O2S7yf9!$t#%!s:$8O2S7zf;O2S7{Q1Hf=!tD%f8f6!$6N%!sU%7zf?!s_/!xU$|Q2Ff7Q40!#Jh/!s+>S7}!#ED-!s+$J!s+$K!s+$L!s+$M!s+$N!#|-$!s+$O!s+$P!s+$Qf0Q3|Q1XQ2HQ2L!$Pk+!#wn,!$k?'1S!#o-$!#D6,=fufwfzf{p+01Ip+01MOA!#CJ,B!#C2,!#LPS!s+$!#LEP75Q1`!#L#$p!#L#>c!#L#Bd!#Gf0fQ6I!#Gf/!$_M0!s/+fB!#Gd%!s@+!#Gc'!sI+!#Gb,~!#Gba!$`u'!$6B-!#G^T80Q2P!u%,7=O2S81Q6[!s:/!#G>%1X!{x$!sR12O2S83!sE7BO2S84O2S85Q6cQ1XQ82!s+$4Q6dQ1XQ1X!#F~%1X!#F~D!w64!#Z4&!u~'2!#Fx%!#DL%86!w#N7IQ7KQ7LQ!#C5?!#3a5!#Ac+Q!#A^-!#AT,7Zf4!#AJ+!#AG,!s:&f2Q!#A8%87!#A8k7g!#A0$88!s-$Q3VQ!#@}+89!#:[B!#@HE!#9X87hQ7fO7S8:!#;f~!xe$~!#BG'Q7iO7S8;!#AJ]!vvFXQ7aO3S8<!#>M08=!#Aj[7oQ7kO7S8>!sg+!#<^-S8?!$5lGJ!#<L$!#<D$!#<<$!#<4-!#<+$!#;|$!#;kG4!#;^,8@!s3,f!s7$AQ7w!#:\+6O2S8Bf8O2S8CQ1HQ8Bf:O2S8D!sJ,!~`$!$,>$Lf4f5!$J}&8F!#;X%|f=O2S8G!sf%Q2Ff6!#;QGS8H!#;K^!#;E$!#;B2!#Sl+!#;L&!#;C,!#7n'=fu!#;@1?!#7+,!#;@~!#;@92A!#;@Ee!#;@Bf!#;@0hQ6H!#\$0!$sD0!$<<,>!#\$&D!#\$4D!#\$48I!#\$b!$8'+!w?-!#;EUJQ2P!#A$-!#[}1jO1S8KO2S8LO2S8MO2S8NQ6[!sY-8M!#[}&EQ!%80/!sT%OO2S8P!sF7!#[}/PO2S8QO2S8RO2S8SO2S8TQ6cQ2EQ8O!s+$SQ6d!sk$E!#[}&E!#[}E!ws5!#[}&!va+2Q8MQ8R!#[zk8LQ8Q!#[zk8K!s}$!#[zPj!tY%O<S8U!#qb'8V!#[wS!wY%W!#[w+8Q!#[w'8R!#[w'8X!s/'Y!#[w/8Q!#[w38Z!#[w/!sk,pB1!sF$[Q3DQ8X!#?h-Q2!#q[W!$l],_!#o^C8!#pB$kQ!#oI,2!$Gr3S8]!$i,/{!#iQ/!#Ii~!#Ii:i!#5O$j!#5O>g!#5OBh!#5O0lQ6G!#4OX!#<J+!wv3!#^D-2O2S8^f1!#^j,8_!#vrZ!#AhK2!#=l'`!#@L'a!#VU:4O6O7S8b!#pSI!#x#$!#A`&8`O3S8c!#pVI!s+$!#@T$@S8d!va,!zH$!vK%eQ1If1Q1Lf1!s7%fO2!#>;9@S8gf0Q2!$JD/!#=O&wO4S8h!zq-!#qD^eO2S8i!s4'kO2S8j!yt7l!yt1tQ6!#pw$9Q3eQ29!%?B%2Og026@S8k!s:$O!#WT+Q1Jn010!s#$20000S8l!sJ%g026^S8m!%ZZ-!#l~/8n!#CT-o!sx>pO2Q1JO3O1i2R1b!wU$RS8q!tx&2<!tx/Q8k!sq+8l!s`+!s['r!#=tY!|B3!$Z?1g027;S8s!{nU4LQ4KQ3U!zP'6!$ZR;!#T_%!vE+O3g027_S8!%Z&%f0!yS`!v_71J!v_+eS8uQ8og028<S8v!sR$9Q8oQ2<O3S8!$sb$!w>'nO2S8x!#9o&yQ8xQ8w!s5'zg028WS8{Q!xq1|!#5-[!#JX84}Q3GQ7N!#n40lO2S8}!s:1!|-$~Q7SO3S90O3Q!#n6191!#SQ7!#S,,!s<%]f5!#SV77Yf5Q7\O4O4S92!#6LB!#kch!$Pe'93!#OkY!#7$<7O6O7S94!t#C!#Sr~!#n1+95!#Sm$96!#8`H4LQ3VQ!#8R,!s$'!#R0]!#R&/S97!#R,<F!#Q/&98!s3&1O2S99Q1HQ7yf7O2S9:!#Qf%9O2S9;!s3&;O2S9<!|u/1Lf5f6O2S9=!#erE!#Q>B!#Q8/S9>!#Q;8!#Q1-!#:d6rftfw!$\r$JO=S9?!#4B^O4O6!#8#8!#8a+S9@eQ8mQ!%X109AQ!#4R'9AQ3eO3S9BQ2R!#43%9CQ2RQ9B!s5'Dg0297!sk3E!$24~!$242!}^-93!#G:C9F!yd,0O2S9GQ99!#G5/9H!#ea,ftO2S9I!wSaS9J!wV229Q2OQ9A!#=S<9K!ws1Le!sg,!#@+%sO2Q6OO3O1!#@-4t!#@-0uQ6!wZ~!wZ@!#=rV!$L9%!#=r+!xEEM!vo$G!v@%f!#=}$Q!#=x&!xN1NQ!x?a!x8-i!wG<uO4eS9O!wJ-|Q6D!#YI%8nQ2OQ!%vo%!${8$5yO2S9P!zR%Q!#`I%8n!#VD$9RQ2r!$gJ'D!x8M!$,jC!#=},QQ!#=Y'S9S!sE4!$,[&8~!#><&!$UK%2O3!#>83O3S9T!#>:B!$+y-7\f3!#jS&9U!#jSla!#jS$9V!#jS+!#;F&!#jP{!#<sF!#l$&!#jz$9W!t[D!$%hBg029WS9X!t`U!%4D$!#PO'!v{G8`Q7d!vm%!$AQ+7S9Y!#kv\7kO7S9Z!#7q+X!xh\!%/J&!|a%[O3S9\!#R&+8`!#ld$9]!#A>'^!s}G9]Q3]!uj&!t6'6{O3S9_!ux+!$&8-!#lU~!#lU92!#J4,9`!#lU,3O2!#lR%8Ef8O2S9a!#km%:O2S9b!#49'f4Q3{O2!#l@$!s7$5!#B8$cf4O2O2S9d!#lt+5O2f=O2S9e!sf,6!w<$Q1Lf7!t7%fO2S9g!tr&9f!#4~%h!sR%2AO2S9i!$%YJ!#BkE!#m'K!#Bn+!$%:0!#>8'p,1Sf8fpfufvp+0!$wd$H!#m'&i2S9__sat594!#h}$Si2T!s9+!#_$$Ti2U!s9+!$OP$Ui2V!s9+!%HG$Vi2W!s9+!yA%Wi2X!s9+!yN%Xi2Y!s9+!%;~$Y!#8q&JO2S9jg02:;Q8nO1S9kO6!wZ+!#>m&TO2S9l!wf'Q8j!s_$!xW'!s6$P!sA%9l!#n;$2!#XH6|!#?@/60Q6Cf6!#`iJ4J!#`i$!%5\0!#`n6~!#`nA60!tV12Q6B!#`nr!#`OD!#_3V8c!#:2%m!#_3U!t{,!#^~+Q8f!~J,!#_&<Q!#^cd!#^X'61!y3862!w[15Q6A!#^U7Q8kQ!#^/&Q!#^&$!#Wz/9!s30!#]z=9p!#]@1!#]r+8rQ8uQ9o!#L?,!#Yk%9q!#Ot-9nO2S9r!vU%Q9rQ9q!s2&8{Q!tW/!#Y]q!#Xk,!#X&f!#WUD!#Vvf!#V&P!{I-!#V&r!vu=8Q99Q9:Q9;Q!#UM2Q9=!yn/s!#UTrQ!#Tey!{L-eQ9AQ!#P^39K!sJ1!#P9164!#P9<65!#P93@Q!#L#-6<Q6?!$:f&L!$p~-9!vh+t!wC$F!$sA/!#Ks%S9u!#Q0x!#D8M!tx+O3S9v!#`u/!%2LHLf0!sk,f!%RM$128Q!$us`Q2FQ9t!vQ/eS9wg02:\S9xQ3}Q9xQ68Q9t!#BZ$yg02;eS9z!s\$!#T|~!#T|0!$kJE!wS@!wJ+2!s%N3aO1!s$?S9{O1S9|O2Q3VQ9v!#L,G!xk&!%R6&!si%}!$9,'!$lzE9~Q2OQ!$le$1IQ9|Q1Lf!{r/:0!$#4$:0Q!t$$!#|Z0:1!$g,/|O!%8iaO6Q2F!~D';O2Q!$f~76<!#=-0!%&~'Q4OQ1=p,2raQ1!%?R&1GQ4dg02=5S:2Q1<f0O2S:3!x0'3!wD$:4O2O1Q1GQ:3O!$%G$12RS:5g02=_!sx$p,4HretO2S:6!%@L%F!&SW3O3S:7O2p+01DO6!tP/!uL'=O2S:8Q!t?-8O1!%'i56>O4eg02>jS:9!u`%O2O6!s$Ag02?KS::!sp0!%/\%WQ6MO3O4S:;eQ:;g02@SS:<Q4y!tI074O3!sY&6>!s/'<!%0R2!%0d'!%1J'!%1x+|!%1#3!%42'!%5D'!%5|'!%6O'!%6z'!%7M'!%82'W!%0N+O3S:=!%=0$!s$9S:>f0O4Q!uz/74Q:>O4S:?eQ:?Q4P!w^'!#Ls$!x3'D!x-&@O2S:AQ!&Y8,36!$sS$1E!%M/$!se%!sJ$!$sr+H!$sr-:BQ5TO2!sd&O2S:CeQ:Ceg02AbS:DQ:B!sZ%4}g02BkS:E!#{s$CKS:FO2S:Gg02DTS:HQ2OQ:FQ1DQ5TO4Q3FQ:!#t=$:IO3S:JeQ:J!uJ$HQ1KQ2F!%k/7!s%v9{!#5$@!s$ES:KO1S:LO2S:MO2S:N!u;$!$M~3!sH%OO2S:!u]%!$n_4!sI%QO2S:R!sI'!$:'13bO2S:SO2S:T!sI'!%/y2!%>x$!&WG$:UO2S:VO2S:W!x2&XO2S:YO2S:ZO2S:[!w=$KQ:M!#:]Y4SQ4Tf0Q!%oH+M!%Tb/!#<qU!#PA]!$yxU9!#P>L!#:F&:L!$gf+:\!%_`I:]!tr&4>!$7^$:L!#P$5@S:^!%kj/!vlbO4Q4PQ:PQ:Z!xX$XQ:O!xXb1Z!#Z0++01I!x]~!x]?!#jgN!#j<$nO2S:_!#jS&}Q7TO3S:`!$%[4:a!#Vo+!$UEC!$TWf!#OLD!$S?[7kQ!$R\F!$hf,:\O8S:b!$R@':c!#disB!$g6E!$Q{$8CQ8DQ1Hf<Q!$QA,>O2!$Q8$!#62$d!|U%S:e!#PE:S:f!#c7^!s+$!$ea<!$QEZ@!|G_!~8&RQ:YQ4PQ2KQ:Q!~8b!$<|-fz!~6~!~6E!y#6!}L-!$y}D!$x|D!}LE!$wgD!$24[7iQ7l!}LE!$\c,:\!#ZP+S:g!#o4~!#o427vQ7wQ!$pk$7|!$pa%f;!#mv%7!$[s+:hO2Q8GQ!}G'!}D=i!}D_!}>0!$ovW!$[Z:!};[TQ:X!};$EQ:S!};c!%vz-{!#B&~!#B&t!%sj,c!#AMJj!#AM&YQ3m!#AF6k!%rs2{!#AIgWQ36!wz$@Q:V!wzcB!%D72!w}~!w}t!#\0:pQ6|!#4R-!#GEKU!#Z]+!xsJl!u3&1Hf1Q7!#ZN$f1!sp$!y%7mf0Q2@!w:pO4Q1EO4!s$'!#O+&IQ1Jg02E4S:n!#S'%I!#S'/oQ5SO2S:p!#\R%p!#J<$!&t]/Q:nQ:oQ5YO2S:q!sO&q!sO>ZO2S:r!sO&r!sO>[O2S:s!sO&sQ3b!sO;\O2S:t!sO&t!wi%2Q36!#yJ$O2O2S:ueQ:ueg02F9S:vQ:oQ4}Q:E!$`a$O2S:wQ:H!$`o%5SQ:LO4S:x!sK$!s@/Y!s@&y!s@4Z!s@&z!s@4[Q3bO4S:{!s@4\Q:UO4S:|Q3FQ:wO1S:}!#Xy-~O2S;0eQ;0Q1EQ36eQ36eS;1g02GCS;2!w{&J!w{-Q:}O2S;3eQ;3Q4Pg02HMS;4!#Yc+!sY%K!xV/;5Q:Hg02IVS;6Q29Q5zQ2<O4S;7O4S;8Q1HQ!si/!sV$Q!sQ&{!sQ&9O4S;:!sQ@w!%lF%!#XK/~O1S;;!#Vo%;<O3S;=Q3eO4S;>O4S;?!syC!%iO$!#pu%3S;@!sd&AO4S;B!sdF!#aS&PO3S;C!sd&DO4S;E!uEFi!uE'1Q1g!u='FO3S;G!sq&HO4S;I!sqFk!v80!%l6,;JO3S;K!sv&LO4S;M!svE;JQ5yO3S;N!s_&OO4S;P!#Xz$;QO2S;RO2S;SO2S;TO2S;UO2S;VO2Q!&7}'2rO2S;WQ1IQ9PQ40O2S;X!#7i~!#7i6!&MANQ!$56+!#7EH;Y!tg'!&Lf/!$,h$!#7F5;Z!#[W/OO3S;[!#7C^!vlC~Q42Q43Q!&J^6Q45Q41!%+S'Q!#[l~Q!$:5$!%<K'S;!#[dJ;!#[d,!#G~$1!$26$!yf%^!w+7_!#[o/RO3S;`!w+-!$lVg!#9?+!$3}$;!$3}%;a!xm&!$3r%;a!t}/bO2eg02J]S;c!sY$zO2eQ29p-0g02KcS;d!}=&;7O3S;eg02L@S;f!}b/g02MES;g!sP0hO4Q!sz%;hO2!$,Q,101eQ;8eQ4PQ;:Q;V!$Hg0!%`x%Q9R!tq&i!$HI'!~#+8nO2S;jQ;i!$,-~!$,-~!$,-~!$,-:!#3Y$!$\2'S;k!$,1tS;l!$,4NJQ!$[Mu;m!$[MXwfyf|f}!#5_$=S;n!}Y-!#5_SS;o!#5bm!#dnEU!#dJ2;p!$Ok77Y!$Of56!$Of&;q!$Ofk8`!$<Z$;r!s-&sQ3VQ!%MZ+;t!#[?d!#Zu^!$/'H7n!%Q$2;uO7S;v!tGZ95!$N,$;w!}kJ!$@F&!$Lo&!#:Q,xO!$L`~!$L`B!&Cs-;y!s3,f2O2S;z!#g:%1Hf!&un$Lf3!#\n'O2S;{Q!#];$<O2S;|!s}&9=!&]l5!~t[!#]#S!#\v6!~},Bfzp+01Ap+01N!#=^$>S;}!#3',!#=^h9jQ!$Jb$!#=f4kO2S;~!$K;$<0O2S<!&a_%Q;~!vW,S<2O2e!#<k%5{!#=g'Q!#=b+9O3Q!#=Z0Q!#=U+9O3S<3!#=U'<3!#=U5:!#=U$?Q;U!#~M&!tz%a!#?O&p,1SQ;<!tb&O2S<!#@1'`!s>$S<5!$DJ$g02MbS<6!t],1GQ1aO1S<7!%<1$3eO3S<8O2S<9!#6TjQ!#YxoZQ48O7S<!#4>,!%,6\!$</01`O2S<;O3S<<!~Y'<=!$<rO!w5%>!#3G1!$6pE<!$}U$HQ3iQ4=O2S<@!zV/f1!tl&AO2S<B!#G6'!xe-!}d/S<C!&bG$!|L%2S<D!|LqQ4PQ<5Q<!%u_Z!%%gA!w:A<;Q3VQ<>!$@kAQ<5!%%'`S<Eg02NbS<F!|@-!%y;$!#R%~!#R%><=!#MTI<G!#QW+<B!#MB5<HQ!#Q8~!#Q8~!#Q8Q!}Z%<<Q4tO3S<I!}R1!vmJJ!#QC1Q<AQ1b!&rv<<KQ!#Q1rQ6\g02P2S<L!&G]'2p!#8U%!#\}&bO2S<MQ6e!#ad%<LQ6VQ1Ig02PLS<N!s`+!sX'!%\<%!#?H'<O!%yp,!~=~!~=<!$S\$4t!~=DM!~=aO4S<PQ1=!#6f&aQ:3!#g4%3Q1LQ1aQ7;O2S<Q!#<D$RfVf1g02PnS<S!s[-2Q1<f!vX$TO2S<UQ2FQ<TQ<QO2S<V!#hJ$!s<+!s~%1b!#h/%<WQ6cQ<UQ<V!sJ3!%K,-bO1S<XO2S<YO2Q6fQ<UO1!%Ln@<TQ<T!xK&!tg%ZQ<QQ<Y!%L\9L!%L\EL!sS&!&?[41L!&?[9<[!uf$a!y}'aO2Q7;Q<XQ7F!%Kd$f0O4Q<W!z$Z!t_&!$cZS!#>sV<<Q!$sJL8`Q3[Q<I!#>A'!#@>`X!tI0S<\!tLG46!tL+S<]!#L&H!x~'!{E%Lf0!#?_%^f1!#t1&1LQ<^!{&+!sQ%!%Eu$Q2Ff2!#@$$3{!{I'_!#Jf4f0!|E&<O2S<`p,1Sf:O3S<a!~/_i2Z3Hx!~r%ZS<bO2i2[2Hx!uO$[!{'%O8!#ty2!#`9%!u\%c!#`L-!#B;,!}z$!#Gl%Q!#Gg1<cO1g02QUS<dg02R5S<eQ;<!%qK%S<f!#G~%O!#JK$!#J'1=O4!#JT4>O3S<g!#JW<!sF$!#a-+<!#a-6?!#JW$BQ;T!#a-2!#a1+n!#L6%iO2S<j!v2-!#8]+k!ul8f0O1Q<dQ<e!#9q+J!uf%l!uf-!w;$DS<m!#L&%;jQ!t:%n!vp$!t&9!$r=$<o!$pP,!#K^$pO2S<q!#[4s!#[7B!s5$7QQ7T!$@f&!%+e;}Q7SO!%+X7<r!#4L'!#[AD!#ZPf!%Bx^7fO7S<s!tSD!&,xZ7kQ;uO7S<t!#Z{]pO7S<u!#6UB;!&-pA9m!#[20<v!%$p0S<w!$C2~!$C2;!#Zv$!%<q$2O2S<xQ!%$h$9O2S<yQ!&&L,9c!#[2&<z!}y+f9O2f?O2S<{!~5,9f!#56'9!$vM,S<|!&&bN<!&&b~!&&b&!#[iCf|p!%$?&!#[p-AS<~!#9;,!#RJjkQ<p!#G3~!#G3:!#WO$4L!#G3Ck!#RJa=0Q!#RE-8n!#JG'!#j~~!#j~+!#jc,!#5v~!#5v+!#iHD!#hID!#h&,<v!#38'=1!#gM~!#gM2!#g#';{Q!#f]$9s!#fU?S=2!}v_Q!#e`rQ6\Q!#R0-!%Ah&!#R5/!#4Y'=3!#R:4Q!#R55<O!s96!#R/~!#R/C!}zD=3!#R/c=4!#R/+8n!#R/18nQ6V!&t5,=5O2S=6O2O2S=7fRf1Q!#R7'8n!#PD$=8!#QK%=6O2S=!&=R%!s<+9n!sd%:Q6cQ=8Q=9!sB,!t@%!#PN-!x3&1S=;O2S=<!#R&$=8!#R&H<ZQ=6Q=<!#Qw_<[Q8nQ8n!#QF%8nO2Q=5Q=;!%vgR!yr6S==!#R1+S=>Q=:!$%lq!s%%!#ET$!%KD4!$_o'7R!#E];=?!#zJ8!&6q&7!%bA+f2!s2-!%KI0!%r1,7O2!%bv0O4S=@!#T,v!#k1+!%r5$8O2S=AO3S=B!#TFS!sr%=B!#{w$=C!#S-+=D!#EiC!tsF!t,%A!t,&E!&9C4!t3a!&R@-c!&7v+!#GrX!#?fE=A!t1'7i!&7]\hQ7k!sdE!#IID!#XKH8!#qz&!#IF+S=FO8S=G!#=5`i2\4__x!sR%\!s+$!#=CK!#YP/f5O2S=H!#YO/=H!#;2-I!#6\$J!#I&%1Lf6!sE/K!#~J,!#88%!&Mi$Q!&MG$:!s0+<!s0+>!#ZP'6f7!tG%7!t#$f!&qG2!#>u3L!s/'M!#>~Q\!#?+4!&9;U<`!#Iv+:!#~c&!#Iv+RO@S=N!#<-^!s+$Z!#W[%!#[v0!#~i-HQ!#~K/!wU,O!#[s-!#X%9<0O1Q!#Xq/!#[Y4@!#[Y6AO3S=P!#[Y<!sF$Q!#[Y'=Q!#[Y5B!#[Y$EQ;S!$#2/9nO2Q;i!y0'!#BT+PO2S=R!u@99nO1S=S!#ZC2=T!%D2D!#Z@i!#YI~!#YIY!#Y&f!#XcD!#5yD!#7zE!%EM'S=UQ;x!#XD0!#XA~!#XAA<xQ!#X,$<zQ!#Wb-<|!#J1$9h!#WRM!#LW^!s+$QQ!#VMv=RQ=T!#KQ~!#KQ@3]!#KQCR!#VMbV!#VM/9!#VM+!$I~~!$I~~!$I~x=U!}%h!%O\[JQ!%OGu!$H_`!#\\~!#\\~!#\\~!#\\2!#KJE9m!#K<'!$-k,!#8,y!#7|C!#]6-1LQ9s!#Ao+!$Dr{!#]@t!#YU-9!#YU29nQ!#YH$WO2O2!#YE09!#YE&X!#YE&WO2S=Y!#YE%X!#Y%+!%_2-!#It$ZQ6cQ=XQ=Y!sO3!#Y=$[!#Y=%X!#Y=LWQ=[!#Y=b9nQ9!#Y=&9!#Y=+!#XR-Q=Z!#XOw!#Wk,!#Vix=C!#VPZCQ!'~>,!#RK,!#Q'b!s+$!#P{Z=I!#Pr0I!yy1Q!#O7fQ!#N:{1!$'2,=OO2Q<!#Mz%!#K`:=O!$$&+P!ua-1!#N4?C!#N46D!$N=>DO3S=\!#N1+\!#N15E!#N1$IQ;R!$N=0jO2S=]!#5e$!$N@$F!$N@+=^!sP'i!s>$S=_!ua91jO1S=`!&Tu$!#N>$aO2S=b!$N;~!$N;D!$MtEu!#`{J!$M-$!u{$c!$M-T=dQ2OQ!$L{$3y!#Yp%1!w3/!{a/S=eQ!$LYv=_Q=a!#y5~!#y5;sQ3VQ=c!#IfC_!#Ifbf!#If/!&ig%!ugYvQ3z!$Jz~!$JzMQ4<Q4?!$HXv!#uI/jO2Q=R!#u/L!&e|'Q=VO4S=g!$E],j!$E]2jQ8KO2S=h!#3a$ifV!#@$-1j!#@$%j!#@$&hO2S=k!#6a%j!#?W+!,1j$!#?{%lQ6cQ=jQ=k!sJ3!#>g-PO1S=mO2S=n!#@3%j!#@3LhQ=n!#@3b1jQ1j!$Dj&jO2Q8KQ=mQ8U!#@3-l!$Dj~!$Dji3t!#?xS4:!#?m4!$CLW4M!#>}/4M!xv+Q!$B{6Q!$Bd`!s+$ZS=o!#>KC!$BW%iO2S=p!$BW/F!$BW/!#<':=p!#>f';F!&j/%S=q!#>d?G!#>d6HO3S=r!#>g<!sF$s!#>g+s!#>g5I!#>g$MQ;Q!#>g0lO!$e~/JO2S=t!#>g'u!sP'k!sA&v!#>g9lO1S=w!'\J$!#>g$xO2S=y!#>g~!#>gg!#cPD!$e]2kO2S=zO3S=!'cl'=|!#?UP!vi$}O3S=~!#?XR>0Q!#?X'1!$eU,kO2S>1O2S>2!#?m+JO2S>3!#?p6>4!#?pxvQ=x!#?p~!#?p:=zQ3VQ=}!#?pCv!#?pa>5!#?p0!'yd$!#Q<Y!{<Y!$eF,=|!$aWI>6!t='wQ>!$aG6>7!$eF~!$eF~!$eFX={!~-'mO2S>8O3S>9Q!$eQU>:!u$&!$eQ'>1!s{$!$eQ:>;!#Cw~iO1Q2l!$:=1!uY$<!#D/LlQ1mQ6r!$:-~!$:-B>8!~%C><f!$:-b>=!#FX,l!#FX2lQ6WO2S>>O2O2S>?!#FX1l!#FX$>@!#Ev%>>O2S>A!#>S$!s<+!so%1m!#FX%>BQ6cQ>@Q>A!sJ3!#E4-mO1S>CO2S>D!#FX$>@!#FXK>>Q>D!#FXclQ1l!#FX&lO2Q6WQ>CQ6s!#FX,>B!#FX~!#FXi={!#FXS>9!#FXi!$b~$kO2S>E!#Fb/>E!y$+!#Fb}>F!#FbJ!tq$G!#Fb/JO2S>H!#Fe-!#D%9>G!#Fe+J!'yZ%S>I!#Fe?K!#Fe6LO3S>J!#Fe<!sF$K!#Fe'>K!#Fe5M!#Fe$P!%`x%!#`g+tO2Q;XO2S>L!s<&!%Oo$2S>M!#I59tO1S>N!#FQ,>OO2S>P!#FQ~!#FQ~!#FQ,=~!#F8&>QQ;\!#EMFRQ!#EM1>3O2S>SQ;^!#E12T!#E1w>MQ>O!#E1~!#E1;}Q3VQ9[!#:-C!$x?aS>U!#E1/=t!#E1~!#E1C>Q!#A7JV!#E1,S!#A#6W!#E1~!#E1~!#E1Y~Q!#D~$X!#D~WY!#D~33!#D~@Z!#D~t!#AO-=t!#AO1=t!#AO%[!#@a$\!#AO0=t!#AO%]!#AO&[O2S>^!#AO%]!#A'+=t!#AO,_Q6cQ>]Q>^!sJ3!#A?$`!#A?%]!#A?L[Q>`!#A?b=tQ=t!#A?%=t!#A?9_!#A?~!#A?j~!#A?TX!#A?n!#?9$a!#A?0a!#A?~!#A?'b!#A?C>HO2Q;b!zb&!#>Q9>H!#@y'5y!uF$O1S>c!#@y?N!#@y6OO3S>d!#@y<!sF$e!#@y+e!#@y5Pe!%tm/!s$%g02RRS>!s~1!%r2$!t%$O2S>gQ;7Q4}Q>gQ;9!s/'>!s/'A!s/'D!s/'H!s/'L!s/'!zq$>gO!+ad&>h!%qV,>iO4S>jeQ>jg02S\S>kp,2fxQ1wg02TiS>lQ2h!s%~!s%G5}O1S>mO1!s$uS>nQ4}Q!&i6$!s/V3e!sA63FQ29O1O3S>oO3S>pO!&Of0>qQ4}Q1rQ:FO1Q4DQ:F!+>I$>r!s?6cO2S>s!s?6eO2S>t!s?6gO2S>u!s?/2^!sG&!s9,>rQ3F!s4'!t{%v!tr/wQ:IQ:~Q>ip+01LQ50Q51!%vn$Q1y!+q'-g02V7S>xQ6=Q4}!tP$;!#WL$!s4%!s=0jO1S>y!s7-kO1S>z!s7-lO1S>{!s7-mO1S>|!s7-nO1S>}!s7-oO1S>~!s7-pO1S?0!s7,5<O1S?!t_'5jQ59Q5:Q6:O2!+_{$?2!sB-TQ5VQ1iO1O2S?3!s?']!s/'e!uN'!uW+!sJ+r!tA-D!uw+5;Q5E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40RO1Q3F!y9%3!s$?S?4!sGAO3O3!&VH$WAS?5g02XHS?6!%x3%2lQ?2O4S?7Q4}Q?5Q!s@%!+k=%!+dW'?8!sE1!+iR$!sE,9!sE-!%{\+2!#^r%5~O4!sf1!+j~$jQ5c!sl$PO1O2!sJ0kQ1!+g<,g!sf?q!$di$FQ?5!$j=%?:!uq,S?;Q>m!vx$!&%t-}Q4G!s{%:wQ!&'2+!&&y'!&&h'!&&W'|!sj32!%}T&:KO1O1S?<!sw,!sJ+!u8&!sB8j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=85<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=%!&2p-!s$cS?=!&gc$;6Q5z!s/'{!s/&;=!s/'@!s/'C!s/'G!s/'K!s/'NQ3FQ;6!#B8'?>!s/'?O!#5E$!#CQ%;6O2S?@Q!&-\$!tH%5{!#35%@O1S?AO3Q??!sX&!s%&FQ2OO2S?BQ6pO2S?CQ:FO2S?DQ:HQ!s4$!s/$BQ6pQ:H!sV%!+tw$O4!~Q'O4!#5M+!s^C1iO4!$>;$!#5@'!sYC2AO4!%f'$5e!t4K`!sY+c!sYKkO4!#`h$5]!vS&DO1O3S?E!w7'FO3O9S?GQ:>Q3AQ:Eg02YOS?HQ3H!&k^$2S?I!t,$!s9+Q!sU$O4S?JO2Q1?Q?Ig02ZYS?KQ1wQ>lQ>nQ3eQ>qQ>wg02[[S?LQ1y!#AO$g02\hS?M!tr$0O2S?NQ>iO5Q!&lw&8Q?JO3dQ3fg02]HS?OQ16f0O1Q16f1O!&t~$?Q16f2O1f1f0!'6V':2f3f2O2!s/%!&|3$?P!#N-$!sI,2f1!sI%2f0O2!sc%16f3O1!sA$!,iH&?QQ?!&md$6f4O1!t$$!sB&g02]ff2!tJ%f0n20!#K}&12!s-%0i2]2b!#NM$]i2^2b!'1k$^!s+$HQ!uJ4?QpB112]!s+$^!s+$Hf0Q1<Q1zQ1GQ1yO1S?R!#nj&y!w?%!uG$!sK%!uI$Q1<Q?RO2O3dO4i2_1HpB212_S?Sf4f3!u%&L!,80,Hg02^JS?T!&=s%M!&=s-?Ug02_PS?VQ?GO1S?W!w3%HQ28!#PJ%!-=p$2`US?Xg02a^Q:Ig02bgO2S?YQ?WO2O2!'4:$?ZQ!&qR&!wJ%S?[!&q^%O!,894!ti%ckS?\!#OM+?UQ?GO4!,:'4M!,:'2!,qL%0!&q}%!u@$e0S?]!u@&^O2O1g02f3S?_Q?U!sc%g02g;S?`!sK&aO3!su$!-FM&!x'$2O2!v^/Q!vY+N!vY0bQ!vL0!us+!uj+P!z_'c!um2Q!uh0b!uh:N!uh1S?d!uk5bQ!u^%Q?_Q?b!sx'!uL9!,>4IP!tE3e!,BW'!,>4KQ4kO;S?f!,>58R!y1%gO!,C1F!wI2P!wI0h!wI=?gO3S?i!w@@h!w@/?e!v}5h!v}/h!v};!to0Q!to0jQ?Wf1!to5!v&+S!v&%kO3S?l!t{@j!y=:Q!wv3m!u>+1!u>'j!u>/j!u>9!y5JT!t=3n!y5+!x^;V!uZ%oO3S?p!xaF!vj+S!&L%-?Wf3!vg51@f6!t,%qQ?o!#3g3!va0!s{%T!wg0r!xq0n!vY+4!vY'r!vY/r!vY;!tc47!tc%s!uy&W!s5%t!toGU!to0u!xe:U!wN3v!u2+5!u2'u!u2/u!u27!xcJX!t;3w!xcDZ!uh%x!~CH!v[29!sb%y!sq&Y!s5%z!v[GX!v[0{!xL0!-'Q+8!v@'{!v@/{!v@9!t57Y!t50|!wj:Y!vU3}!tP+9!tP'|!tP/|!tP5!whJ\!t93~!whD^f!,S5J!uv5[!}P0!w&-~!uX+<Q!'0--\!vO/@0!uk-@0!uk7!uV3]!uV2@1!t7+=Q1G!#A[&!uO$]Q:7O2!#>=%h?S@2Q!s%4!sr&<7g02iBS@3Q2pQ4gO2O3S@!~[$9jO1Q@3!#Ux'!+?6,S@5O3S@6Q<7!sH$pQ!,Tb0PO2S@7O2S@8O3Q=S!sm/4HO2S@9O3Q=`!s>$!'Wa$S@:O3Q=w!s9$l!s9&;O3Q>N!s9'LQ2PQ9t!+B6%5:!#4$$!%5-'@<O2S@=O3S@>!ve&S@?!#rd+!vp$!vU3!wf+]!wf0@Q6=!wf+@!wf';!wf>!-DK1S@A!t7+>!wf3^!wf+S@BQ!t|+!zG%ef0O1Q@?Q4oQ2OQ9jQ2O!t=5_!t=3C!t=+?!t=3_!t=$S@D!t@%E!x{5Q!x`$!tG%!vU$F!xH$!x''!ws'!wh'!w]'=!v-+!w&$Df0Q8n!%9w%!w4%!u{/@B!tG9<o!tC&G!tC'S@H!tF'S@I!tI'S@J!tL'S@K!tO'S@L!wZ'4oQ1=Q@EQ1=!vO5`!vO3M!ti+@f0Q!sl+!u@$Rf0Q@Dg02j?S@NQ@DO1S@O!uM,!w3/@D!sc,!#y4\!$$Y>!#x[A!,rC-4t!,r3S>aQ!$Yc%bO!,qu>!$/,T@P!t1&=tQ!$`f%!t1$S@Q!-GE%!#GwJ!x#%!#3e$;S@Rg02kFS@S!scKHLb!si-Q4gf0O>S@T!tNKQ@4g02lSS@U!sh'O2S@VO;S@W!$1P_!#~w8!%Qo$8^f1Q7YO4S@X!$#/C!y;?!&M?%!+aW'@!'r9Z!+4{<5O6O7S@Z!$:2dg02n0S@[Q!&Kl%XO3S@\!$${G@\Q3[!u^,O7O8S@]!${WS@!wb0;!%nj,2O2f4O2S@!$v6'JQ<eQ1Lf2f3O2S@_f2O2S@`!$04$@`!'pw$!#Ye%@a!#?Q,!${E4@f0Q2L!%mb<Wp+01UO6!}J_!u,08n!+1^-@b!u'&b!,bp&O2S@cg02nSS@d!|yNQ@4Q@VQ8nQ@b!&}R,1!$0&{!$/#?c!#5w,XQ@\!#5wI!y+%!tK&!#4u$1Lf0f!vI$!xa$0Q<eQ@ef0O2S@f!#6:+!xG%!,:\-!w,0g!x-_f0OBS@h!#4fLGg02o[S@iQ@V!,qa'Q@VO1Q@bQ4c!#C\,1S@jO4S@kO2S@lO;S@mQ!#6aOQ@GQ@lQ@7f0O>!tqMHQ@U!s^%O2S@nO;!#6Ou!#6?D!#5jD!#53fQ!#5-$9m!#5-%o!#5-Ho!#5-3!#5'd!#4r3Q@_!%ZF,!~\$!'$h%@p!#4v-!#4s_Zp+01X!#4sm9!#4s0!'&A%@q!#4s+Q!#4kQHQ@nQ9nQ@qQ4H!#4d~!#4d=9m!#4d0o!#4d^Q@e!#M=-r!#4k+r!#4k$s!#4k2Q!#4Td!~^MIQ@iQ@n!#4L,nO1!wD$cQ4HO1S@tO4S@uO2S@vO;g031<S@w!xBPIQ@v!+Ck$!#4GMJg032HS@xQ@vQ2PQ!-Wa%S@yO2S@z!tY$3dS@{!tYPJQ@z!tYTKg0352S@|!sc%O2S@}!tN$6PS@~!tNPKQ@}Q@<p,3Hbuf0O?!tTMLQ!tD&7]SA0!#Z4Fm!-%x6A1!#Z4>o!#Z44SA2!#Z74fKQA0!tI>l!#OW1A3!#Ns'L!/4H-!#[j71@fNf1O2!tb&nf1O2SA4!#[s:Q@LQ4P!tR5k!tR3!#qm+K!'kn$!#PI+!#muL!t<$kO;SA6!u'3M!u'-m!u'%7!vj38O2!#S1%!sN%k!#Uu$A9!#S>+!vJ/!#R{-i2`2r!-bq$`f;!'m-$+01iO6Q4PQA6QA8g0387SA:!yiNQ4kf0g039>SA;!#Mv$@uQ4iQ@7Q4jQ@yQ1J!s%%g03:HSA<Q2Og03:eSA=Q!-3L8@bQ@jO4SA>Q@qO3!sL'fQ4gO3Q@tQ4hQ!sn$Q2OQA!-cQ%!sL&A>O2!sW+O2Q@qQ4gQA<g03<4SA?!#7[$!sa1!#IY%A@!s_%O1!s-+A>Q4fQ3AQ!s_'A@!t</O1O2!tX&!sG'!uB5O3SAA!-6$<O3SABQ@jQ4e!uK-!st%!tg'C!se3O2SADQADQ@b!#=?,!#|k$AC!tq&ADO2!#;G~!#;G;@\Q4K!$Q[-!#;<Q@f!$$v%!#:rjSAEO8g03=DSAF!y1$eQ@jg03=`!#Gj-O4O8O8!vQ~!vQ>oQ4KQ;r!vQ\sQ;y!vRpO8Q!vJ&hQ@tg03?6!'Ss,!$f@YhQ!-dH0p+01^O!'|hb4O8Q1?QA=!#4%$O3e!#`Z~!#`Z8!%2;+]O3Q4KQ7`!#`ZQ!$sn$PO2Q7u!x8'Q!,dg`!y3'7Q4jO3e!$0l&JO2SA!+YW%!#7H$O3eSAHQ!s;+1J!s;'IO=O>!#:H$fEf1g03@ISAJf1Q4}Q28Q:@!s/&!+#5+cO!+#5%AK!sB3;;!sB+L!sB320!sB+M!sz42Q1QO1!sG+N!sG4R!sB+O!sB02A!s=$Q3FQ28O1SAP!$>60Q2;Q3ff0O5O2i2a2Hr!w^$!#;n$0!$Z0&i2b4HBR!#e%$bi2c3HBR!s3$c!s9%!s2-_!s8Gi2d3Hms!s3$d!s+%i2e4__r!sG%e!tN$di2f4Hinv!s4$f!&cE$n211100001012!s/$0!#p5$_i2g3Hf!u7%g!sSEh2H!/Jx$h!sRC!s+$2!sL'0!sL-123000i2i1e!u-$ii2j4Hsok!s4$ji2k3Hf!up%ki2l3Hv!s3%li2m5Hpin!uy%mi2n4Hsc!$q1$ni2o3Hs!v$%oi2p3HR'!s3$p!-Fs-w!#Q@%pi2q2C!$9w$qf0O1Q4^Q4[Q1J!-&O/!-Nm%!s;0SAQQ!-Nm0!|&$R!sU%AQQAR!#za8!-J#$27Q!-I$8f0QAQ!-M|'4_Q4OQ4`Q!-MX%!#>K<!#A-%SQ4g!}:&5SAT!-K{LK!#I%5!t}$!-KJ9M!#|4H!s-$EQ!-K=3pf0QATg03A!#jy%!#6uw!#Zp8!&\%E!#7V?!$r5$!-r}'AU!#[gB93QAU!#Z]FQ!+i6%If!&uA$Q1HQ<xQ1If2!&h_%!#Z&4!+9B/;f>O!']k`2SAV!-K/'AT!-K/+!+91%!+5L-!']t&4|Q2OQ50g03BeSAWO3SAX!#|D'AYO3SAZQ!-FD&!+4R,!-?x$!-EY$aO4SA[!s@,2<Q66!-CJ+]O4SA\Q!+5N2!+5`'!+5r'!+6+'!+6>'!+6P'vQ5zQ;@O2SA]Q6@O3SA^O3SA_O3SA`O3SAaO3SAbO3SAcO3SAdO3SAeO3SAfO3SAgfo!#;+%6NQAY!->y'AY!->y,Ah!+:62AY!->y/AZQ5^QAfQ!->tH=!->t36QQ6UQ6ZQ!-:v1Q6\Q6^Q6bQ!-3D=6uQ6wQ6xQ!-2,B!%,{%6~Q!--54CO!,=u4:!z%S!sb-!--#YJQ!y}/i!'Pv$Aj!--#DAi!--#AAY!--#/AZQA[QAe!#4T~!#4T2!#3]-!#4=B[Q7!&ub'!%1@BAkQ2O!-41$1b!$w1&5!-8;08SAl!#3^/?!#H8`Q!+Ev$AY!$nS$Am!s4'aO2!wA6A[!wA1\QAdf2Q2FQAhQAm!sX7\!|n1dQAc!--[II!--[378Q7:Q!-+587@Q7DQ!-#IO!,a{Hp!%uz7!,a~-!,{O`7_!#~K0An!yu+!,quD!s+$!&;Vr1IQ7t!#]C$oQ!,nw~!,nwKxfzf}f~p+01Lp+01P!,nw~!,nwCAj!,nwDAi!,nwAAY!,nw/AZQ5fQAb!,nwGE!,nw27~Q80Q!,lu783Q85Q!,j{~!,j{7!,j:a88!{{2p!{{+!,e<~!,e<78@!{r%qQ!,cF~!,cFBx!{g2?!{g~!{gF!,cFCAi!,cFAAY!,cF/AZQ5hQAa!,cFIA!,cF38IQ8JQ!,`{88PQ8TQ!,\=O8WQ8YQ8ZQ!,Z~78\Q!,YO1~O2!wX~!wXF!,YOCAi!,YOAAY!,YO/AZQ5lQA`!#B:Y8dQ!,U-=zO4!vM-!#^DUI!#@8&eO2SAr!s4'kO2SAs!uP7l!uP1tQA_!+uT+!,S=-!+tI$8oQ8vQ8yQ8zQ!,NCZQ97Q!,DaZ!-'2,MO=!vJ_O4O6Q9@eQ!,D,$9CQ9DQ!,CL[9FQ!,Az0wO2SAt!toe!,A:1AY!,A:$Ah!+p#4AY!,A:/AZQ5uQA^!uH[MQ9NQ!u9a!u1,Ar!u%<u!#Gc0]Q6@!,>q2!,>[$9n!,>Pu!,=I,!,<ra9VQ!,<Yp!,;heQ!,:=D!,9vD!,8zK!&LO&!,8l~!,8lJ9`!,8P&9aQ9bQ9dQ!,7Z$!,7?$<|Q!,7&~!,7&dsfxfyp+01Cp+01K!#@g/S!s+$!+wm$U!s+$V!s+$W!s+$X!s+$Y!&jC+!,5j,AY!#Vs%u!,5j'AsQ!,5j/A!&Or-1LQAu!,5o9AYQA]!}r0!+|d-9tQ9uQ9wQ9yQ!+xK^9~Q:1Q7!#a[a!+sy'AY!+sy$!#TD7!+sy-AZ!+sy9:5Q!+ry'IQ!+rf&G!+rf4AY!+rf$Av!+rf,AvO1!#_V56>O4eQ!+ra$AZ!+ra>!+oZ/AY!#aa&WQAgO3O4SAweQAwQ!+rQ4Ai!+rQ=A]!#b[3!+r,N!#co'A[Q:=O3SAxO!%3@6Ay!+qm3AiQAyO4SAzeQAzQ!+qm1KQ:@O2SA{!+q_4J!+q_1!sJ$!#_R+K!#_R/|!+q_1A}eQA}eQ:DQA|!t7&IO3SA~eQA~Q4PQ:NQ!+livPO3SB!,kBa!tYX:]Q!+jV1PO!+jV~!+jVeLO!+jV~!+jVX!+ioO!#TM,!+gI~!+gI=AqQ!+fV~!+fVK!#TU2!+fV~!+fVc}O!+fV~!+fV~!z3$!#dW+!+d3~!+d34AoQ!+c<~!+c<Bxfz!#[P;!yy[!+c<{~!yy~!yy<Q:jQ!+ab4~O!+ab~!+abfC!vK~!vK>lQ!+_+7CO!+_+zQ!+_#'L!#@K-B1!+_#$B2!$[;$B2!+^,9B1!+_#$B!%tl%B3!sO>ZO2SB4!sO&4!sO>[O2SB5!sO&5!+_#9B1!+_#$B6!sO&6!+_#7B7eQB7eQ:vQB1Q:~O2SB8eQB8Q;1Q!+\x'M!ut-!+\x$B9eQB9Q4PQ!+\s4N!vJ0:Q;7O4SB;Q!+X$1B:Q!+X$';@!+\]$B!s'$=!sQ6;>O4SB>!s@7AO4SB?!s@7HO4SB@!s@7LO4SBA!s@7OO4SBB!#Ek$BCO2SBDO2SBEO2SBFO2SBGO2!un$WQ!+Y%ZQ;YQ!+Vn1RO3SBH!{,_!tYC!&23K;]Q!+TU1UO3SB!,t[-!#g\g!zm,!#Rh$B:!#Rh$BJ!+TU0BJ!+TU,BKO!+=g$B:!+TP-Q;!%uN0B:Q!+S}&!s1%!%tl3B;eQ4PQB=QBG!#]s/<jpB!+Sj&;jQ<!+S_YQ;lQ!+N=Z!'eQ3R!#e/`SBL!y4k!#?U>!'+bO!$~v@rQ!+M7/BM!#Ax'!'a2~!'a241IQ;yf2O2SBNQ!'`e`!+H?`}p+01Dp+01Q!}H%>!y#-!}EfSBO!+H?<B:!#nn$BP!$E:$BQ!}S,!&y6,!&_Z&BR!}X';@O!+HA4B<!&y&1B:!&#_+B<O3SBS!}q+BS!}q6=!}q%>QBFQ4PQ<4Q!+G3m<?Q!+B{-UO2SBT!w3qQ!+B{'<EQ!+@JiQ<GQ<HQ!#9:~!#9:M<JQ<KQ!#9&rQ!+8]$<RfYf1Q<!&/zD!#94$1`O2SBU!#9G-!+,PIBUO1Q!+,6=B:!+,6/!+,$1B:Q<!#9{+!++r6B>!{0%?QBE!#9{+!+'S$<nQ!+&i~!+&i/!'OOO!#73,!'}Q~!'}Q=BNQ!'{i~!'{iK}!#=<'C!#7E2!$7]qQ!'{i'!'y=<BLQBO!'<0%=7fUf1Q!'jA|!'8pO!'fqa=EQ!'fX7=F!#trg!'8CT!'af$=Kf3O2Q!'`D&!zNR!'`Ax}!zK1U!#`e`!s+$!'`>CBRQ!'_v=BQ!'_v@!#>d$!#6A'!'_h1B:Q!'_Z&!s1%!#6A4!+<5$B@QBDQ4PQ=^Q!'7Cm=dQ=eQ!#>>v!'4`$!'24s!#>>~!#>>M!'24$!#>>s!'1>$=ifYf1Q!'%7HBJ!'%7$BV!#>>/!'%7HBVO1Q!'%#=B:!'%#/!'$q1B:Q!'$c&!s1%!z{5@!z{%AQBC!y'$uQ!'#Wm>0Q>4!z{yvQ=xQ!&y?lQ>6Q>7!z{~!z{P>:Q>;!z{u!&W8$>?!z{$!&iPHB!&h]$SBW!z{0JO2SBX!&iPEBWO1Q!&i@=B:!&i@/!&i21B:Q!&h|&!s1%!z~5A!z~%B!#h:%>LQ!&h+m>RQ>T!z~x!&e`$!&c4lQ>VQ>W!z~~!z~QYQ>Z!z~|\!z~%!#N;DBXO2QBKO!&W7?BXO1Q!&W#=B:!&W#/!&Vq1B:Q!&Vc&!s1%!z`5B!&Vc4Q>!si1!&Uj%!&VQ&B<Q!&VQ4!&Uw+SBYO4SBZeQBZQ!&Up+!&5q%!&RiF!s/+!&Rc-SB[Q!&Q@0!s4/!&RI/!&R>0>uQ!&Q[+SB\!&QY%BYp+01OQ50QAW!#kT$!&QY1Q!&QTE!&QL'!&QD'!&Q<'!&Q4'!&Q+'!&P|'!&Pt'!&Pl'!&PY'!&PI=5k!s/'!&P@-CO1Q?4O3SB]O3!s$AQ!&KN%!&MF'!&M0'9Q!&K>&SB^Q5}Q?!&@b&!&@}'!&@k+!&@},!&@K$SB_!t,+!&@>0;@O4Q?AO3QB_Q?FO9SB`QAyQ3AQ!&<G3!s@$O4SBaO!&<G%Q!&<B1B[QB\Q!&<=,Q?NQBY!&<,/Ba!&<,$Q!&8D<!&0A-!#q?-bQ?VQB`O1SBc!&8:7Q?XQ?YQBcO2!&7~&BdQ!&0X@BbQB`!&0X>BbQ?]!tE&e!%tH&B!&4_'`!sA&fO!&75NQ!uO0gQ!uG0BdQ!&2j+kO3SBh!u8@g!u80m!u85gQ!u0-g!s]'!u$9!%$zIS!%H-1Bi!&6iUATO;SBj!%%T8Uf1O2SBkO!%~eF!v}2S!v}0l!v}=!t,3!vz4l!vz/Bi!vz5l!vz/l!vz;!tl0T!tl0mQBc!&6f,BdQ!&3p0!ta4m!x]0!&2V+!&61&Bm!ta/m!ta9!xUJW!xU3!&61+!w~5!&/M2O!&5zAV!#}'-Bc!&5z,!wi,qQ!&0KHW!vr0o!w|0!&5q4Bo!vA/o!vA;!tZ2sQ!&2r2!tZ9X!tZ0p!wu0!&2#+!&5A&Bp!tZ/p!tZ7!wsJ[!ws3q!ws>!&--%!&0WK!v$0!&55&!1I15!v19[!v10r!we0q!v1+!&52&Br!v1/r!v19!t57\!t50s!w@0!&2=+!&4o&Bs!t5/s!t55!w>?@C!v{Da!&4T]^!|&0!u=,!&%7,!&4T0_!uq0t!uP/t!uP7!st%!&&i+!&493`!&/Q'!&+b,6!&,d:SBu!t%&SBv!&1p2!t42!u&+`!u&0w!&1p,B!#5D'^O!&1p<a!{W3x!t7+!&1p3a!&1p+ByQ!t|+!wc%!&1p$Bv!&1p@!1N{1SBz!t=+!&1p3b!%Zy$B{!t@%|!vb-F!&1HX!uS0By!sw-G!&0v'B}!&0v'B~!wa+C!%_U'!%\k$B|Q!&0v6c!%?e2!t<&@f0Q!si+!tk$Rf0QB{Q@NQB{O1!tp,!v-/B{!s[,Q@PQ!&,P+@RQ@TQ!&'Dw!&'4br!#kn8!&$XcBNQ!&#if!%qtb@cQ@hQ@mQ!%l2QGQ@l!%jWRB}Q@xQ@lQ@yO2SC1O;Q!%kuPB}QC1!tDT~Q@|!s^%O2SC2O;Q!%kkPB~QC2!%kkXC0Q!t?$!%kf7!%k@$BjQ!%jo7H!%jo5!%g0,I!%jT4!#9j11@fKf1O2Q!%jH=C0Q!%jH'!%j,,H!$az$C!t+/!uiNATO;SC3!t\3J!t\%!%iy2C4!%iy'!%il9I!#3t3`f8!%if2C3QC4Q!%iaJ!w_$QATf0Q!%i\'kQ!%Nf$4g!%i\-!%g5&=QAAQ!%fW$@j!%h|5!%f=8A@!%f4$AEO8!%ZL%@jO2!%]v+kQAS!%Zh+4gO!&dV&!tW$O3eQAHQ!%ZS/Bf1Q!%ZN6!%Z;'!%Z$'!%Ym'!%YU'AOQ!%X~0!%X|-!vx$!%Xv1pB!%X71!%XgFd!s+-!%XF%!s+$f!%W=Gg!sLH!%X1c!tl$i!s+$j!s+$!%X0$l!s+$m!s+$!+E#$o!s+$!%WO-AV!%WO+r2C!vW%rf0O1QAR!%Up1!%Uj6!%U_&C5!%U_LJ!%U_QL!%U_P!%PS9G!%PS%4!0t>2JQ!0sR%C6QAWO3SC7!#C<'C8O3SC9!%Ph5!%PW-3e!%PW3C:!%Oe$C;O3SC<O3SC=fmQ!%#<'C8!%OB'C8!%OB,C>!$nj2C8!%OB/C9Q5^QC<!%OBI;!%OB~!%OBYAO!%OB~!%OBKHQ!xW/?Q5TO2!%O?DC?!%O?AC8!%O?/C9QA[QC!&92YQAkQ!%M?1=O!%M?fC8!%M?$C@!s4'!%M?5C8!%M?/C9Q!{=$f0Q1IQC@QC>!sX6C:!sX0!$z@{!v30}O!-oHjC8!$zM$C@!uR6!$zM-C9!$zMEG!$zM'E!$zM4C8!$zM$CA!$zM,CA!$zM4C8!$zM/C9!$zM0!$x+/C8!#4F&WQC=O3O4SCBeQCB!$z?5C?!$z?=C:Q!$yJ&SCC!$y<3C?QCCO4SCDeQC!-$?$!$y<,I!$y<$CE!$y<4H!$y<1!sJ$!}L,I!}L0F!$y<1CGeQCGeQ:DQCF!t7&IO3SCHeQCHQ!$y<$!#};/JO2SCI!%j|%:LO2SC!s9$KQ:Z!$[/$!$yepNO!$di~!$di;!$yb3!tVb!$h3$!vD$!s/$IQCJg03CmQ2OQ1Ig03D[!s1+EPO3Q1JO4Q3AQ3Bg03F5!'?;$!$s;~!-PV~!-PV>!$>{>!,K^4!-eb5!$saM!-Zof!,#4:f!%nCF!&IR,!%:yd!0Q3,!-eb+!$K$~!$K$;7xQ98Q1Hf8Q1I!&Xr$O2Q9b!-el$:hO2Q!-eO<!#X8?!$K`TK!$vySvfxf{!$az$J!~J%!$}tf!$vy{|O!$vy~!$vyO|O!$vy~!$vyfAO!$vy~!$vyRAO!$vy~!$vy$J!#>0/L!$vy$CM!$u,$CM!$v#9CL!$vy$CN!sO&N!sO>ZO2SCO!sO&O!sO>[O2SCP!sO&P!$vy9CL!$vy$C!06P%CQ!$vy7CReQCReQ:vQCL!$vy$CSeQCS!$vy/K!ut-!$vy$CTeQCTQ!$vy7L!vJ0UQ!-QL45yO3SCV!$vm$CWO4SCXQ!$u]1CU!$v9$CY!s@7LO4SCZ!s@7OO4SC[!#Bh%!ux$]!#Ay$=]!$v&\!$LF%!'z7`C^!$<Lk!$uu4SO3SC_!tn-!$<\eO!$uu3CU!$uu$C`!$L?$CaO2SCb!$DE%C`!$u{,Cc!$u{%CUQCV!$kI5CW!$kI1CU!$kI+CWO3SCd!$<E$CUQCd!$<E4CXeQ4PQCYQC]Q!$S|x!$kI+!~N$e!v~qQ!$T1@!yFn!$Ri$!y6s!$Ri+W!$RiB!y:/!$RVICa!$RV@CU!$RV>CU!$RV'!s1%!yU5Y!yU%ZQC\Q!$RVy!yHx!$RVy!%J]~!$RVR!zht!$RV'W!$RVKC`!$RV$C!,j,+C`!$RV$Cg!$RVECf!$RV@CU!$RV>CU!$RV'!s1%!z~5Z!z~%[!$RV}!z~w!$RVz!z~~!z~OYQ>Z!z~|\!z~%!$RVDCgO2QCcO!$RV?Cg!$RV@CU!$RV>CU!$RV'!s1%!z`5[!$RV-!$RP/CUQ!$R5$CWQ>hO3SChO4SCieQCi!$R/L3eQ>o!#a5&jQ!$Qq0>vO3SCk!$L4%Chp+01MQC6!$QA~!$QAfa!tQ,5A!'xC/BO1Q!$Q8`!'u\,O3SCl!$Q=/CVQ?>O3Q?AQ?>Q?EO9SCmQCC!$PX7!s@$O4SCnO!$PX9CjQCk!$PX0MQ2OQC6O2QCh!$P`/Cn!$P`MN!#J~/oQ?VQCmO1SCp!$P`>CpO!$P`'CqQ!'^T@CoQCm!$?^+!'^94CoQ?]!tE&r!$;8&C!$E\&?`!sA&sO!$P`NO!uO0tQ!uG0CqQ!$La'!#i6$Q!$C@DCt!u>/!#z},O!$8w9!uV+tQ!uN-!$?d&!uF:!#|A>?m!$PcUC5O;SCu!#|X%!']00O!$PLGQ!vi0v!vi4!$T=@Cv!xm0!$T=4Cv!v=/v!v=;!ta0R!ta0wQCp!$PA,!xL+!$#7'T!xLFw!xL:R!xL:!$Pm&Cw!u5/w!u59!xD@v!xD+!wm+!$PR+tO!$PROT!#V\-Cp!$PR,!{Z,qQ!']TJ!w'/x!x50!']9+!$PR&Cx!u~/x!u~;!tZ2!'_<&X!$MPJV!tc0y!w{:V!w{:!$Ps&Cy!t{/y!t{7!wy@}!wy>!uG%[!$PXN!v-,y!$SZIY!u}0z!wb0!']1+!$PO&Cz!ue/z!ue9!t57Z!t50{!w4:Z!w4:!$Pg&C{!tM/{!tM5!$Pg?1!w2D_!$Pg]\!|?0!uU,!'YU,!$Pg0]!v10|!uP/|!uP7!st%!'V=+=!'V=-!sW&!$Kv&C!$Kv+C!$Kv+D!$>=&SD1!$PY2!s~/!tt/^!tt/D2!$PY,D!tC'Cl!tt4!$SS+>Q@EQ!tG+!vx%!$O|$D1!'WE5!$R1,?f0!s_/!'W&'Q!'Vu8>Q@D!sV,!$M04!$HhN!uO%p,2ds!$GORC}Q@x!s`%@yO2SD3!$HoSC}QD3!tFT~Q@|!s^%O2SD4!$HoSC~QD4!$HoXD0Q!t?$!'5WHg!$<s9!}K;i!}KGfD!'5Q@!2},1SD!#3c+E!$I{4!tY21@fGf!'3L+!2}L?QD!$J+,!tO-e!#519D!$1q$D!$JDVD!#Bs%D!'5K3F!t}-g!t}5SD7!'5H1eQ:7O2!}>,!v>/!}>4`f5!$JW'c!$JW$D6QD7!$JWK!yG$QC5!$JW,!$Ci,!$Cs5!s0,!$Js-3AQA=!'1u-Q!$J-$!sr6O3eQ7EQ!$<B$!s~6!$JB6>!$JBN!$J0+!$J+e!$Il~!$Il~!$Il3!$If+g03F[!xY&!#\?W!&h7W!$,~E!0_+'SD8!$,;'D!&t}G!&h7$JO2!&u+%JO!%`V/!$>f/:O!$>fc!tG$rf0O1i2s1si2t1ln200112s01021112t!s'$!sZ$!2_,$qf0O1!sL?i2u3Hh!x<%ui2v3R!s3&v!s+$!zO%vi2w3Cp!0{i$wi2x5C594!yE%x!y?+0!ye9i2y5C593!u7%y!yn7!sU1z3C1!sS%z!sSE{3C!tW&{!sS=i2|1!+d\$|i2}3_H!1XT$}i2~2M!$1o$~!t9D302MSpB0130!sRE13_H3!sS$1!sSE23_H2!sS$2!sSE33_H1!sS$3!sSE43_H!s3$34!sSE52_H!sR$5!#3$>!vc$366USTRM8pB2136i37!s6%1!s6$7i385UWIN!s5%8i394UPB!s4%9i3:3US!s3%:i3;3US!sm%;i3<5Hpend!tT$<i3=3Hb!z3$3=!y|D3>3Hbv!sS$>!sS?!{;%0135i3?2HD!s2$?!v<E@3HPB!sS$@!sSEA3HS'!sS$A!zT>3B3HL'!ur$Bi3C2P!xF%Ci3D3P1!w~%Di3E4reg!~,$3Eo").
Qed.

End WalkBW.

Theorem bi_windup_run6u_ok : bi_windup_run6u.
Proof.
  unfold bi_windup_run6u, A6U_BI_WINDUP'. intros F mem0 mem S p PBL ds ra regs HL Hbu Hret HB HI HR HU P10 P1.
  replace (zw AddrU.f_bi_windup) with ((waddr! AddrU.f_bi_windup) : word) by (apply bv_eq; reflexivity).
  exact (bi_windup_run F mem0 mem S p PBL ds ra Hret HL Hbu HB HI HR HU regs P10 P1).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma arr_fill_nat_S : forall {A} k (a : parr A) ofs v,
  arr_fill_nat a ofs (S k) v = arr_set (arr_fill_nat a ofs k v) (ofs + Z.of_nat k) v.
Proof.
  induction k as [|k IH]; intros a ofs v.
  - cbn [arr_fill_nat]. rewrite Z.add_0_r. reflexivity.
  - cbn [arr_fill_nat] in *. rewrite (IH (arr_set a ofs v) (ofs + 1) v). f_equal. lia.
Qed.

Definition zst (s : deflate_state) (t : tree_id) (k : nat) : deflate_state :=
  set_tree_fc s t (arr_fill_nat (tree_fc s t) 0 k 0).

Lemma zst_0 : forall s t, zst s t 0 = s.
Proof. intros s [| |]; destruct s; reflexivity. Qed.

Lemma zst_S : forall s t k,
  set_tree_fc (zst s t k) t (arr_set (tree_fc (zst s t k) t) (Z.of_nat k) (wrap16 0)) = zst s t (S k).
Proof.
  intros s t k. unfold zst. rewrite tree_fc_set_tree_fc, set_tree_fc_twice.
  rewrite arr_fill_nat_S. change (wrap16 0) with 0. rewrite Z.add_0_l. reflexivity.
Qed.

Lemma zst_S' : forall s t k i, i = Z.of_nat k ->
  set_tree_fc (zst s t k) t (arr_set (tree_fc (zst s t k) t) i (wrap16 0)) = zst s t (S k).
Proof. intros s t k i ->. apply zst_S. Qed.

Lemma set_sym_next_tree_fc : forall s v a,
  set_tree_fc (set_sym_next s v) TL a = set_sym_next (set_tree_fc s TL a) v.
Proof. intros. destruct s; reflexivity. Qed.
Lemma tree_fc_set_sym_next : forall s v t, tree_fc (set_sym_next s v) t = tree_fc s t.
Proof. intros s v [| |]; reflexivity. Qed.
Lemma set_sym_next_opt_len : forall s a b,
  set_opt_len (set_sym_next s a) b = set_sym_next (set_opt_len s b) a.
Proof. intros. destruct s; reflexivity. Qed.
Lemma set_sym_next_static_len : forall s a b,
  set_static_len (set_sym_next s a) b = set_sym_next (set_static_len s b) a.
Proof. intros. destruct s; reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma init_block_eq6u : forall s,
  init_block s =
    let s3 := zst (zst (zst s TL 286) TD 30) TB 19 in
    set_matches (set_static_len (set_opt_len (set_sym_next
      (set_tree_fc s3 TL (arr_set (tree_fc s3 TL) 256 (wrap16 1))) 0) 0) 0) 0.
Proof.
  intros s. cbv zeta.
  rewrite set_sym_next_opt_len, set_sym_next_static_len.
  unfold init_block, set_Freq, zst, arr_fill. cbn [set_tree_fc tree_fc].
  change (Z.to_nat L_CODES) with 286%nat. change (Z.to_nat D_CODES) with 30%nat.
  change (Z.to_nat BL_CODES) with 19%nat. change END_BLOCK with 256.
  match goal with |- ?a = ?b => constr_eq a b end.
  reflexivity.
Qed.

Lemma tr_init_eq6 : forall s, tr_init s = init_block (set_bi_valid (set_bi_buf s 0) 0).
Proof. intros s. unfold tr_init. cbv zeta. match goal with |- ?a = ?b => constr_eq a b end. reflexivity. Qed.

Section WalkIB.
Variables (F : franges) (mem0 : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ra : word).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HFS : sub_franges F S dsl_SIZE.
Hypothesis HUB : UBT S p.

(* [comment removed for export] *)
Definition iC : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_init_block + 0x2c)); (addr! (AddrU.f_init_block + 0x40))] [].
Definition iVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 600)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption | lia
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; f_equal; lia end
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto ].

Local Ltac irun fuel pins dirs pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in iVB in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs iC fuel dirs NoReads pinsv vbv NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Definition IREGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw (S + 5900) /\ getr R 12 = zw (S + 212) /\ getr R 13 = zw (S + 2504)
  /\ getr R 15 = zw (Z.lxor (S + 212) (-1)) /\ getr R 16 = zw 1144 /\ getr R 1 = ra.
Definition IPINS : list (Z * expr) :=
  [(10, EVar 32); (11, EAdd (EVar 32) (ELit 5900)); (12, EAdd (EVar 32) (ELit 212)); (13, EAdd (EVar 32) (ELit 2504));
   (15, EXor (EAdd (EVar 32) (ELit 212)) (ELit (-1))); (16, ELit 1144)].

Local Ltac lreg HR :=
  let A := fresh "A" in
  lazymatch goal with |- getr ?R ?r = _ =>
    symex_reg HR r as A; rewrite A; first [reflexivity | assumption | f_equal; lia | rewrite zw_u; reflexivity]
  end.
Local Ltac ltregs HR := unfold IREGS; repeat split; lreg HR.

(* [comment removed for export] *)
Local Ltac kof o :=
  lazymatch o with
  | 2904 => constr:(37%nat) | 2920 => constr:(39%nat) | 2928 => constr:(40%nat)
  | 2944 => constr:(42%nat) | 2952 => constr:(43%nat) | 2968 => constr:(45%nat)
  | 5936 => constr:(56%nat) | 5940 => constr:(57%nat)
  end.

(* [comment removed for export] *)
Local Ltac fw_tower Hf M :=
  lazymatch M with
  | wbytes ?M1 (zw (S + 5944)) (Z_to_le_bytes 4 ?v) =>
      (* 1.4: _tr_init zeroes bi_used (`sw zero,8(a1)`, S + 5944), a gap of dsl_layout *)
      fw_tower Hf M1;
      lazymatch goal with
      | H1 : fields s6u_segs M1 S dsl_layout ?vs |- _ =>
          let H2 := fresh "HF" in
          pose proof (DSLayout.fields_write_gap s6u_segs M1 S dsl_layout vs dsl_SIZE 5944 (Z_to_le_bytes 4 v) H1
                        dsl_layout_within ltac:(rewrite length_Z_to_le_bytes; vm_compute; reflexivity)
                        ltac:(lia) ltac:(unfold dsl_SIZE; lia) ltac:(lia)
                        ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia)) as H2;
          clear H1
      end
  | wbytes ?M1 (zw (S + ?o)) (Z_to_le_bytes ?w ?v) =>
      fw_tower Hf M1;
      lazymatch goal with
      | H1 : fields s6u_segs M1 S dsl_layout ?vs |- _ =>
          let k := kof o in
          let H2 := fresh "HF" in
          pose proof (fields_write_field s6u_segs M1 S dsl_layout vs dsl_SIZE k o w v H1 eq_refl
                        ltac:(vm_compute; reflexivity) dsl_layout_within ltac:(lia) ltac:(unfold dsl_SIZE; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HF" in pose proof Hf as H
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ti_pro : forall regs m ds,
  BRi6u F mem0 S p PBL m ds ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_init) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_init_block + 0x2c)) : word) m1 s6u_rom)
    /\ BRm m1 (set_bi_valid (set_bi_buf ds 0) 0)
    /\ IREGS R /\ getr R 14 = zw 0
    /\ (forall r : reg, reg_in r TI_CLOB6u = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TrSmall6u ()) [] "#1Ezp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g00?TS1>Q!ss&8!sP%?O1S1@pB1000S1Ag01G4g03Gkp,1Fp,4mem0p,1Sp,1pp,3PBLf1f0O7g003LS1B!t$%3fS1Cf3g004hS1DQ!u/$5KS1E!tu$!uB$FO1S1Gg005iS1Hg006ES1IQ15Q1GO2dO3O2g006hS1Jp,1SO1O3Q!t-$Q1Cf4Q!s|$Q1E!uk$Q1HQ!sb&!s7%!sg&p,2raO3p,3HLbg007m!u=%!u6/O4g0090S1KQ1Kg009KS1Lg009gS1M!tH$2S1NQ!s:$:ES1Op,1Sg00:bS1PO2S1Qg00;kS1RQ!uU&!wL&S!s6$1!s%1!sB&TO1S1U!s2%VO1S1WO2S1XO2O2S1YQ!tZ$Q1LQ1Mg00<HS1Zp,1pO1O2S1[!s?$OQ!s:'!u=&2S1\Q1XO2S1]O2S1^!uE%=VS1_!sX$Q!sX+O2!s7$\!uT%O2S1`!sS%>0S1ap,1FQ!u]%!uH'2Q!wu%bO1S1c!sg%E!yJ$S1dO3!t{$!s^:!s%%!us%!s2/!xr$e!ux%fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1l!sK%mO2S1nQ1S!t>A1Q1jO1!s$%S1oO2S1p!sE$!{{$qO3!s`+!v]13O2!v%%rO2S1sO2S1tg00?:S1uQ1=!s%$uQ1A!s%$Kg00@6S1vg00A:S1wg00BGS1xp,2fxf9!z\$;!td11!s/7!s%2!tr$y!u1%z!u<'!s$5S1{Q1HO3S1|f8g00CIS1}O5Q!tN'1!tN72!s%=c!t9?~!t9%20f0Q1}O5S2!}@$Kg00DUS22Q1w!x]7!t451!s/1!{s+23O1S24O1S25!tI026O1S27!t_228!yt9!sO59!tf:1Q26!sR1O1S2:!#58<0g0352S2;g032HS2<f7Q1MO2!s'$O;!v'$3I6S2=f1O1!z\$!#4W&1!#4W,2Q1TO!sG$!vo$>O2Q1JQ1MO1O3S2?Q16Q15O1S2@Q1Bg00FkS2Ag00GKS2B!tS$JNS2CO2g00IhS2DO3S2E!t:,3f1O2S2FQ1Cf;f1O2O3!#7o$i201rpB1120!{L%O2i212m1pB0121O2i221R!s3$2O2f0Q1YQ1t!u>$^Q1sQ!{h7Q1v!xh$!z1&=Q1|f<!y7$Q!y7&Q!y2%28Q29Q!v}@Q2;Q2<f;!vs2Q!vn,2?Q2@Q!uc+!uZ%?!uZ/!uU1!uO'!uJ/!uA%KQ1`Q1r!uJGAQ1|f@!uJa?!uJRC!x2%G!uMM`Q1rg00PK!tP-HUBO3!y[%QWS2Hg00R5S2I!#6&$dO2S2!z7$3g00RU!s_3g00NSS2KQ!#;F&g00Sa!t,4!sG$!#9J,g00Tn!sL9g00V<S2L!sQ-WE!sQ<XTS2M!sQ-Y[!uQ6Q2HQ2IQ!sO'!uL&N!uL$!x9$ug02BkS2OQ!s%0HQ2HO2S2P!s-&Q!s-&R!s-&S!s-&TQ2Tg03K]S2UQ1wfH!#>5$3LbS2Vg03MmS2WfG!td%1Sf0O4O5i231d!wc$3O2!#5z$]<S2XQ1w!sQ$SfFO4!s>%^GS2YfF!xy$g00g:S2Z!sM$!vp+!#@Z&g00f<S2[g00f[S2\!#:Q&g00h>S2]Q!xN$iQS2^fFO1O2O7!#41%2Hg03O:S2_!un$!sE&!#;7&!tG%`iS2`!{--fG!s@'b1S2a!u,%Q1P!{e&a!to-!so,<g00c6S2b!{2$@!sq'0!u3$cOS2cQ1?O1S2dO3O1S2eQ!sQ'fI!{u$!s?%!#4\&41x!{^$4!{^'!s$%!}jGKQ1|fJ!}jaI!}jRM!#46MEQ1uQ!ys$Q!yn%J!v~$2VQ2WfI!yd1!y_,!sY1K!sY-J!sY7!tx$X!sQ+fJ!z3$Q2YfJ!u=&!z%$K!z%4Q2[Q!yw,Q!yr$Q2^fJ!ym2Q!yh+J!yh2Q!yc1K!yM+K!y^3K!y^7Q!y1/M!y14!y+[OQ1|fN!y+aM!y+RQ!y+M!sJ%f0!xQ,M!xQ-L!xQ1!xK,N!s;$M!xK+M!xK/N!xKLM!xK<M!xKAN!x:+N!xK3N!xKDP!xKJ!uc'O!uc$N!uc+N!uc/O!ucLN!uc<N!ucAO!uR+O!uc3O!ucDQ!ucF!{-GSQ1|fR!{-aQ!{-RU!#BDO!ws%Q!ws$P!ws+Q!ws/R!wsLQ!ws<Q!wsAR!wb+R!ws3R!wsDT!wsH!uN$R!uN/S!uNLR!uN<R!uNAS!u=+S!uN3S!uNDU!uND!zAGWQ1|fV!zAaU!zARY!zAQYfT!w^/V!w^LU!w^<U!w^AV!wM+V!w^3V!w^DX!w^F!uB'W!uBLV!uB<V!uBAW!u1+W!uB3W!uBDY!uBB!yxG[Q1|fZ!yxaY!yxR]!yxQ!wR$Y!wRLX!wR<Y!wRAZ!wA+Z!wR3Z!wRD\!wRD!t]4Z!t]A[!tL+[!t]3[!t]D]!t]@!y/G_Q1|f^!y/a]!y/Ra!#VbP!vm1\!vmA^!v\+^!vm3^!vmD`!vmB!t;3_!t&+_!t;3_!t;Da!t;>!x$GcQ1|fb!x$aa!x$Re!~1Q!vK0a!v:+b!vK3b!vKDd!vK@!sk$c!s|3c!s|De!s|<!wGGgQ1|ff!wGae!wGRi!wGQafe!v43f!v4Dh!v4>!si$g!siDi!si:!vuGkQ1|fj!vuai!vuRm!vuSi!uyDl!uy:f5Q2afk!w]+g01Q9S2fg01QZS2gg01RcS2hQ1wflg01SjS2ifmg01ToQ2Hg01ULS2jQ2H!si$!s0$Q1Mg010?S2kQ2HO1O3O3S2lg03BeS2mO3S2ng01UlS2og01W0S2pO4S2qO3S2rg01X5S2sQ2Dg01aAg01[9S2tQ2[!s%~2!#=m$O1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3Eg01\BS3FQ1MO1O4S3G!w9$gQ!vN'Y>g01Z0Q1E!#q5+Q3EO2S3HQ!s^-I!s^&3IQ2kQ2gO1O3S3JO3S3Kg00lES3L!y'%dO2S3MQ1N!#zK$!s7&!s4'2J!#X&&!s+%S3Og00m6S3PQ1SQ1WO2S3Q!#go&SO2S3R!so'WO2!s?'X!sl'S3S!s/'T!sN'!s\$Ug00m^S3Vg00n:S3W!t,%f1O3pB0000i252Ha!{~$5S3XQ3UQ3V!si'X!tt-!sF$YQ3L!#h$13Z!uJ'!#hh'Q!u^,N!u^3[f2g00n^S3\g00o8S3]g00o^!u%'O2Q3ReS3^O1S3_Q3SQ2HQ2kg010_S3`O1g011KS3aQ!s3'kS3bQ2Hf1O2S3cg012IS3d!|Q$g012gS3eg013KS3f!s;'46S3gg014US3hQ3hg0155S3ig0169S3jQ!sQ&Q3gQ!sG$Q!sB%]S3k!}u%7HS3l!}k%O2S3mg019US3ng018RS3o!sA$3O2S3pO4g0195S3qO7Q2cQ3hO1g027;!t47Q!tK9Q!tF$Q3pg01AbQ3mO4Q3qO7O6O8g01:_!s[,iO2S3rg01;Af0f2Q3\Q2Ag01<3S3sO2S3tQ1B!s9&Sf0f!w8$sO3dg01=?!uI%f1O3O4S3ui264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#v<$9!x$$KQ1Mf0O2!#D0$f1Q!#pk$27_!y-/!yv$9f0p,1Sf_O2i2:7__arith!t$$:i2;7__sat13!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=!sN'>!s=&4!s7$>!#8'%!x4$j7S3vQ2q!~I$Q!s1&!~L&2S3wO3O1eQ!#7m%!sC$GO4eQ2fQ2gQ2rQ3IQ3JfZ!#F\%!sf&HO2Q3wO3!s_1IO4eS3x!sb0!#3I%Q3xg02>!#4?$rO2O6O6O6g02?KS3y!si+!#4$%GQ3K!wd%zeQ3zg02@S!s`$!t;$mQ2ifnQ2nQ2oQ2pO4S3{O3!#4d,!s/2G!#4v+O3O3S3|f0O4Q!tE%mQ3{Q3|O4S3}eQ3}g01BgS3~!#<d%1Cfo!#}[&G!#}Q$40O2S41Q!$3`,3VfkQ1H!#^0$!s_%!sG$!vM$ifo!tz/42!wP$!s^&O2S43eQ43eg02AbQ42fo!u-$O!x+$2CKS44O2S45g02DTS46Q2HQ44Q1GQ3EO4Q2kQ45O1O3S47O3S48eQ48Q3~!tX$NQ2!#k@%!$%A1!s%~!s%g:!$'#2!s$~!s$&S49O1S4:O2S4;!#R}%!$6C%!#5V$4<!#:0&!vj/!$1H'y!su3=O2S4>O2S4?!xV$!wZ$NQ4;Q3MQ3OQ3QQ3TQ3XQ3YQ3ZQ3[Q3_Q3Sp-0!#8\$Q3`O1Q!#8R%Q3cQ!#8>%Q3e!#7a95US4@!#6oUmg017kS4AQ3p!#6r%S4Bg01=^S4C!s`7f3O6S4DO7S4E!#8=&Q4BO8Q3rQ3u!#6H$!#6<$!#63$!#6'$i2?4__p!#69$?S4F!uc&!w/'f!|h$Gf1O2S4H!s:&1!#=6/9!s+$?S4If0!$:h$!{F8!$3''f!wS%J!wb1KO2!$;3$4Lp,1SfmO!#6p$:!#6N$!#6k$!#6`-!#6U%!x$xQ!w{:4D!w~@g01>BS4M!#;z$Q!#=@$4KO2S4NO3S4OQ4Ag01:<S4P!sJ$!#=a$SO2S4QQ10Q1V!#3=$R!xb+SO7S4T!x?+!#==AQ3n!tD':O2!#=C&!xqB!xi%!xf+f1!x3%f0Q!w[-UO2S4VQ2Kf1!t&$!xn5f0Q1N!x%OO4Q3~Q!}A$!s/$<Q4>g03Cm!tV$Lg03D[!s1+EPO3Q1MO4Q3\Q3]g03F5!uX$1HO4!#83%!$B?'2E4S4WQ2ifp!#85/XQ3DO2S4Y!#FI$4Y!vE%!#3`04WQ4XQ2[Q3DO1S4ZO2S4[!sW&[Q4=!#DZ$VO2O2S4\eQ4\eg02F9!s\$jQ2Og022YS4]Q2HO2S4^Q46Q!s4$Q3DQ4:O4S4_Q2jQ!s@/4ZQ4=O4S4`Q2kQ4^O1S4aO3O3S4bO2S4ceQ4cQ1HQ3VeQ3Veg02GCQ2ifq!uW-Q4aO2S4deQ4dQ3~g02HMS4eQ1wfqQ2ifr!v'0fQ46g02IVS4g!#Bv$eNS4hQ3E!#6M9!s+%!$Ch$4i!#6Z2j!s\-!sY%iO1S4k!sH,lO3S4mQ2DO4S4nO4S4oQ1KQ!to'!t_$Q!tZ$Q!tU%!sz0!t^-4!t$$pO1S4q!tQ/rO3S4sQ3sO4S4tO4S4u!t/A!u^2!st1v!#4p5!tC%w!sM/xO3S4y!tC&zO4S4{!uLBx!tF4wO1S4|!sz,}O3S4~!sz%50O4S51!u?N!s%%gO1S52O1S53!t#+54!tI352!uB-55O3S56!tF&7O4S58!tFA55!tI4h!sw/9O3S5:!sw&;O4S5<!u?ElO1S5=!t#3!#8~-S5>O3S5?!t#&@O4S5A!t#Bm!sw'1Q1!zS&S5BO3S5C!sm&DO4S5E!smBo!tf0!{E-5FO3S5G!sr&HO4S5I!v[BFQ!{z$5J!s[&KO4S5L!#EX$5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5T!#@P%!#AG$!#<d$4jO2S5UO2S5V!#<{,4lO2Q1RQ!#=-%:O1S5WO2S5XO2S5Y!#<4zE!#:WImQ4AQ!#;~2!u@$ZO3S5[!#;U&5\!#:kHS5]!u'&!#@B&Q1Of1!sz&^O2S5_!#@P55`f0Q!#?f%oO3S5a!#:fFS5b!v^=PQ1SQ!w1%cQ!#YC'5!#YC+5!#YC+5d!s/'e!#X^%!#Y-$5!#Y-,!#Y$%5f!#Y$/5!#Y$25gf1Q3^O1S5hQ5df5!s3&i!x=`!#?nI!x73lO2S5jO3!xS$P!s9$QQ1;O3S5k!xH+l!#@5O4!{C&f1!{A%!{-%m!#?|>rO3S5n!x?%i2@!#TL%5!s7$@!xD-!xP6!sJ%i2A!s[&!tl%A!#?]%!yu&Q3vQ4f!#`L$5o!z%&pO2S5q!tz%Q5o!t{/rO2eg02J]S5s!~|$mO2eQ2Ap-0g02KcS5t!#35&nO3g02L@S5u!#3S&g02MES5v!sI-S5wO4Q!ss%5wO2n010!s#$20101eQ4oeQ3~Q4uQ5T!#QD%!#3&0r!tj&!#AG%LQ4j!s;$S5x!#ZZ&2MbS5y!tS%1JQ5UO1S5zQ2{O4Q3sO3S5{O2!{t<5cQ5eQ5fQ5gQ!zV$Q!zO$Q!#HqoBQ4SO7S5|!#Lt+!sP95\!{,Q!v$$}!{,%!zw+!#H,DQ!#Md$4GQ4UO2S5!w?%_!z~,!w=,!#]'5rO2S60!zt%!ziM!z^%Q3~Q5xQ5{!#8,@!wB3g01CcS61!v6&!wL'!vI?5Z!v3$}!v3&!v/;Q5xf!uB/!#6Q;g02NbS62!z#%5UQ2{Q!#6d=!yn:!#5?~!#5?,5[!#O/&dO2S63O3S64!y;1!#:SH65!#541Q5^!s{$!#8-2!#:N&66Q!#5$&!xf-!y2Hg01mJS67g02P2S68!#pa&Q2{O!$gs$!$kO&!uK$9g01oDS6:!#Kv%68g01lGS6;Q1Lg02PLS6<!sj+!sb'3\!v5$!$l0&S6=Q2{Q1d!s?'!t%$>O<!z^QQ!zYP!wa&!tR,?Q4AQ63!ziC69!ziIO4S6@Q1<!#61%5Ug02=5S6AQ1;f0O2S6B!#>&$6B!x@$UQ6;Q2{O1S6CO2S6DO2O2f7f1g02PnS6E!so+Q!sj%!u'$FO2S6G!sm$FQ6DO2S6H!#7M$!s<+!t'%!vr%IO2O2S6Jg01n5S6!sL$6H!sR32Hf!#?6$4Q1dO1S6LO2S6MO2g01oiS6NQ6GO1Q6:!|T$HQ2K!sY/!s4$!xz$NQ2Kf1f0O2O1i2B1y!sH$B!sN%S6O!u&$F!xc&!uA%PQ6DQ6Mg020GS6Q!t/'!s%-1O!t;0!s181!$[E%!t%%g020m!s7%g021PQ1O!td&4O2i2C1m!s]$Ci2D1n!s1$DS6RQ5UQ5U!tk&5UO2Q6CQ6Lg0224S6S!{V&!u`&;!x'$!tZ84]!uW';f0O!#~2&4S6T!{Z&6>O<S6UOBS6VO<O6f0O4Q6J!{bC!tJ%!#7H225bS6W!uq$bQ2Hf!x]$Xf!|&+O4S6Y!#<0Y!#88@[Q4AQ!#so%2!|c+Z!|]+!sc?6ZQ3nQ64!#<&'!#=9B!#^,B4AQ!tIP4O!tI+S6[!#dJDE4__x!x8%ES6\!wT&!#C{%Of0!#Cl$6]f1!~B$f1Q1OQ6]!}<&^!#B%+f1f2!sI%2!#>4%KO2S6_!}^%`!#8&3ES6af0!~`&8O2p,1Sf6O3S6b!#4CFi2F3Hx!#4n$FO2i2G2Hx!u=$G!zU%O8!#^t,!#Ew/!#D30!#D$&Q!#C{-p!z@$QUS6cg02R5S6dQ4r!v&$O1!#D7%O2O2eQ!#F-+Q4sO4!#F]%Q!#FX+tO3!sK/!#FN+tO3S6e!#FN'6e!#FN5u!#FN${Q5S!#pl&!#Ri/vO2S6fO2S6g!#Fe-xO2S6h!#Fh1v!s>&i!uf56fO1S6j!#Fc,6k!#Fc~!#Fc-!#FDD!#S_U!v6$lO3S6!#}f&S6n!#G2P!vJ$oO3S6p!#G5U5!ws0f1!ta&qO2S6r!#G?+!t3$s!#GB5Q!#G8^6iQ6k!#?X~6lQ4AQ6o!#?HCi!#?HHQ!#G-&6fQ2{!#ZI~!#ZI$6n!#F-Jt!#Y[+6r!#Ev6uQ!#Y9H!#IP~!#IP]6mQ!#IE$v!#IEWw!#IE26q!#IE@x!#IE[Q!#EZ-6fQ!#EK06fQ!#EC$y!#EC&Q!#E>'6f!#Bq%z!#E4&yO2S6{!#E4%z!#D`+6f!#:v%|!#:T$}Q6!sG$6{!sM3!#Dw$~O2Q6NQ6z!#Dr?!#DM'6PQ6yQ6~Q!#D=^6R!tN$f!#Bj&f!#CV&Q6UOBS70!#BX+}!#BXVQ!#B4x6m!#@YS6v!#A|4!#@aD!#@Y%71Q!#@Y4vO2S72!#@Y/72!xa%73O2O2Q!#@7774Q!#?{H!s+$F!#G?%!#?n6!#_0'5o!t\&5!#QB%!s9%xO2S76!#=O,!#=D675O1Q6cQ6dQ4x!sm$!#?z=y!#?z6z!#?z:zO3S77!#?z'77!#?z5{eQ3~Q51Q5R!#?z/6hO2S78!#?n-}!#_U3x!s;$S79!#?k5hO1S7:!#?k,7;!#?k~!#?ks6!$-F'7<!#?RP!v1$=!#_^W!#?O-6sO2S7>!#?E+}!#_^7!#?B_79Q7;!#?B~6oQ4AQ7=!#?BB79!#?BRh!#?B~!#?B'7<!#<'I7!#lX'HQ7>!#;s57@!#?B~!#?B~!#?B%p!#?B$7A!#?BV7B!#?B3s!#?B?7C!#?Bih!#?B2h!#?B$7D!#?B5h!#?B$7E!#>]%7DO2S7F!#5H$!s<+!sl%!#9_$GO2O2S7HQ6!sG$7F!sM36LO2S7I!#?B$7E!#?BK7DQ7I!#?BchQ6h!#?B&h!#?B1J!#?B'7H!#?B~!#?BR!#XuT7A!#?B^!#aN&!#?B-xO2S7L!#?B0L!xa&M!#?B=N!#?Bp76!#?7/!#<p0!#<e676!#?4+}!u=$!#?4=~!#?4550!#?4950O3S7O!#?4+O!#?4451!#?4$8Q5Q!#X0654O2S7PO2S7Q!#?@,55O2S7R!#?C054!s>&S!u\6PO1S7T!#?C-U!#X0~!#X0~Q2H!v6&VO3S7W!#?\'X!#?\O!vJ%YO3S7Z!#X0f!ta%[O2S7\!#?i'!t3%]!#?lsSQ7U!#?l~7VQ4AQ7Y!#?lCS!#?lQ7P!#?l~!#?l+X!#<UJ^!#?l,\!#<E6_!#?l~!#?l~!#?l$7W!#?l%`!#?lWa!#?l27[!#?l@b!#?lh7P!#?l17P!#?l%c!#?l47P!#?l%d!#?l&cO2S7e!#8D%d!#?E+7P!#:1%f!#?l$gQ6!sG$7e!sM3!#?l$h!#?l%d!#?lLcQ7h!#?lb7PQ7P!#?l%7P!#?l1i!#?l+g!#?l~!#?lQ7W!#?lT`!#?l^jQ!#?l3!#7&$k!#?l0k!xa&l!#?l=m!#X0v!t\%n!#?w-!#8^$o!#?z-!#=D6n!#?z'55!sm$!#?z<56!#?z67!#?z:7O3S7p!#?z+p!#?z58!#?z$<Q5P!#?z/7RO2S7q!#?n-9!#X0255!s;$S7r!uM6RO1S7s!#?k-t!#?k~!#?ks7!{C'S7u!#?RP!v1$v!#X0c7]O2S7w!#?E+9!#X0urQ7t!#?B~7Y!vj$v!#?BCr!#?BRR!#?B~!#?B+u!#<'Jx!#?B,w!#;s6y!#?B~!#?B~!#?B%Z!#?B%z!#?BW{!#?B3]!#?B@|!#?BiR!#?B2R!#?B%}!#?B5R!#?B%~!#?B&}O2S80!#7d%~!#>s,R!#9_$81O2O2S82Q6!sG$80!sM36LO2S83!#?B%~!#?BL}Q83!#?Bc!s%$!#?B%R!#?B084!#?B'82!#?B~!#?BRZ!#?BTz!#?B]85Q!#?B45O2S86!#?B/86!xa&7!#?B<88!#X0qo!#?7/!#<p0!#<e7o!#?4+9!u=$!#?4=:!#?46;!#?4:;O3S89!#?4'89!#?45<!#?4$AQ5O!#X07=O2S8:O2S8;!#?@->O2S8<!#?C1=!s>&=!u\58:O1S8>!#?C,8?!#X0~!#X0~Q2H!v6&@O3S8!#`:&S8B!#?\P!vJ$CO3S8D!#X0g!ta$EO2S8F!#?i+>!#?it8=Q8?!#?i~8@Q4AQ8C!#?iB8=!#?iQ8:!#?i~!#?i'8B!#<RI8G!#?i+8F!#<B58H!#?i~!#?i~!#?i$8A!#?i$8I!#?iV8J!#?i28E!#?i?8K!#?ih8:!#?i18:!#?i$8L!#?i48:!#?i$8M!#?+%8LO2S8N!#5n$!s<+!sl%!#:-$O!#?i$PQ6!sG$8N!sM3!#?i$Q!#?i$8M!#?iK8LQ8Q!#?ib8:Q8:!#?i%8:!#?i1R!#?i+P!#?i~!#?iQ8A!#?iS8I!#?i^!uU'!#?i-=O2S8T!#?i0T!xa&U!#?i=V!#X,w!t\$W!#?t/>!#?t/!#=>7W!#?t+>!sj$!#?t=?!#?t6@!#?t:@O3S8X!#?t+X!#?t5A!#?t$EQ5N!#?t0nO2S8Y!#?h-B!#X&21m!s;$S8Z!uM51nO1S8[Q2u!#?e'\!#?e~!#?e~!z4$mO2S8]O3S8^!#?e'_!#?eP!vJ$`!#XCc1Of1!t^&aO2S8b!#?b+B!#?buZQ8\!#?b~8]Q4AQ8`!#?bCZ!#?bQ1nQ2u!#?b~!#?b%_!#<KJc!#?b,b!#<;6d!#?b~!#?b~!#?b%^Q4QO3S8e!#?bWf!#?b3aQ1S!#?b=g!#?b]7Q!$l0-uO!$l00SO2S8hQ!$l',Q6;Q1LQ!$ky56=Q2uQ1S!$ki&!sb$i!$ki~HQ!$kY$4Q!|BDh!|BIO4!#Bi+1n!#Bi11nQ6;Q2uO1S8jO2S8k!#Bq41n!#Bq%l!#Bq&kO2S8m!#;>%l!#BJ+!&V~$2S8n!#Bq$oQ6!sG$8m!sM3!#A]-SO1S8pO2S8q!#C%%l!#C%LkQ8q!#C%b1nQ1n!xQ'nO2Q8jQ8pQ!$ieM6T!y>&8iO<OBS8r!#C_+o!#C_~!#C_R^!#C_Te!#C_^sQ!#C_3!#:|$t!#C_0t!yO&u!#C_=v!#C_v!t\%w!#C_/!#AC0!#A868w!#C_+B!sj$!#C_=C!#C_6D!#C_:DO3S8x!#C_+x!#C_5E!#C_$IQ5M!#C_0!|T$y!#C_-!}o$z!#Cb1o!s>&{!#Cb5pO1S8|Q2w!#Cb'}!#Cb~!#Cb~!z7$oO2S8~O3S90!#Cb&91!#CbPFO2S92O3S9!#CehoO2S94O2S95!#Ce+!t3$6!#Chs{Q8}!#Ch~8~Q4AQ92!#:LC{!#ChRpQ2w!#Ch~!#Ch$91!#@QI97!#Ch+95!#@A598!#Ch~!#Ch~!#Ch$90!|A'qO2S99O3S9:!#CsV9;!#Cs294!s{$!#Cs:9<!#Cskw!#Cs1!uA$=!#CsLwQ1q!#>H&!sb$>!#Cs~!#Cs&99!|MC9!#esIO4S9?!#Cv,p!#Cv2pQ6;Q2wO1S9@O2S9A!#Cv5p!#Cv$9B!#C9%9AO2S9C!#96$!s<+!st%!vD%DO2O2S9EQ6!sG$9C!sM3!#BR-qO1S9!t/$G!#Cv$9B!#CvK9AQ9G!#CvcpQ1p!xT'pO2Q9@Q9F!#CvR!yA$9>O<S9HOBS9I!#Cy'9E!#Cy~!#CyQ90!#CyS9:!#Cy]9JQ!#Cy4oO2S9K!#Cy/9K!yR&L!#Cy<9M!#Cyw!t\$N!#Cy/!zM$O!#C|-!#AR59N!#C|+F!sm$!#C|=G!#C|6H!#C|:HO3S9P!#C|'9P!#C|5I!#C|$L!%f`%!uL+8zO2S9QQ5Y!#y3+F!%P6$9R!#F:5zO1S9S!#Ch,9T!#Ch~!#Chs9!%?T&S9UQ5l!#BdT96O2S9VQ5m!#BHm9RQ9T!#8y~92Q4AQ5j!#8yCR!#BHQ8z!#BH~!#BH+U!#>~JW!#BH,V!#>n6X!#BH~!#BH~!#BH%3Q!#B=$Y!#B=WZ!#B=36!#B=@[!#B=\!#?3-8z!#wn2zQ!#?'$\!#?'48z!#?'%]!#?'&\O2S9^!#?'%]!#>\+8z!#8W%!%=U$9`Q6!sG$9^!sM3!#>s$a!#>s%]!#>sL\Q9a!#wnczQ8z!#wn&z!#>s'!#>:$b!#>:+`!#>:~!#>:R3!#>:TY!#>:^cQ!#>:3!#<I$d!#>:0d!xa&e!#>:=f!#>:p9OO2Q5r!z>&!#;^59O!#=t'4l!u,$!#=t=J!#=t6K!#=t:KO3S9g!#=t+g!#=t5Le!%|k%!s$3g02RR!s{+!&5P$!s~$O2S9hQ4nQ2jQ9hQ4t!s/'z!s/&50!s/'7!s/';!s/'@!s/'D!s/'H!s/'KQ2kQ9h!&8\&!s$1S9iO4S9jeQ9jg02S\p,2fxQ1wg03PMS9kQ2[!s%r4ZO1S9l!%rx%9m!s,%nO1S9o!s2%pO1S9q!s2%r!%u/+!s$/S9sO1S9t!s4'u!vh$AQ2D!s/7kQ2A!&;T'9vg03QbS9wQ47Q4bQ9ifsQ2lQ2m!%~>$Q1{Q1|frQ1}g02V7Q3FQ1~O1S9xQ2jQ44Q2t!#QV%!s4+!&MI&!s9-u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s4+3E!s/%g01`8S9yQ3E!u+$!&#[0!%{3+O1S9zO!}z$!sf$!sX8!'?F+S9{O1O2S9|!sV=!&%:'2Q!'Bk2S9}!se%~!t}'!&Bm$!u&+b3Q9|Q3Fg01hPS:0!&Nk%!tm+!t76!s%+8O1S:!t9,:!%}J%S:3!v<+!tF+2tQ36!va/37!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40A!s40B!s40CO1Q2kQ44!}}9!s$OS:4Q2jg02WAS:5g02XHS:6!%|b%2w!&Rx+Q2jQ:5Q!sB%1o!sB>mQ2u!sB:5=Q2{Q3FQ2:!sB55Q2{Q!zl;!&0&/F!yh1!xP%7O1O2!sz34!t>'9!t>44x!t>$~!s=3v!sY'8!sY5j!sY$|!&EO$:5!wE7S:8Q9l!ws$^Q!&4++`!s/'!&45&2\!uY&4!'Vf$:9!t;%!sJ0!#][%!sB8u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!v2932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!&<E$!s$c!t+$gQ4m!s/'s!s/'y!s/'!#7x$gQ56!s/':!s/'?!s/'C!s/'G!s/'JQ2kQ4g!}{9:O3Q2k!#Bm%4gO2O1Q::!s9&!s%%44Q2HO2Q4]O2Q4!$nZ$9S:;Q3|Q3\!&@+$YOS:<Q3a!&T/$2S:=Q46Q!s9,Q!sU$O4S:>O2Q1BQ:=g02ZYQ1wQ9kQ9uQ3sQ9vQ9wg02[[Q1{!#@5$g02\hS:?Q2HQ2lO2Q9iO5Q!&U?&8Q:>O3dQ3tg02]HS:@Q16f0O1Q16!&j~&1BQ16f2O1f1f0O!'J4&6Af3f2O2!s/%1O2O3S:A!#I8$!sI,!%Lh$!s/$0O2!sc%16f3O1!sA$!&kf%S:BQ:A!sB&4O1!t$$!sB&g02]ff2!tJ%f0n20!#GY&12!s-%0i2H2b!#Io$Hi2I2b!&MO$I!s+$DS:CQ!uM4:BpB112H!s+$I!s+$DS:Df0Q1;Q1|Q1JQ1{O1S:E!#gG&{!w<%!uM$!sK%!uO$Q1;Q:EO2O3dO4i2J1HpB212Jf4f3!u+&L!&p2,Kg02^JS:FQ2ift!&D%-:Gg02_PQ:;O1S:H!w0%KQ2@!#Ki%!'WB$2`Ug02a^Q47g02bgO2Q:HO2O2Q2DO3S:IQ!&Z,'!wA$S:JQ1Cfvf!&ot3!tZ%ckS:KQ1wfsQ:GQ:;O4!&qr1tQ1|fsQ!'^7/0Q!&ZP$!u%$e0!u%&LO2O1g02f3S:MQ:Gfsg02g;!sD&NO3!sk$!'a8&!wb$2O!&w=-KQ!v5%u!v50OQ!v'0!uX+!uO%w!uO8Q!uJ%tQ:O!uJ7uQ1|ft!uJ:OQ!u@%Q:MQ:OftQ!u1:!&uOFwQ1|fv!'`^$:P!&uR[u!&uRQy!xh%Q!'&oL!wD-w!wD0R!wD=!t-3!w>,vQ:R!w>/:P!w,5R!w,/Rfv!w,5!ta,x!ta0SQ:Hf1!ta5!ur%z!y#?wQ:S!y#7xQ1|fw!y#1!&bu&:S!tx/Sfw!tx3!xwG{Q1|fz!xw&T!xw\y!xwR}!xw%U!xwL!w6%z!&Qu-:Hf3!w351Cf!$lE$!t'3!w3,zQ2if{!x%0V!y+0T!v=+4!w2'V!w2/Vfz!w25!tU47!tU$1Cf~!xh?{Q2if|!t[0W!xx7|Q1|f{!xx15!tl'W!tl/Wf{!tl1!xvFp+01@Q1|f~!xy&X!xy\}!xyQp+01Bf!'%IO!w,19!w,&p+01A!w0?~Q2i!u^%!w3/Y!xh0X!vz+8!vz'Y!vz/Yf~!vz3!t,&!t$&!t0$A!t00Z!x=6!sL%1|!w>&!xC/9!tG'Z!tG/Z!sP%!tJ-!xDJD!t4&C!xG&[!xG[!wo$!xJUF!xJP!vi+B!vi&C!~P0!wp-[!vO+<!vO&!sW%D!wB0\!vb/\!sw%!vb0!vM3E!vM&D!vM&]!t5+=Q1J!#^t$:^g02h?S:_Q!s%:!sh%5zg02iBS:`Q2{!$@?&9{O2S:aO2S:bO3Q6jQ!sE%28O2S:cO3Q7:Q!sX1}O2S:dO2S:eO3Q7T!sX'9O2S:fO3Q7s!sX1:7O2S:gO2S:hO3Q8>!sX':O2S:iO3Q8[!s9$!#=V$S:jO3Q8|!s9$w!s9&kO3Q9SQ!s-$!vK%S:l!#n1+!wK%!v<2!wK+E!wK0mQ9x!wK+m!v:%:8!wK>F!wK&E!|$1>Q:^Q!w;AEQ5zQ!vw+!vl'!vU'!vJ'!v3'!v$'!uu'!uj5!zu%ef0O1Q:lQ:CQ!#HY&20Q:^!#HQ&~!#HQ120!#HQ+^!#HQ%!#HL$!#4f&!'}6$~!+-7&;!sj$dO3Q:^O3g01BIS:nQ1<Q:^!sV$!vA3H!vA&G!zf&o!vD+@f0!vCBG!vCkS:p!vF&i2K1b!y2$Kf1Q20f0O6!u'5G!u'&F!xF1?!vk$!u%@F!xFrg037]S:q!#6@FJ!u+&I!u+%!#6=]H!#6=TL!#6=Jf@Q:q!u<>I!u<&H!wB1AQ!+'_'!uM\G!uM6A!#TP+<Q1CfAQ2>O2S:rQ!+%%'!ug1G!ug&K!ugCQ:pQ3~!#40&!{^-!y\$p!uAUQ:p!uB,F!uB/S:s!uE&@!uE2@!uE&t!uE,S:u!uH01CfB!#@%,J!uN5S:vO2S:wO2S:xO2f0Q3~Q:sQ:xfh!'lv$!v|$p,!'ly&!to$p!'l|&iO4O5g03RkS:y!sS&H!sS1!'z=+jO4S:zQ1PQ9m!#g&%:af0Q3\Q1>!'{_%4]O2S:{O1S:|g03T<S:}Q:{Q2VQ9mO3O2Q!'6T+3TZS:~!sA%!sv&2\O5Q3!'6b$3UoS;0!$#PA4FQ4I!&dq'!uS$O!&}\`!$/]~!$/]?O!$/OV;1!$/O/6_!$/G:;2!&bv'!~%$!vD0!$/TN1LQ1Q!t4$S;3eO@!y|%!#6b%H!#6b&!yZ&g03WAS;4Q2HQ:zQ9mQ:aO4O5Q!z+$!s[&I!s['S;5!z:'!sY%!z@%H!z@+kO4!sj'S;6!zH$n!#nh%28!zH%:|Q!z0,n!z00Q!z'&!sY+!z'+Q!y~VG!y~yQ;1Q!wr2J!wr\!wg1Q;5!#;A&!w,1;6Q9nQ28!w`0!wc&J!#;|2S;7!sd2!wq-!+#d+l!wq,!t''S;8!wy$o!#sz%:d!wy6o!wy8!sY'!wyaH!wy~!wy1K!wyl7!#@4&!w;28Q9oQ:d!wy3!w|&K!#@z:S;9!x+7!x2/!++=+m!x25!tD'S;:!x:$p!#yR%29!x:6p!x:8!sY+!x:`I!x:~!x:1L!x:l9!#E@&!wI2:Q9pQ29!x:6!x=&L!#F9BS;;!xE=!xK/K!xK+n!xK=!t]'S;<!xS$q!$#{%:g!xS6q!xS8!sY'!xSaJ!xS~!xS1M!xSl;!#Je&!wW2<Q9qQ:g!xS9!xV&M!#KiJS;=!x^C!xd/!+1u+o!xdE!tv'S;>!xl$r!$-,%2:!xl6r!xl8!sY+!xl`K!xl~!xl1N!xll=!#PK&!we2>Q9rQ2:!xl<!xo&N!#QZRS;?!xwI!x}/M!x}+p!x}M!u7'S;@!y,$s!$4P%1M!y,6s!y,8!sY'!y,aL!y,~!y,1O!y,l?!#VJ&!ws2@!v3$M!y,?!y0&O!#WdZS;A!y8O!y>/N!y>+q!y>U!uP'S;B!yF$t!$;4%!yF8t!yF8!sY'!yFaM!yF~!yF1P!yFlA!#\b&!x%2B!v3$M!#Td%XH!yH;!yK&P!#^1bS;C!ySU!yY/O!yY+r!yY]!uk'S;DQ1PQ5FQ:kf0Q;0Q:nQ4]Q2wQ4]!#VT'YYS;EQ2VQ5F!&up&3!yT$pB012D!y|,!sL+9@!sH&dQ:?Q1?Q:kO2S;Fg03ZgS;G!#iH';HO6!z>TN!z>~!z>1Q!z>_!uNB!$em_!$hb%!%%7C!$W+$5FO2!$euI!xn0!$ng$!xc+2Q1P!#a#%D!uS~!$c6&2Q99!'>o%N!u^G!ty$1qO2Q4K!ufL!s_+9@O2S;I!sb$eQ1LQ;I!ue$eQ;FQ;HO6O?!#3U,C!#i1&!~'+DO5Q2OQ2!$_R$!#a^&R!sF'!}s%Q!}s+!+O\$!sw+!#3y=S!#Zk+J!#V1+K!#Q6+L!#Kz+M!#FM+N!#@_+O!#:X+P!#46+Q!#mG';R!#4A`R!uL+1!#4AdO5Q1BQ3a!y3%!t_YS!t_+2!t_eg03\8S;S!#i&'!#hf+S!#hf+!t@'O6O3i2L3HF!#ad$Li2M2Hf!s2$Mfs!y6$OQ2R!t{$!y?-V!y?1U!sv'Q46!yj%f1!yJ$!yLKW!#qRj!y1aV!u>52f1O4!y>~!y>NW!tl53f2!tlgQ!yF8W!yF9!y?%!y9%i2N1z!s1$Nf0!y>$OQ2!$mZ-!yG'Z!yG1Y!uA4!s/$R!w8+!yTP[!yT~!yTNZ!uK>!wo$!ya~!yaR[!ty>4f3O4!yn~1[!ynE!yi%!yo,Q!yo$PQ2!$tH-!yr'^!yr1]!uR=!s/$Q!wV0!z#P_!z#~!z#N^!uXG!x5+!z4~!z4R_!u-G5f4O!zA~!zA%_!zAQ!zG,P!+wg'Q!zJ8b!zJ1a!uhF!s/$P!wy4!zWPc!zW~!zWNb!ueP!xX0!zd~!zdRc!u;P6f5O4!zq~!zq+c!zqW!zw,!zq=e!zq1d!uuO!s/$H!x;8!z~Pf!z~~!z~Ne!urY!xr4!{3l3\!{3+!+L$$!+D@'!s5$g03]AS;T!va$!sJ+!+aI'!sJ'^\S;U!sJ2!+s7+g03`AS;V!sG&O2S;W!sa'0NoS;X!sa0g03aaS;Y!s;3c:S;Z!s;3dUS;[!s;3f1S;\!s;3gLS;]!s;3hkS;^!s;3jFS;_!s;3kaS;`!uY1!,1a&!sJ+m<S;a!s_3n\S;b!sO2ocS;c!s:140jS;d!sc242DS;e!s;33bS;f!s;35@S;g!s;36^S;h!s;38=S;i!s;39]S;j!s;3;>S;k!s;3<]S;l!s;3>AS;m!s;3?^S;n!s;3A>S;o!s;3B\S;p!s;3D<S;q!s;3EaS;r!s;3GDS;s!s;3H^S;t!s;3J;S;u!s;3KZS;v!s;0Q:a!sD+M9S;w!sD128!sM'd!sM+NXS;x!sM29!sM'g!sM+P7S;y!sM2:!sD+QWS;z!tm3S4S;{!sY1!|k04TQS;|!sG&O2S;}!sL&!s;+!sq+V1S;~!s;3WNS<0!s;3XjS<1!s;3ZFS<2!s;3[eS<3!s;3]AS<4!u&2M!s/2g04^\S<5!sb3`;S<6!#:5+f!#:5+S<7O1Q!+YJ'S<8O3!s$~!s$=2!#>C-!x4&!#66/Q!#61@Q!#6+2!#5g&Q!#5b1Q!#5]1Q!#5X1Q!#5S1Q!#5N1Q!#5I1Q!#5D1Q!#5?1Q!#5:@Q!#551Q!#500Q!#5'0Q!#4~1Q!#4y1Q!#4t1Q!#4o1Q!#4j1Q!#4e1Q!#4`1Q!#4[1Q!#4V1Q!#4Q1Q!#4L1Q!#4G1Q!#4B1Q!#4=1Q!#481Q!#431Q!#4-1Q!#4%1Q!#3|:Q!#3wCQ!#3rCQ!#3m:Q!#3h1Q!#3c2!#3F:Q!#3A1Q!#3<1Q!#371Q!#321Q!#3,1Q!#3$CQ!~{2Q<6!s6+!~c'O3S<9!}gD!s$v!vu'!~V3Q!#4S$!u?%!~T3!sC0!,77,;V!s@$!%;A$2HQ;X!sP/;Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40`!s4/!~S4!sQ0!~QB!sR0e!s40f!s40g!s40h!s40i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!s40s!s40t!s40u!s40v!s4/!~'-!s=/!~%7!sF0!~#6!sF0!}},!tJ0{!s4/!yq0|!s@$S<:!yt+<!sj+~!s\/<0!s401!s402!s403!s404!s4-g00M8S<;!s91K[S<<!sZ05!s4%!#=Y~!#=Y>S<=O3e!#Tz^!#O[G!wy%!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y$<;!s62<!s6'!#>;~!#>;=9mf7O4Q9nf6O4Q9of5O4Q9pf4O4Q9qf3O4Q9r!#|]fQ!#4Wc!#\h$fp!#\hW7f6O4!#b`~2:Q<7p!#bN,epB012L!s+$Mi2O2d6!s2$Oi2P2d!,Z[$Pi2Q2d4!s2$Qi2R2d!$6:$Ri2S2d!$0a$Si2T2d!%?2$T!+-s$i2U1pn200112U01012112N12Ni2V2p!$xE$V!sQ%!sL3U12N!sF~!sF$fr!+v\&!xYaP!vm'fsO!#gRyP!#gR8g01N\S<>!u7b!$25+t!u7f!#TV'UQ1wQ!$1S'f0O5i2W1l!w]$Wf1!u`9Q!u`7S<?f0O6!#hHGR!#hHr<?O5Q3~g00\0Q!$rZ,!uQ&p,1!$rI,R!#Y4-@O8Q1!,[r%!v#'<@O4S<A!s>$YQ<@O1S<B!s4$Z!sL%!#@-+1!,I7?!sb&CO2O7S<D!$sP%2!,Cp&<C!,Cl+S<E!t0$!,?5-Q;RO3S<F!s?$a!tl'1PO3S<G!s;+!,7L3S<HQ!,7O0!wUBU!$8M'<I!$8M'<J!$8M'<K!$8M'<L!$8M'<M!$8M'<N!$8M'<O!$8M'<P!wm%f1O4!,8s5S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<W!$up&<AQ<Wg04aTS<!wm%Qp!$As%RQ8zQ:kQ!s>&P!s>,1p!s>-O!s>-nQ:j!s>'N!sn-:Q:i!s>'M!s>,7RQ:h!s>'L!s>-PQ:f!s>'K!s>,6hQ:e!s>'J!s>-fQ:c!s>%p!$95%!s@&5UQ:bfp!zA%!sB1O4e!$F8SQO3S<Y!$@#HNeS<Z!$FBeTO3S<[!tB-!$FEQS<!&eCB5]Q5`Q!uNIS<]Q5Ve!$E>&{!$E>,U!$E>'S<^!$vt%012DS<_!u}T65Q66Q!um\1LQ6D!$w9$<`eS<aQ<`e!$L9&bO2S<bQ;G!$}F$O2S<cO6!uH1_Q1LQ<^!sE$!s4$!&57$UQ5!|R$d!sE&8<!%E=$!sG'!%89%!%h1/!+q51b!%h#'<e!%h4,<fO2S<g!t-&h!t-&!sv71Q!s_1iO2S<j!tV%!tP0!-1Q,!+nW+O1S<kO2S<l!t9&m!%+5,!$J4C!$~,>g029WS<n!&#WT!+Sp$!&R^19{O2O3S<!+7%'!t$:!&$pV!+G#$!+ha'!tlG8D!&$p+!tXn!uk2<f!uk%p!tnT!so3i!so%q!u+,!tVPk!se%r!tV0!s$%!&;<D!|L%6^!&'Q$9{O2S<s!|5/6]Q6]!zn%!sL'5>O2S<t!|]3f0!v2$S<u!sX4!{_%v!{_,f0!u-$S<w!sR$!{>'1!+_o'O1!#3U,!#7`=!u5%D!~[/!~P%6D!~P1!}^%6DQ!}6&!|['S<xeQ!s&$bQ<cO6O<!#A:&J!#9u/<ZQ!#7CC6tQ6u!#7CKyQ6g!#7C66f!#7C,z!#7C/{!#7CTwQ6x!#7C`y!#7C%|eS<}Q<|!#7C'cO2S<~!#7C%28O2S=0!#7C8z!#7C46fO2S=1!sE&!#7C2<g!sG&2!sG&!#64+<l!sA&3!#5djQ!#5_WvQ4AQ!#5I}!+JK'!tVG!#5Iy!#53$!tXP!#4uK!#4_$!t&+!#4_P73Q!#4U37!y7&73Q!#4K2<u!sD0!#47'<w!s>$!#4,by!{E/!{:%6y!{:1!{/%6y!{/'!z|'S=4eQ=4eQ<~Q=0!#4,-K!#4,S7?Q7@!#4,J=5Q78!#4,7h!#4,+=6!#4,-=7!#4,S7BQ7C!#4,_7!#DJ%=8eS=9Q=8!#4,'eO2S=:!#DJ&dO2S=;!#4,7=6!#4,5hO2S=<!sE&!#4,6!sG$=!sG&!#4,0!sA$>!#4,~!#4,C!+4u$!#4,~p!~SH!tV%!#4,~!tXQ!#4,Rp!#4,XM!#4,5L!#3g%M!#4,7!sD-!#4,/L!#4,c7!#A4/!{:%7!#A41!{/%7!#A4'!z|'S=?eQ!s&$:Q=;!#4,-L!#4,T^Q7_!#4,K@Q7Q!#4,67P!#4,,A!#4,/B!#4,TaQ7b!#4,`c!#4,%CeS=DQ=C!#4,'fO2S=E!#A4&9O2S=F!#4,8A!#4,47PO2S=G!sE&!#4,5!sG%H!sG&!#4,/!sA%I!#4,~!#4,D`!#4,~4AQ!+3O'!tVG!#4,~!tXQ!#4,Q!t&+!#4,Ql!#4,5k!#3g%l!#4,7!sD-!#4,/k!#4,dc!#4,/G!s:&!#4,0H!s<&!#4,&!z|&S=JeQ!s&$EQ=F!#4,-M!#4,TxQ7y!#4,KKQ7q!#4,7R!#4,,L!#4,/M!#4,T{Q7|!#4,`}!#4,%NeS=OQ=N!#4,'hO2S=P!#A4&gO2S=Q!#4,8L!#4,5RO2S=R!sE&!#4,6!sG$S!sG&!#4,0!sA$T!#4,~!#4,Dz!#4,~!+$&-!tVG!#4,~!tXQ!#4,RZ!#4,W87!#4,48!+I`%87!#4,6!sD/!#4,-86!#4,d}!#4,/R!s:&!#4,0S!s<&!#4,&!z|&S=UeQ!s&$PQ=Q!#4,-N!#4,S8GQ8H!#4,KVQ8;!#4,68:!#4,,W!#4,/X!#4,S8JQ8K!#4,_8!#5X$S=YeS=ZQ=Y!#4,'iO2S=[!#A4&:O2S=\!#4,8W!#4,48!sV$]!sE&!#4,5!sG%^!sG&!#4,/!sA%_!#4,~!#4,C!'j=$!#4,}!'tS'!tVG!#4,~!tXQ!#4,Q!t&+!#4,QU!#4,5T!#3g%U!#4,7!sD-!#4,/T!#4,c8!#<L/!{:%8!#<A1!{/%8!#<6'!z|'S=`eQ!s&$[Q=\!#4,-O!#4,TcQ8d!#4,KaQ8Y!#4,'u!#4,+1n!#4,,b!#4,/c!#4,TfQ8g!#4,`k!#4,%deS=eQ=d!#4,'jO2S=fQ;G!&0Q'=g!#4,+u!#4,,b!#4,41nO2S=h!sE&!#4,5!sG%i!sG&!#4,/!sA%j!#4,~!#4,De!#4,~4AQ!'hs'!tVG!#4,~!tXQ!#4,R^!#4,Xu!#4,5t!#3g%u!#4,7!sD-!#4,/t!#4,dk!#4,/h!s:&!#4,0i!s<&!#4,&!z|&S=keQ!s&$fQ=g!#4,-P!#4,S97Q98!#4,KlQ8ye!%L,51p!#4,,m!#4,/n!#4,S9;Q9<!#4,_9!#\m$S=oeS=pQ=o!%J~'!u21!#3o$m!#3o5pO2S=q!sE&!#3o6!sG$r!sG&!#3o0!sA$s!#3o~!#3oC!'N\$!#3o}!'Y$'!tVG!#3o~!tXQ!#3oQ!t&+!#3oP9L!#3o49K!y7%9L!#3o6!sD/!#3o-9K!#3oc9!#cK/!{:%9!#c@1!{/%9!#c5'!z|'S=teQ=t!%TL+!#3o'Q!#3oTWQ9X!#3oKuQ9Q!#3o68z!#3o,v!#3o/w!#3oTZQ9[!#3o`\!#3o%xeS=yQ=x!#3o?v!#Mg5zO2S=z!sE&!#Mg6!sG${!sG&!#Mg0!sA$|!#3o~!#3oDY!#3o~!'IH-!tVG!#3o~!tXQ!#3oR3!#3oXe!#3o5d!#3Q%e!#3o7!sD-!#3o/d!#3od\!#3o/z!s:&!#3o0{!s<&!#3o&!z|&S=}eQ=}!#3o-3~Q<BQ<Vfl!u4$!$PC+g04bdQ<@!%dZ$EQ11Q!'1_$S=~!&F<$!sS1dE!sS'!sF9ef!ss112Q!/Uv$O1S>0!sX7gG!sX'!sF9hh!sx/zO1S>1!sN7j!sn,!sF8k!th09O1S>2!sN7mC!uX1!sC0n\!sC/!xT'!s$'eQ<Be!w2$DQ<Ug0506S>3!#81$!$U:J!#8U$1O2S>4!$QD%!si&P!siC>4!$Q]%!sW&O!sWGnQ:j!sW'N!sWF!$R7$!sW&M!sWF!$RP$!sW&L!sWGPQ:f!sW'K!sWF!$S&$!sW&J!sWGfQ:c!sW%p!%dB$!sYD!$S\$h!#8aB!%mZ^!,rA%?!#5o'!%mO=!'k=&!,r~&!%mQL6;!'AJ,!sf+eS>5!uRB!$Uq&1]!$[h+!%|HLS>6!#?8R!&MD&!'O'm!-PR94O6!waA!$JJ'6ZO3S>7Q4AQ!-Kt'!'O#,!skHg01Dm!x_&6ZO3O3S>8Q!&NvSE!s+$?!vD,1Kf2Q!$J5%f1O2S>9Q!/ea$!s<&1g01EPS>:!xf'f!#8}$>;!#D%%!&OW1E!s+$?f0Q1[!{p&!xh/P!&b&%!#CrSS><Q<]!#jC+<_Q<a!$JW&S>=!#j]5!%&L-!u6,!$c$%!u:$>!$U3$>?Q1!$VF$!sU&O!#CUD2H!y~;W!wm$Xf1!,t^%3O2O4S>@!z=C!#D'V!y5&!,tQ$!-o|%2S>AQ4N!%yI$3!$7gH!z\%>!#g{+S>B!z_+!tgW!z[%!tm%>AQ5!{i$C!tZH!s[&CQ63!u:2!{KKi2X4__x!$t&$X!wq,!y,'f!%|%&!{L%>9!{:'D!sI&>;Q1Of3!,uI$>E!{s'Q>!+YJ$f!y7&!{a8X!#C?$!{b6HO4S>F!{e-!#CP9!zM%6D!zM0!$S'+@Q>5Q>6Q><Q<y!{w-{Q<}!$FI&S>G!{w6>>!$N}$>H!{V$z!{Vh!{?E!yaq6lO3S>I!yaOI!ya]!yY3!y95vO2S>J!y9,J!y9FQ!xuH!wl$6y!xu3!$Ks%!xu-=5!x[,=7Q=9!$?9&S>K!xu:hO2S>LQ1LQ=6!xu~!xu~oO3S>M!xuOM!xu~4xO2S>!'zU+>N!xul!wl$7!~l3!$Dc&!xu/@!xu-BQ=D!$8%&S>O!xu97PO2S>P!xu$A!xu~!xu}7VO3S>Q!xuOQ!xu~54O2S>R!xu,R!xul!wl$7c!xu3!$=S%!xu/!~R-=MQ=O!$0q&S>S!xu:RO2S>T!xu$L!xu~!xu~YO3S>U!xuOU!xu~55O2S>V!xu,V!xul!wl$7}!xu3!$6C%!xu/V!xu-XQ=Z!$%a&S>W!xu98:O2S>X!xu$W!xu~!xu}8@O3S>Y!xuOY!xu~5=O2S>Z!xu,Z!xul!wl$8L!xu3!$/3%!xu/a!x['uQ=cQ=!#zQ'S>[!s@,!xu/1nO2S>\!xu$b!xu~!xu~]O3S>]!xuO]Q4Q!xu{1mO2S>^!xu,^Q1S!xui!wl$8k!xu3!$#{%!xu/l!#ou+=nQ=p!#ff&S>_!#p75>>!#|3$>`!xu$m!xu~!xu~~O3S>a!xuOa!&Mb'!xuvoO2S>b!xu,bQ1q!xui!wl$9!#CH0!#l8+!xu/u!xu-wQ=y!xu,c!xu98zO2S>d!xu$v!xu~!xu}92O3S>e!xuOe!xu~5FO2S>f!xu,f!xul!wl$9\!xu<<D!#n#$EQ<TfdQ<!+bH$<FQ<Sg051FS>g!%C@/Q!#mb&!s=1P!#mH&!s=1O!#m-&!s=1N!#ll&!s=1M!#lR&!s=1L!#l8&!s=1K!#kv&!s=1J!#k\&!s=/!#kd$!#kB$`Q<]Q!#aS2!0FA$!%<6+!&`-&2!+51&5Uf0!+5#$0Q!-\c$p,3HFS!+;I-5U!#d]$h!+5N$6DO2S>iO2Q1KQ!s;+!-\J$>jQ6!s;$>i!sA,M!+;/$>h!+;/Af1f!-aS%!t>%k!-[T$Q!-Xg,>j!#kLA6\Q6af0f8p!-Ry&>l!ye-!#kF;!s+$F!ug%!sa$1!+85'Q!uP%me!~f&!+7A%!v{/CO3!#]K+9Q<yQ!#]'2!sR%!%0B+!wO46f!wO-y!wO96f!v7%n!vw&yO2S>o!wO&!s;'!-Be$>p!wO$nQ>o!sA,!-BY%>n!wOG>k!-BW%!-AT,>p!wEB71Q74Q!w9P!vw<!-Eu$3!#[M+9Q=5Q!#[,2!sR&h!vw=h!vw,7!{H:6h!vw%q!vG%7!{H$!+<Q%!s;+!--B$>s!vw$qQ>r!sA,!--6%>q!vwJ!--4$!-,1,>s!vwCKQ7N!vwkh!vw&!#YO&9Q=@Q!#Y/2!sR%!$u~+!vw47P!vw-c!vw97P!vw%t!vG&cO2S>u!vw&!s;'!,qM$>v!vw$tQ>u!sA,!,qA%>t!vwKcQ7hQ!,p<,>v!vwCjQ7m!vwj!,t]$3!#WQ+9Q=KQ!#W12!sR&R!vw=R!vw-}!vw:R!vw%w!vG&}O2S>x!vw&!s;&!,]&%>y!vw$wQ>x!sA,!,\v%>w!vwK}Q83Q!,[q,>y!vwB85Q88!vwkR!vw'!#US%9Q=VQ!#U32!sR%!$cb+!vw48:!vw,!,HB$!vw58:!vw%z!vG&LO2S>!-RU%!s;+!,H8$>|!vw$zQ>{!sA,!,H+%>z!vwJ!,H&$!,G#,>|!vwCSQ8V!vwj!,KH$3!#SU+9Q=aQ!#S52!0^G%n!vw<1n!vw-k!vw91n!vw%}!vG&kO2S>~!vw&!s;'!,0>$?0!vw$}Q>~!sA,!,/z%>}!vwKkQ8qQ!,-?,?!'$eB8sQ8v!vwj1nQ8j!vw$!#QW%9Q=lQ!#Q72!sR&p!vw=p!vw,!+oI$!vw6p!vw$?1!vG%9AO2S?2!vw%!s;+!+o?$?3Q6!s;$?2!sA,!+n{%?1!vwJ!+ny$!+m=,?3!vwB9JQ9M!vwkpQ9@O3!#Ib+9Q=uQ!#O92!{D&z!~i=z!vw-\!~i:z!vw%4!vG&\O2S?5!vw&!s;'!+[3$?6!vw$4Q?5!sA,a!vw&4!vwK\Q9aQ!+Yz,?!'%?B9cQ9f!~ikz!vw43~Q<GQ<Rg052US?7!$M`%Q1!%gP%Q?7!$Zd%Q1!&y=%!s9$O!s9+[Q:j!s9$!0Ip&!%hR$!s9$M!s9'7sQ:h!s9$L!s9+TQ:f!s9$!0Ov&!%iT$!s9$J!s9'6jQ:cQ?7p!%e\&Q!'0\&f\!/hE$!s$/!uE$HQ<Q!sk$!$>o+!$$M%!uH-!sA3!uP-!sA4!uX,!sA4!u`,!sA3!uh-!sA4!up,!sA4!ux,!sA3!v$0!sC3!v0%X!v061<Q2eg053aS?8Q:kQ<PQ9Sf1Q!s4&OQ8|!s4&jQ<NQ8[!s4&iQ<MQ8>!s4&hQ<LQ7s!s4&fQ<KQ7T!s4&eQ<JQ7:!s4&cQ<IQ6j!s4&bp!%o4%f1fY!/&s%5!s$3!zj/O!s$2!'fyK;RQ<@O;e!{k$Li2Y2Ev!s2$Y!s8'Z2H!#Vv$Z!s8%!s2MQ3~!'ga&:wQ!/mf-@Q40O2S?9!/mX,S?:Q1!'h0/!0lg+eO!0lb%?;O2S?<Q1J!'xk'zO2O1S?=O3S?>!sh<2Q2!/~+$!sm%?O2S?@Q1JQ:aO1S?AO3S?B!sd;24!s_+CO2S?D!s_$dO1S?EO3S?F!tE<U!s_+GO2S?HQ1Jg026@Q:aQ!+W{&!u5$IO3S?J!sn8>2!si&KO2S?L!tJ$3O1S?MO3S?N!tG93!tG+OO2S?P!0}_%S?QO2S?RO2S?SO2S?TO2S?UO2g054jS?VQ1<Q?9!'zj/H!'zj-?Wg055HS?XQ:4!x4$O2O!/rg+f<Q40O1Q3\!tb$!xK'2S?YO6Q?:Q!'wz$!s?'!s2$BQ1<f0!xx-!{9$KQ?Y!'pF$40O2f0O6i2[1A!yp$[Q3~Q?>Q?UQ!u$&!+%9&?WQ!th%?;!th&?=f<Q?;!tb+?=O2S?ZO6Q?>!t\&?=!tV/?=!tP,Z!tP%?;!tP%!tK-BQ?T!tK'@!tK4?!tK'Af<Q??!tK,AO2S?[O6Q?B!tK'A!tK0A!tK,[!tK&?!tK4FQ?S!tK'D!tK4C!tK'Ef<Q?C!tK,EO2S?\O6Q?F!tK'E!tK0E!tK,\!tK&C!tK4JQ?R!tK'H!tK4G!tK'If<Q?G!tK,IO2S?]O6Q?J!tK'I!tK0I!tK,]!tK&G!tK4NQ?Q!tK'L!tK4K!tK'Mf<Q?K!tK,MO2S?^O6Q?N!tK'M!tK0M!tK,^!tK&K!tK0!tB&P!tB4O!{h+!+J\&C!|C%!s@'S?_f<Q?O!t\,_O2O6!}m&?PQ?_O3Q<>!t^$!sk1I!sk$S?`!t0%<!~I,B!s@&af0!u0'f0Q?`g02j?Q?`O1!t0+!uD%OO2Q?`O3!}7'!'w9$!s>%!v#,!11e&!sw$p+01EQ!t1$!u|&!s+%!#9^0=f@O!-Ym$:uQ:v!vG&!'xf$!vG/2>!vG,1MO1f<Q2>!#30,Q!0&l%?bO6!sq$n!s>-!wr/!'yf'!ww'bQ:r!wp-2@Q2Ef:f1g03@If!&>T$@Q?;!s/'?!s/'C!s/&2>!s8'G!s/'K!s/&!#6O':!#92&Q2kQ2@O!+V-1Q2CQ3tf0O5O2i2\2Hr!tl$\!s+$0!vP/i2]3Hms!t{$]!s+$Ji2^4__rc!s4$^!sY$]i2_4Hinv!s4$_!&8f&111000!&8f$!+S#$!sF$Ji2`3Hf!tB%`!sSEa2H!1$;$a!sRC!s+$2!&:5'!sL-124000i2b1!#>z$bi2c4Hsok!s4$ci2d3Hf!+x,$di2e3Hv!s3%ei2f5Hpin!uy%fi2g4Hsc!$VE$gi2h3Hs!v$%hi2i2MS!s2$ii2j3Hg!uX%ji2k3HmP!s3$k!tk7!ue1l3HmS!s3$l!sSEm3Hag!s3$m!sSEn4Hle!/FZ$n!sTEo3Cp!+2B$o!sSEp3HL!t$%p!sSEq4Har!v;%q!sTC!s+$M!s+$3!&?V,0!xG1!sR%!sr=i2r6USTRM8!wf$ri2s!s6%!$h:$si2t5UWIN!s5%ti2u4UPB!s4%ui2v3US!s3%vi2w3US!sm%wi2x2_H!tK$xi2y2HD!s2$y!uyEz3HP!/Lq$z!sSE{3HS'!s3${!uY?|3HL'!tg$|i2}2P!&D_$}i2~3P1!ss%~i303HBIpB0130i312ds!s2$!sR%Ci324reg!s:%2o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ib_pro : forall regs m,
  mapped m S dsl_SIZE ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_init_block) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_init_block + 0x2c)) : word) m s6u_rom)
    /\ IREGS R /\ getr R 14 = zw 0
    /\ (forall r : reg, reg_in r IB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m MS P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. unfold mapped, dsl_SIZE in MS.
  open_ubt HUB.
  irun 30%nat [(10, EVar 32)] [false] [S; 0].
  exists R. split; [exact Hms|]. split; [ltregs HR|]. split; [lreg HR|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma zstep1 : forall regs m s (k : nat),
  BRm m s -> Z.of_nat k < 286 -> IREGS regs -> getr regs 14 = zw (4 * Z.of_nat k) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_init_block + 0x2c)) : word) m s6u_rom)
           (mkst R (if Z.of_nat k + 1 =? 286 then ((waddr! (AddrU.f_init_block + 0x40)) : word) else ((waddr! (AddrU.f_init_block + 0x2c)) : word)) m' s6u_rom)
    /\ BRm m' (set_tree_fc s TL (arr_set (tree_fc s TL) (Z.of_nat k) (wrap16 0)))
    /\ IREGS R /\ getr R 14 = zw (4 * (Z.of_nat k + 1))
    /\ (forall r : reg, reg_in r [14; 17]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TrSmall6u ()) [] "#+A,p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g00?TQ!sp&8!sM%>O1S1?pB1000S1@g01G4g022YS1Ag00DUS1Bg00A:S1Cg005KS1D!tO11!td71!s/11!tv+EO1S1FO1S1GO1!s$,S1HO1S1I!s:/O1S1JQ!t=61Q!sO5KQ!tf91Q1H!sR1O1S1Lp,1Fp,4mem0p,1Sp,1pp,3PBLf2f1O;g00NSS1Mg01lGS1Nf1O1!t/'1!s%-!w7$O!s~,PO1S1QO2g03I6S1Rf5O1g003LS1S!wG%3fS1Tf6g004hS1UQ15!s~1!vE&V!s,%Wg005iS1Xg006ES1Y!sV$WO2dO3S1ZO2g006hS1[g01EPS1\!ss$!xz$]Q1Nf3O1O2O1O3f1Q1Rf7!t\$90S1^Q!t_$Q1Tf8Q!tU0!z3$_O1S1`Q1XO3S1aO2Q1[p,1SO1O3Q!sb;1!sb&bO1S1c!sb&d!sb$g00:ES1ep,1S!wn-1!yS41Q1b!up%fO1S1g!w~3hO2O1S1i!tU>2Q1E!sS%j!tR&k!tR$Q!tM7GO1S1l!t+'mO2S1nO1S1o!t/>!z{$p!t&&q!t&:!{i2!s%%!w^$r!uJ1!tH%s!uN%t!v}AVO1S1uO1S1v!tM&w!v}&26@Q1ng01hPS1x!y\%2S1yO1S1z!s{>9O1S1{!ss&|!uB&!u;+P!tm'}O1S1~O3!sk93O1!sh%20O2p,2raO3O2!s$'g00?:S21Q1=Q1=Q21Q1@!s%$^g00@6S22Q1Cg00BGS23p,2fxf;!t'$;!wq12!s%C_!tz$24!vz225!s516!tz&7f:g00CIS28O5Q!tI'1g00FkS29!}d$56MS2:Q1eQ1Nf8!~a&!vz%2;Q1QO2!tx4!x^'!tE3<!tE&=Q27n010!s#$20000f0Q28O5!wl&BQ1CQ1JQ1KQ!#4T>0g056jS2>f9g058GS2?g01IhS2@g00QWS2Ag059bS2Bf9Q2?O2!u9&g01MJS2Cg009gS2DO1O4O3O;!tK$R!#5>$!yC-1!xV'W!u6&EO2S2F!y>$\Q1]Q2;!#3g$Q16Q15O1S2GQ1SQ29g00GKS2Hf0g01ULS2IQ2GQ2EQ!s/%!yU,OO1S2J!t,$g010?S2KQ2GO1S2LO3O3S2M!y[$IhS2NO3S2O!tl,3f!wQ$PQ1Tf=f1O2O3!#:h$i201rpB1120!zF'i212m'pB0121O2i221R!s3$2O2f0!sy,:Q!#5F>;Q!#5$$i!s>5kO2Q!#3>3;Q!#3$$t!s>5!}q$z!s>5!}<$!|z0;Q!|g8!s_0<!tg:<!tg:<!tg:<!tg:<!tg7<!tg7Q!~I7Q!~D$!|t+?Q27f>Q!}01Q!}'$Q!|~+<!|~1Q!|~%!|OlQ2>f=Q2?Q2@Q2AQ2B!s4$!|6%<O1Q2CQ!|+A!{l0Q!{l&2GQ!z_+!zV%A!zV/!zQ1!zK'!zF7>!x?:?!x?:?!x?:?!x?:?!x?7?!x?8!s]/@!tM$S2R!tP$S2S!sD3qO2S2T!tV$S2U!sD3wO2S2V!t\$S2W!sD3|O2S2X!tb$S2Y!sA/20O2S2Z!th&S2[O2S2\O2S2]O2S2^!z3GCQ27fB!z3B@!z31_!z3vA!z30A!z3+@!z3T_!z3<E!z3YB!ys:C!ys:C!ys:C!ys7C!ys5!s[0D!t3:D!t3:D!t37D!t33!y0GGQ27fF!y0BD!y01`!y0vE!y00E!y0+D!y0T`!y0<I!y0YF!wc:G!wc:G!wc7G!wc4!sY/H!sq:H!sq7H!sq1!xTGKQ27fJ!xTBH!xT1a!xTvI!xT0I!xT+H!xTTa!xT<M!xTYJ!wI:K!wI7K!wI2!sW/L!sW7L!sW/!wxGOQ27fN!wxBL!wx1b!wxvM!wx0M!wx+L!wxTb!wx<Q!wxYN!w/7O!w//p,3HLbg007m!u]%!uV/O4!tw$^g009KS2cQ2Dp,1SO2S2dQ2c!#R6%g00:bS2eO2S2fg00;kS2g!#Lb&!#WW$2h!#Q[&1Q1u!s9%iO1S2jO2S2kO2O2S2l!t;%Q!t6$g00<HS2mp,1pO1O2!t=%Q!s7'!tn&2S2nQ!sf'o!tx%=V!sh$fQ!sc12n!u1%O2S2p!sP%>0S2qp,1F!#TO,24!sW$1D!#^A$!x|$!sK4!#Pg/!uK%!#W2%S2!#To+2Q2h!sgA1Q!sU01]O3!sR'!u_2!#;X%S2sO2S2tO2S2u!|2GTQ27fS!|2BQ!|21v!|2vR!|20R!|2+Q!|2Tv!|2<V!|2P2lQ2u!vO$oQ2t!vjGXQ27fW!vjBU!vj1w!vjvV!vj0V!vj+U!vjTw!vj<Z!vjQ!va$1^Q2pQ2s!vjG\Q27f[!vjBY!vj1x!vjvZ!vj0Z!vj+Y!vjTx!vj<^!vjQpQ2sg00Zj!u=I\f[fYO<!#5$$\0S2y!s^/f\!sU'f[O8!sK%]<S2zQ1C!sB%f[O4!s>%^GS2{f[!uX$g00__S2|!sM'p!sM,`iS2}!t^-f\!w>$g00b1S2~!s|%Q2e!#5Q%~f\!#4{3!#ib$c6S3!#:J$?!sq'0O1g00cOS31Q1>O1S32O3O1S33Q!sQ'!vm$1Q!s?%!#Zm&31x!vw$!#XN,O!#Do%!v-2]!v-+\!v-$Q!v%%!s=$f\!#;7$2{f\!xV%!uw%]!sV&!sC%!ur0]!u\+]!um3]!um7Q!u@/_!u@4!u;5!|[GaQ27f`!|[B^!|[034!|[v_!|[0_!|[+^!|[S34!|[<c!|[Q!xk1_!xk+^!xk/`!xk$_!xk+_!xk/`!sV$_!xk7`!xZ+`!xk3`!xkDb!xkG!tq+a!tq$`!tq+`!tq/a!tq$`!tq7a!t`+a!tq3a!tqDc!tqD!z\GeQ27fd!z\Bb!z\15!z\vc!z\0c!z\+b!z\T5!z\<g!z\Q!xI$c!xI$b!xI+c!xI/d!xI$c!xI7d!x8+d!xI3d!xIDf!xIE!t\%d!t\/e!t\$d!t\7!tK,e!t\3e!t\Dg!t\B!y}GiQ27fh!y}Bf!y}16!y}vg!y}0g!y}+f!y}T6!y}<k!y}Q{!un%!x4'h!x4$g!x47!#Kv&~!sK$!x40h!x4Dj!x4C!tP+i!tP$h!tP7i!t?+i!tP3i!tPDk!tP@!y\GmQ27fl!y\Bj!y\17!y\vk!y\0k!y\+j!y\T7!y\<o!y\Q!x$$k!x$$j!x$7l!wo+l!x$3l!x$Dn!x$A!t;4m!t&+m!t;3m!t;Do!t;>!y;GqQ27fp!y;Bn!y;18!y;vo!y;0o!y;+n!y;T8!y;<s!y;Q!wk0o!wZ+p!wk3p!wkDr!wk?!sk%q!s|3q!s|Ds!s|<!xgGuQ27ft!xgBr!xg19!xgvs!xg0s!xg+r!xgT9!xg<w!xgQ~fs!wT3t!wTDv!wT=!si%u!siDw!si:!x=GyQ27fx!x=Bv!x=1:!x=vw!x=0w!x=+v!x=T:!x=<{!x=Sw!wADz!wA;1=!tF$A!w52}Q27f|!w512f1g02h?S3;f|Q1[!#UX$2iBg00f<S3<Q3<g00f[S3=O1O1S3>Q2DO2S3?O3!sq$S3@O3Q1SQ2Af1!wz$n!v+&1Nf{O1!uZ$3S3Ag01BIS3BQ2A!sM3|!sM%S3C!u+4p+01AQ27p+01@!u215f4Q3;!s?%!u0%Q!td+O3Q1Rf6O1!wK&1Tf7Q2EO2!ws,!yu$!sd$!yx/!x/61Tf:f1O2Q1Tp+01F!x85S3D!{VFp+01G!uA&!#zm$S3E!{_,f:!{$\p+01!#z</!s7'!{-$p+01!#zBS!v<+D!v<B!{E$p+01If!}W$F!{KAi242R!$7N$4O2!sP+!s++i253Hms!sc$5i261a!sR$6!vi5@Q27f~!y%14f3Q3;f~Q1[Q3C!y#55!y#/6!y#7f~!uf3S3G!y#59!uc%H!ur&!$'W5g037]S3I!y+GF!y+&E!#5b1f9!y%`D!y%3D!y%/C!y%\C!y%KH!#5KI4f8Q3I!v?>E!v?&D!v?19f8!v?`C!v?3C!v?/B!v?3S3J!vB&9!vB/1Tf9!#3b:B!yd5K!yd5;!#3e,G!yp%L!vU?!#5M%C!t?$!#6I/p+01A!t:'!{d$S3Mg01BgS3N!vv5D!vv&C!vv18f7Q3M!vwU!s[$!vx$B!vx3B!vx/A!vx5O!vx&8!vx28!vx;A!zC5S3PQ3DO2S3QO2S3RO2f3Q3NQ3OQ3Rg05;;!u<H!#}%$p,3HFS!v;$!uG+!u4-Dp+01@g05<CS3S!s=+cQ2D!wM/S3Tg00m6S3UQ2hQ2jO2S3VQ1MQ2DQ2hO2S3W!s\&2jO2!s?'k!#5q&S3X!s/'Y!sN'!s\$Zg00m^S3[g00n:S3\!t,%f1O3pB0000i272H!#6;$7S3]Q3ZQ3[!si'k!#6y,!sF$^f1g00n^S3_g00o8g00o^!t<'O2Q3WeS3`O1S3aQ3X!xE$Kg010_S3bO1g011KS3cQ!s3'kS3dQ2A!{1%eg012IS3fQ2A!sE$2gS3gg013KS3h!s;'46S3ig014US3jQ3jg0155S3kg0169S3lQ!sQ&Q3iQ!sG$Q!sB%]S3mQ2Ag017HS3n!ti$!xr$og017kS3pg018RS3qQ2AQ13O2S3rO4g0195S3sO7S3tQ31Q3jO1Q3g!t57Q!tL9Q!tG$Q3rg019US3uQ!tM%1!z<$vO4Q!t,%w!t,'g015US3x!ss9t!t5CQ!t0,!$'R$P!#Bp$yO2!t:&O7O8O8g01:_!sp,kO2S3zg01;Af0f2Q3_Q29g01<3S3{O2S3|Q!$O8%1<Sf0f!x]${O3dg01=?!vn%f1O3O4S3}i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!zE$;!sr$cQ2Df0O2S3~Q1Mf1!vM%40Q1!$,P%f2O2S41Q1Mf2Q!uS$!#>e212;f0!|t&FO1f4p+01DO3i2<7__arith!tM$<i2=7__sat18!s7$=i2>!s7&7!s7$>!s='?4cstr!s4$?Q1^Q3TQ1M!~#,g05<hQ2?!#3r$eOBQ3N!#4\&3Qf2Q3NQ3PQ3Df1f0O4!s$,i2@3Hfr!uv$@i2A3Q14!s3$Ai2B2QI!s2$B!s+$5f2f0f1O7i2C1H!s9$C!s?%!#A8$i2D2pc!s2$D!s+$2!#I_<!$W]$26Q1XQ1Y!s2%!$b4$42Q1<eS43!#J$&3@O3Q3AQ1Rf4!#AT-5Q1Z!#AT4}!#>98!yW$Q2Hf0!$UV&Z!$U_/2J!tX'5Q2J!tX$Q!$UV$O2Q2NO3S44!#8B,!#;U,Df1O2S45!#;U0!#H<IEQ43p!#>u41!#>u1!#=m'1!#9s11!uz%!#=I&!tr+2PQ!#=7@!#@f&!#F`6!{346!s+$D!s+$2g05><!w3&x!w3/S4!#jL$g05>^S47!w:$AQ!s<%3Q2:!s1&2O2!#SC+y!sh/!#S@%9Q!sc+!sK%z!sK33!v}JB!#>|%A!v}2!#Tq$f3!#TTop!#Ii$!#?<0@!#TZ'~!#FLI!#IC32PQ!yt3!x:82O2f1!vV0{!vV4S48g01Q9S49g01QZS4:g01RcS4;Q1Cf~g01SjS4<!#>z%1ToS4=!uD$IQ2A!#Z^$I!t/$Nf|O1Q2KQ2AO1O3O3g03BeS4>O3g01UlS4?g01W0S4@O4S4AO3S4Bg01X5S4CQ2Ng01_Fg01Z0!tq$:O1S4Dg01b3g01`8S4Eg01[9S4FQ3<!s%|>O1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eg01\BS4fQ1mO1S4gO2S4hQ4fQ!$k#&!}&$iO2S4jg05?AQ!vJ%!se%kO1!#Bg$4lO4S4mQ2IQ4:Q!wB'Y>S4nQ4EQ4l!sy$]!st%o!s3$}O1S4pO4S4qQ2KQ4:O1O3S4rQ3BQ2Ag02R5S4sQ4sQ2gQ2hQ4DO2S4t!~i/uQ1nO2S4v!#<A%1\!#7C&!sY%!ti%wO2f0O2i2E1z!{&$ES4xQ3S!yr%!#F%%!#Ys$S4yQ3VQ3YQ3]Q3^Q!#F,%!sm$zQ3WQ3Z!#Er%4w!#Er'4{!s/'|!#E5%!#E]%h!#E]+!#EW%4}!#EW/!sk,!#EW%4~!tA&!uc$50Q!#G='4D!#G='4t!tI+5!#^0%S52!tI04D!tI453!tI1t!tI254Q3aQ51f4Q3`O1S55Q4{f7!s3&6Q3Xp-0!w-$!}^$3bg0238S57g023dS58!w{$5@JS59!s1%A3!}z$]O2S5:g024MS5;Q2AQ3>O2S5<O3S5=Q!s_$Q!s?&<Q3=!wN$5>!s9'=O2S5?O3S5@O3g0256S5AO2Q2KQ3b!yI$5BQ!#HB'25bS5C!s_$dQ2Af2O2S5Df1g01CcS5E!#3O$4S5FQ!#HW%!#FkVg01>BS5GQ!#Eg%!#Ed'!zV%5HO3S5Ig01AbS5JQ!#G'+5K!#H2Cx!#IX9=^S5L!sB7f4O6S5M!#G]@!tz&!#Is$2!tw+N!u2-!$J'1!s+%fO1!s$1S5OO2S5PO3Q3pg01:<S5Q!t&$!#K:$hO2S5RQ10Q2i!wd%S!#Hd'S5T!uu,!v}ADmS5U!v}&!t-%!s{%!$NJ'O3S5VO3S5W!tV$2n0S5X!sN$!s+%!sZ+;O3S5YQ5HO3!u|&!ul,mO2S5ZO3O3!wg+[O8O8Q3zQ3}!#IS$!#IG$!#I>$!|Y$;i2F4__x!#;V$Fi2G4__p!#IR$G!|2,!#;i&f0!y0/\!#;g$5]Q1^f3!$Ot$f2Q!vs%^!$Oj%!#4y$f2!~~$S5_Q4sQ4uQ1ef3!u&$O!{<$`!#J,4!s+$F!s+$Gf0Q2!$0`$!#I5$HO1f;ffO5!#J2&H!#Iy$22!s7$Hi2I!s7&0!s7$I!#J2$!#J>0J!#JU%!v-%J!sO%i2K!s`&1!s7$K!sw%!#Jd%!#7='|O1!uG$Q4vO2S5aeg00R5Q1yQ4tO2S5bg05A\Q1n!#7A&!#72150Q52Q53Q!#4X&Q55!#T3'!~]$!~e'Q3e!~<D!#Q4X!~Q+5PO3S5cQ3pQ!{G+S5dO7S5e!{J,x!#SMUo!sz$!t6+ZO3S5f!t0&!tkBfQ3uQ5Y!#Rd,!{/A!z_$^Q3~!zF&0!zF$!zC$S5gO2!#QB'Q1ef1!|=&h!#9~$5h!w}$!#9;/;f0p,1SfcO!yj%<!y_;!yT/!y=%O2S5iO6Q2cg01j7S5jQ4AQ4lO2Q!s1&j!{\%keQ!#Dt%!s<$mO4S5leQ49Q4:Q4BQ!#?3+!y]:4zQ4|Q4}Q4~Q3aQ4{!y]-!#:u$5BhS5mQ5?Q57!#:=&?Q5<O3Q5A!}V%IQ3bQ!sJ4g05CTS5n!#;E$D=S5o!w%$!%-%'5p!sm$!so-!#:c&O3!z{N!#9<-!zlE5W!#5E&]O2S5qO3S5rQ5J!s<'}!#Y-'S5s!yIG5]!#Iv,\f!~4%S5t!t/$Q1}!#Jd/!#WI+EO1f8!y0U!t:&!xt&o!y#,pO2O3S5u!y#1qO4eg02>j!x~%O2S5vO6O6g02?KS5w!sP+!#F$%mQ4rO3O4S5xeQ5xg02@SS5y!sB$;Q!#c{$@Q!#Kr$AQ!#Km;}!#Km0Q4>O3Q4?Q4@O4S5zO3S5{!tA'q!tJ,!#Fv+5|O3S5}f0O4Q!tt$!tG%5zQ5}O4S5~eQ5~Q3N!#TD'!#Q0$1aO2S60!%'P9!sJ&dO2S61Q1iO3S62!sG6kO2S63!${3$64!sG6qO2S65!${6$66!sG6wO2S67!${9$68!sG6|O2S69!${<$6:!sG52EO2S6;!#Y_&!#R$$!yo$6<!v?$6=Q3[O2S6>O2S6?O2S6@O2S6AO2S6BO2fvQ3NQ62Q6Bfr!s1$4Q6Afn!s1$6Q6@fj!s1$8Q6?ff!s1$:Q6>fb!s1$=Q3[Q3B!t`$!#[1'!tS$O2S6CO1!s@$SQ1<f0!tr+p!#{|%4!$\o%i2L1b!|6$Lg03:HS6D!y5$!sz%[Q6CQ6<Q3_!s;%!|3%Q1!uK$EQ3S!#Tk$!#KV&!tI$!#4hK!#;G=!#3$?U!s+$qQ3rO3Q5JQ5W!#9a'!#90C!~b%\Q1]f0O2Q1\f0!wx&!#{C$!~[/GO1O1!~YSO8Q6;fzO6Q1X!#b+-O!za-!{b$!~q$!}Y$B!}Y=~!}Y?6GQ4e!#`W%!t&,1!t&&6GQ4EQ4eQ4fQ1h!y&%H!sT43!sT-h!sD45!sr7s!sr%I!sT47!sT-i!sD49!sD-p!sD4;!sD-l!sD&3[!#Zl&!#Dm%6JeQ6Jeg02AbQ6G!};&Ig02BkS6K!#T0$CKS6LO2S6Mg02DTS6NQ2AQ6LQ1`Q4eO4Q2IQ6MQ!s=,cQ6H!s=6jQ4h!s=6pQ6I!s=6vQ4i!s=6{Q4p!s=6WQ4lO4Q2KQ6M!xH%!s$,S6OO3S6PeS6QQ6PQ3NQ1^Q2dQ1M!#G@$!#Le1!s%~!s%g:!#NK2!s$~!s$&S6RO1S6SO2S6T!#D@$!#DC+!#5W&O2S6U!#m?+!$2g&!u-+!%L0'!%IL1S6VO2S6WO2S6X!za$Q3NQ2dQ6TQ!#yC$@O1Q6U!#Z10a!#W1,!#Inm!#Sc93O6S6YO7!#BP+t!#AZB!#Op/1^Q3~f!$wc&!#l5$6Z!#Ns3Gf0Q!$z$'!#HU,6[!#Gx%3!#6;,!#654?!vN~!vN76YQ5d!v3/!#wYJ6S!#wL+!veQf1Q!#KZ$Mf1!sm$!vb9d!vNIO4Q3NQ!z4$!s/$UQ6W!vbB!v_Zt!yPN!vL$~Q!y61!#Gg/4!#Gg/!xwU!u;Zw!xXVV!xXL!xO$Mf0!#qP$!xO%V!#Ph2!u{,p+01C!u~CO4!#>s%!#4a-g02E4S6\!#>k%C!#>k;!va'!#>n<]Q4dO2S6^!#Rm$6^!{A%!#5x06\Q6]Q4!~#$_!sO&_!v8%2!#=%%S6`eQ6`eg02F9Q6]Q2IQ6KQ1AQ2AO2S6aQ6N!s4%Q4dQ6SO4S6b!sK$!s@/kQ6VO4S6cQ2KQ6aO1S6d!#;G$eO2S6feS6gQ6fQ1XQ3[eQ3[eg02GC!u~&D!u~@A!u~>Q6!u{$heS6iQ6hQ3Ng02HMS6j!#L0%D!t1&E!t1@B!w1@kQ6Ng02IVS6l!$'#$eN!#Az&lO2S6mQ1m!#9h&1Q!%]@'6nO3S6oQ2NO4S6pO4S6qQ1^Q!tk-!t&$Q!s}$Q6oQ3{O4S6rO4S6s!#K4%tQ3N!#XS'!%-y'\!u/-4w!x6%u!#Xo$6vO2S6w!#7t$Q6uQ6nO2!#]y$6x!}T&B!$5:1B!#<2$!#WOG!#kL1!#V~,!},$!#Vq+7!s{%z!#W`%@!#Vt%!#Vr+!~_+!#j'`!#e++!#e:$!#if-6{!#ifXQ3tQ5M!#9WK!#^r,!#^x+U!td'V!{p%|!#_3$6}!tk+~O8S70!#9~GF!#f];!#{C371!y{$Zf3!#>3&!yP%f2Q1\f3!#M9$72O2S7!#fM$S74O2S75!#r%%76!#fQ=6[!yI&JO1p,1Sf=fh!#fQ&!s+$!#MoGS77!zH-!z6>!#eJ74{Q!#rn1!#q8+!ybF!y&\5MQ5dO7S78!#^=N6|!#:/&nO2S79O3!yC$!#dT&S7:!#l`D!xq9!xW$!#l3'1!#C<,7;O2S7<!~b&73!~b-7=!#k}E!xR&M!xR&@fkO5S7>!xU-H!x[L!#kT/!$ig%!zS'5jQ6kQ6!zB$?!zJ&@!#n>%eQ7?!u-,O2S7Aeg02J]S7B!s\$oO2S7CeQ29p-0g02KcS7D!#6J&pO3g02L@S7E!#6k,g02MES7F!sL-S7GO4Q!sy%7GO2!$/M,101S7HeQ6qeQ3NQ6s!#C3%1^Q6wQ6xO2S7I!uF&1m!xN&JQ!$<t%2MbS7K!tK+1[Q6vO1Q3>O4Q3{O3S7LO2S7M!{ofQ!#76=6z!#zg%4GO2S7NO3!sE'<Q5?!#g2'!sc49!s+$:Q!sX%!#7c4!#7eO!}%E!#ntD6~Q7:O7S7O!|>K!|5/Q6ZQ!{|%PQ1^Q75Q7=O2!{q;!#Ct'!{h/4!{eeQ3NQ7JQ7L!xc=!#GL%!#GI1!#~w%!#_;IZQ3pQ79!#_0AQ7Jf0!uJ-!#FC5S7Qg02NbS7R!|T,vQ3>Q!#7g~!#7gd!#7HQ}Q5R!#7=3S!#7=]!#6y+4Q2h!#6y'T!#6y@Q!#6`fg01mJg02P2S7U!$-O&Q3>!#6T%!#>i$!$%]$7Vg01oDS7W!#I=%7UQ1NQ2cg02PL!sb+!sZ'!#g^%!#?S'3>Q2h!s<&!sv%XO<!{?~AQ5H!wj$R!{?DV!{?CO4S7YQ1<!#7d&!#H$4C!#H$'!#:6%Zg02=5S7[Q1;f0O2S7\!#Mh$7\!xX$ZQ1N!$;q$7]!#cj%7^fAf1g02Pn!t7=D!t73_Q!t2%1O2S7`O2S7a!t5$`!t5$_Q7]O2S7bO2S7c!#OV$!sG2!$UB$O2S7dg01n5Q7aQ7c!tM42Af!$6Z$3!tX,!tZ3eQ!tP%f!t/-e!s`/2hO1S7gO2S7hO2g01n!t]$7fQ3_p-0Q7fO2Q1S!s1$aQ7fO3eO3Q7W!|:&1M!tU0M!s=%g01oiQ1Mf1f0O2O1i2M1y!sJ$M!sP&7`Q7`!z:&7`O2Q7bQ7hg020G!t$&!s%/1!u%1!s18!sJ$Q2A!s{%g020m!t['21PQ1e!t[&4O2i2N1m!s]$Ni2O1n!s1$O!wa$e!tb'e!um$!s1$_Q7eO3eQ7]Q7gg0224!|}&!tk&N!}'$!tc9!t]&Q1Nf0O!$FA&3!}1&7XO<OBO<O6f0O4S7iQ7d!}6&E!#OG1EO!yd$j!#r-K!s%%!#>R07N!#?@3>O3!#?+?<!#?52!sX3S7k!#?:+S7l!#?=-C!sZ$Df1!$;R%3O2O4S7m!#e:Z!#PRE!#N{0!$9e%!&7V%2S7n!#O3%!#O0$7!#O]$N!$/CHNQ3u!t/&7oQ5R!$7Z'O7S7p!#KYC!u3E7n!#R_4!$2%`r!uVUc!uK-q!#<0Ji2P4__x3!s4$PQ!|%,!#62+f0Q5_!#4E'r!$VX$M!$zH$7r!#5I'!#Ru+3!$Rj2!ss$f2f3!s`%3Q5^O2!#D1<!s+$P!#D7-!#7=%:O2S7sp,1Sf8f@!#RZTi2Q3Hx!#:>$QO2i2R2Hx!up$!&-h$3O8!#am&7!uy$!#Jq&Q!#Jl07@O1g02QUQ4sQ6n!$<G$1!#J{%!#8M$teQ!#Lm/Q6oO4S7u!#MJ%Q!#ME+rO3!sQ2!#M;+rO3S7v!#M;+v!#M;4weQ6se!#cw%g02R!#D],k!#b0%!st$O2S7xQ6pQ2IQ7xQ6rQ2KQ7x!#Jo$S7yO4S7zeQ7zg02S\S7{p,2fxQ1Cg03PMS7|Q4XQ2IQ29Q2N!s/-KQ29!sk'}g03QbS7~Q6OQ6eQ7yp!$wB$!#a17C!#a10S80Q4>!#a2$Q26!$ww,g02V7S81Q4fQ2<O1S82!uP$LQ4F!#A_$!s4,!$I}%!s9/>!s4/4G!s40H!s40I!s40J!s40K!s40L!s40M!s4,e!s/&6H!s8'h!s8'I!s8'o!s/'i!s/'p!s/'EQ6mQ4gO!uW-4V!t:0W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!s40_!s40`!s40a!s40b!s40cO!xL$6L!#}02!s$US83!$$-$WAS84g02XHQ!#fx$3>!y&$D!}4$2KQ84O1O3S85Q3<Q4kO1S86!tb$aQ!#jY+c!s/'!#jb&3=!#gi%6RO1O1S87!$#S%!sJ/!#Ha%!sB8>!s=84G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=%!#rr$!s$cS88!t/$lQ6o!s/-KQ6l!}-%9O3S8:!s8$K!sD$lO2O1S8;Q89!s<'!s%%LQ2AO2Q1AO2Q6L!sL%<O9S8=Q5}Q3_Q6Kg02YOS8>Q3c!$@y$2S8?Q6NQ!s9,Q!sU$O4S8@!#?h$8?g02ZYS8AQ1CQ!#:S$3{Q7}Q7~g02[[Q26!#:;$g02\hQ2AQ80O2Q7yO5S8BQ!$B4&8Q8@O3dQ3|g02]HS8CQ16f0O1Q16!$j0-6f2O1f1f0O!%<p%Q7[f3f2O2!s/%1O2O3S8D!$=H&!sI'2f1!sI%2f0O2!sc%16f3O1!sA$!$G,%S8EQ8D!sB&4O1!t$$!sB&g02]ff2!tJ%f0n20!#>X&12!s-%0i2S2b!#L#$Si2T2b!$Vh$T!#ML$S8FQ!uM48EpB112S!s+$T!s+$OS8Gf0Q1;Q27Q1[Q26O1S8H!#V}&6!#N,+[!sK%!uO$Q1;Q8HO2O3d!#`M%CS8If4f3!u&&L!$p1+1^g02^JS8J!#y%%G!#y%?DO!#y%=8Kg02_PS8LQ8=O1S8M!wb%^!$vc0g02`US8Ng02a^Q6Og02bgO2S8OQ8MO2O!$vR%8P!$;`%1T!wy%S8QQ3FO3S8R!#F7,0!u9%ckS8S!#B]%FQ8KQ8=O4!$rS%!%?N,!$?]&!ty$e0S8T!ty&UO2O1g02f3S8VQ8K!sn$g02g;S8W!sJ&X!%<<'O!$pp+!%Td/1^Q!vg+H!vg@E!vg@YQ!vZ0!v%+8Q!$HH%J!{D'Z!v%2Q!u|+GQ8Y!u|/!$uQ,H!#Cg%G!%Bf$8[!v>5YQ!v1%Q8VQ8Y!sv&!uw9!$vnIJ!tC&I!tC&\!$vq-=!$vX%S8]!$v[XH!$v[2H!%6q-GO!%>+ZGO!%>+IL!za%^!$w36S8_O!%LW6!yH2J!yH@G!yH@`!yH=8^O3S8a!y?<IQ8`!y?/!w`-!x}+`!x}/`!s\&!x}3!uC0K!uC@H!uC@bQ8Mf1!uC5!w3+!&>A%S8c!uL<JQ8b!{e:K!zH&!&Af$S8d!zH-!uf&b!uf/b!sv&!uf1!{]JN!t;&!%?7$S8eQ!{I[L!{I3L!{I/K!{I\K!{IKP!{I%f!{I9g!{I8!x~+M!x~@J!x~@hQ8Mf3!x~51Tf6f1O2Q8fO3S8i!x{<M!tS&N!tS@K!tS@j!|20e!yJ+4!yJ'j!yJ/j!tE%!yJ3!u757!%2M,!&A^%S8k!u@<N!u@&O!u@@L!u@@l!{~:O!zi&!&El$S8m!uZ+!$Rd&8l!uZ/l!sS%!uZ0!{|JR!t9&Q!t9&n!{|\P!{|3P!{|/O!{|\O!{|KTf!%OM9S8o!{y8!xo/!%SJ'S!xi'p!xi<Q!xi&R!xi@O!xi@q!{'0n!xO+8!xO'q!xO/q!tE%!xO1!ta/R!ta&S!ta@P!ta@r!zL:S!y9&R!y9&s!t{+!$Y>&8r!t{/r!sS%!t{-!zJJV!t7&U!t7&t!zJ\T!zJ3T!zJ/S!zJ\S!zJKX!zJ=u!#7E8!x8'T!x8&U!x8@R!x8@v!ys0t!wv+<Q!$`z-V!t0@S!t0@w!x_/w!t~%!x_0!xJ3W!xJ&V!xJ&x!tc+=Q1[!#cX%y!%VP%VQ!%VP%!#zJ1T!#xn0O!%VY%8z!tE&S8{!#tu+!us%!t62!us+W!us@T!us@|Q82!us+|!u#%8!tM$}!uv<X!uv&!&Io$S8~!tf+>Q!un+W!un:U!un99!%@S&!y}%ef0O1Q8{Q8FQ!#Qd'=!t+$!#Q\$<!#Q\2=!#Q\+y!#Q\/!#;\&!%I6$<!%I6,<!%G\$8yO3!$l^%8y!{`$!ug3Z!ug&Y!tr$!ud+@f0!uc&Y!uc:W!$nw&91!uf&S9!ui'!uf+012LS93!#Kx%O!%en5Y!tN&X!w7%94!tQ+?Q2=!tR&X!tR:V!w7:5!tO&fNf@Q2=Q92f0!#{9%WO!#{90WO!$n>N!$VT4!$3N-!#uO>6}Q5J!#y6&f!$nP+5NO3!#x2'!$9eM1!$z9'ef0Q5t!uy&!s8+!s3%\Q1]f!#5Z$!$ni%!s+$!$9p+_!$9p$O!$zNSS96!$wM-f@!$wJ$97!$wJ,S9!$uy/f@!$wJ$99!$wJ$9:Q1^Q2SQ2^O2S9;O2g054jS9<Q1<Q97!~g0Z!~g@W!~g?9=g055HS9>Q83!tu$!yA$!tv'f<Q1aO1Q3_!tu$!u4'2S9?O6Q98!$v-'!s?%Q!$ux/!ua'!{Q%Q9?Q1TfA!t3$f0O6i2U1A!vO$UQ3NQ9:Q9;Q!uV&!#=+&9=Q!th&d!th'i!&}Y$!tb+iO2S9@O6Q9:!t\'i!tV0i!tP,@!tP&d!tP%!tK,!w/$!tK&2R!tK4k!tK'o!&~f$!tK+oO2S9AO6Q2S!tK'o!tK0o!tK,A!tK&k!tK4UQ2]!tK'T!tK4q!tK't!'#s$!tK+tO2S9BO6Q2U!tK't!tK0t!tK,B!tK&q!tK4WQ2\!tK'V!tK4w!tK'z!'%$$!tK+zO2S9CO6Q2W!tK'z!tK0z!tK,C!tK&w!tK4YQ2[!tK'X!tK4|!tK'~!'&5$!tK+~O2S9DO6Q2Y!tK'~!tK0~!tK,D!tK&|!tK0!tB&Z!tB3!#@r%1Q1[!#9M%!#AC$Z!s@+S9E!''V$!t\'9EO2O6!#At&ZQ9EO3g01N\!t`$!sm1[!&}7$9F!t2%<!~^,B!s@&Gf0!u2'f0Q9Fg02j?Q9FO1!t2+!uF$20O2Q9F!#:a'!t-%\!s>%!v%,!&iR&!sw%{Q!t-$!u{&!s+%!$|B0Rf@O1eS9H!v@&!'#;$EO2S9I!vJ4E!vJ,1eQ91Q1]!v@%Jf<Q2E!v@,J!v@-9IQ9J!u,,!#:Z$!#:S&X!%=w&1]O2S9KO!%&S6!#FK,Y!#FK4!xf&!%&V19K!sa3X!sa1Q6E!#;L%X!#;L1XO!%&d~!%&d&rQ5J!#;@,I!#;>I!#;5/6F!%6>%!u`$5\!#:x+!#:r'`O!%&cX!z2%E!|R/S9L!#JW$f:f1g03@If1Q2MQ2MQ3|f0O5O2i2V2H!%f1$V!s+$0S9MO!u=%!$1l$Ci2W4__rc!s4$W!sK$5i2X4Hinv!s4$X!$>4$n211100001012!#p/%!sF$!%fX$@!sLCi2Y2H!$2=$Y!sxH2!sL'0!sL-123000i2Z1e!u#$Zi2[4Hsok!s4$[i2\3Hfb!s3$\i2]3Hv!s3%]i2^5Hpins!s5$^i2_4Hsc!$41$_i2`3Hs!uy%`i2a1E!tP$a!&0W$0Q48O1!%@,,!%Xq,3{Q4nQ4oQ4pO4S9N!#uN'3S9O!%XT$Q4vQ!%WR+4!$P6c7l!$P6M!%Nl-!$s^C!%MOF!s+$!$e`4^f2Q7;O2Q40Q!%LDVfp+01F!$9@/!$V^Z5aeQ5bQ5iO6Q5keQ!%E1/!wh,!wWF2!$\>4=!$lQ&p!$Cz0!$l>3!$wwCg027;S9P!w}9KO6!x#N!sl;sO6!x@E!uE$]g027_S9Q!w{%Q40!#5++5_!%DD+Q!sH'!xQ5!#59'CO1f6p+01AO!$~@-!#54;Q30Q5uO1!%D3/9NO4eQ!%C~$Q!%Cy69OO3O4S9ReQ9RQ!%Ct$!%B~'9NQ5|O3S9S!%Bk59SO4S9TeQ9TQ!%3Z$!$w?$!$v=&Q6qQ!$sz$6wQ!$s6/!$r|R!$ZqO!$pmF!$E^&S9U!xk+!$pLZ6ZQ!$oMP7!$oMW9V!$^do!#5TO!$^B-!$JrVNQ3u!$vH,9W!w;,:!#6%_5gO2S9X!%~W$1QO2S9YQ!$nUVkp+01KO5S9Z!w`-!$nX\7AeQ7CeQ!$lb67IQ!$kqt7kQ!$k=:!$kz%HO2!$kw'7N!#6u8O3S9[!y/N!|M-!$kSE!sj:!x|-OO8!$kXQ6ZQ7P!$NC$!%0@$^!$zF/3Q1\f4!%$f&9\!%aj%!$Or%9\!$rt-!#77:!#YD1!yI':!yK+!yHe!$l;+7QQ!$j?3!~Y~!~Yf!x-/!$i_[9XQ9YQ!$iLC!}TgQ!$f+$!$e#$Q!$^$2!$]nR!|=-!$\<E!#:9D7n!$Ye3!w_:!$[-`7n!#7:/!x1,q!}9M!s+$!$YZ,41Q!$Y]-1Q7!$f|'9]f!s2$Mf2!}/$]!$Y],Mf4!}r-f3f4!s<+ef3Q5O!sO%!}UA!s+$!$YZ1!$YP$7f8!}^%6!yR-!#<bG!s+$Q!#ry%!$YH07teQ7ueQ!$WU0Q!$Vo$Q!$Vj+Q!$Ve73{Q!$Ve-9^Q!$V`3!$V:;Q!$V5%6O1S9_Q83Q85Q86Q88Q8:Q!$Eo$8<O9S9`Q9SQ3_Q!$E:3!s@$O4S9a!#nC$8?Q!$E51!t`%!$Dm/9a!$Dm$Q!$A'<Q8JQ8KQ8LQ9`O1S9b!$@87Q8NQ8OQ9bO!$?|'9cQ!$?e3Q!$?`09`!$?`@Q8T!tD&d!#rm'!$?V$Q8W!s@&eO!$?QH8YQ!u209cQ!$>QB!tm-!$>78!te-!$>7%!t]:!#}6>!$=u07!$=u&9fO3Q!$;TB8`!uK5!$:]A!uK/!$:]7!uK-!$:]%!uK4!tL'bQ9b!$9t,9cQ!$9]B!tL/!$9C7!tL-!$9C%!tL2!vi@eQ!vU%!$6`;8hQ9b!$5w,9cQ!$5c?8j!u%0!$4z7!u%-!$4z%!u%3!t:,!$4]>8l!t:0!$3Z7!t:-!$3Z%!t:0!v;@n!v;&!$0z;9cQ!$0c?8q!to0!$/z7!to-!$/z%!to1!$/z08r!sx0!$-w7!sx-!$-w%!sx-!ug@t!ug&!$+?C8v!tU0!$'V48w!tU/!$&m%!tU0!s`%!$%C-8HQ!$%n+9g!$%nD8|Q9_!t3%!$$u1!$$[0HQ!$#~79gQ8I!#i=%42Q8H!$##+HQ!#}`$7!#}`,!#}F07Q!#|i17!#|i$96Q9HQ9LQ!#dH2!s+$!#d@%!s+$!#d8i!s+$!#d2c!tl$!#E,$[!s+$\!s+$]!s+$^!s+$_!s+$`i2b2N!#cX$bf0O1n10212L12001021112Z1112O!sT$L!s+$0i2c3FIN!s3$ci2d3_H!uz%di2e3_H!&Nx$e!tm7!u;/i2f2MS!s2$f!sREg3_H!#mU$g!sSEh3_H!{R%h!sSEi3_H!$Yj$i!sSEj3_H!s3%j!sSEk2_!&QW$k!x??2126!sL%i2l2H!&Qk$l!t+Em3HP!&Rq$m!sSEn3HS!&me$n!sS=i2o3HL'!ta$oi2p2P!v6%pi2q3P1!tt%q!uB+0!t;;r3P1!y$%r!{0Ci2s3P1!xG%s!sSEt3P1!xG%t!ujEu3P1!u7%u!t$Ev3P1!s3%v!t$?!#o|$w3P!&WF%wi2x2H!&WF$xi2y2Hk!s2$yi2z2H!we%zi2{1!s=%{i2|1s!s1$|!s+$Ni2}4reg!s:%}o").
Qed.

Lemma zloop : forall j (k : nat) regs m s,
    (Z.of_nat k + Z.of_nat j = 286)%Z -> (0 < j)%nat ->
    BRm m (zst s TL k) -> IREGS regs -> getr regs 14 = zw (4 * Z.of_nat k) ->
    exists R m',
      msteps s6u_segs (mkst regs ((waddr! (AddrU.f_init_block + 0x2c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_init_block + 0x40)) : word) m' s6u_rom)
      /\ BRm m' (zst s TL (k + j))
      /\ IREGS R
      /\ (forall r : reg, reg_in r [14; 17]%bv = false -> getr R r = getr regs r).
Proof.
  induction j as [|j IH]; intros k regs m s Hkj Hj HB HI P14; [lia|].
  destruct (zstep1 regs m (zst s TL k) k HB ltac:(lia) HI P14) as (R1 & m1 & Hms1 & HB1 & HI1 & Q14 & Hfr1).
  rewrite zst_S in HB1.
  destruct (Z.eqb_spec (Z.of_nat k + 1) 286) as [E|NE].
  - exists R1, m1. split; [exact Hms1|]. split; [|split; [exact HI1 | exact Hfr1]].
    replace (k + Datatypes.S j)%nat with (Datatypes.S k) by lia. exact HB1.
  - destruct (IH (Datatypes.S k) R1 m1 s ltac:(lia) ltac:(lia) HB1 HI1
                ltac:(rewrite Q14; f_equal; lia)) as (R2 & m2 & Hms2 & HB2 & HI2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [replace (k + Datatypes.S j)%nat with (Datatypes.S k + j)%nat by lia; exact HB2|].
    split; [exact HI2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma BR_st_fc_at : forall m s t i v a,
  BRm m s -> 0 <= i < tsize t -> a = S + toff t + 4 * i ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc s t (arr_set (tree_fc s t) i (wrap16 v))).
Proof. intros m s t i v a HB Hi ->. apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); assumption. Qed.

(* [comment removed for export] *)
Ltac ib_zero_step M1 t c base :=
  lazymatch goal with
  | H1 : BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
      lazymatch s1 with
      | zst _ t _ => idtac
      | _ => rewrite <- (zst_0 s1 t) in H1
      end
  end;
  lazymatch goal with
  | H1 : BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
      lazymatch s1 with
      | zst ?b t ?k =>
          let H2 := fresh "HBR" in
          let i := eval vm_compute in ((c - base) / 4)%Z in
          lazymatch goal with
          | |- context [wbytes M1 (zw ?a) (Z_to_le_bytes 2 ?v)] =>
              pose proof (BR_st_fc_at M1 s1 t i v a H1 ltac:(cbn; lia) ltac:(cbn [toff]; lia)) as H2
          | H : context [wbytes M1 (zw ?a) (Z_to_le_bytes 2 ?v)] |- _ =>
              pose proof (BR_st_fc_at M1 s1 t i v a H1 ltac:(cbn; lia) ltac:(cbn [toff]; lia)) as H2
          end;
          rewrite (zst_S' b t k i ltac:(reflexivity)) in H2; clear H1
      end
  end.

Ltac ib_fwd HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      ib_fwd HB M1;
      let c := lazymatch a with S + ?c1 + ?c2 => eval vm_compute in (c1 + c2)%Z | S + ?c1 => c1 end in
      let cz := eval vm_compute in (Z.leb 2504 c && Z.ltb c 2624)%bool in
      lazymatch cz with
      | true => ib_zero_step M1 TD c 2504%Z
      | false =>
      let cb := eval vm_compute in (Z.leb 2748 c && Z.ltb c 2824)%bool in
      lazymatch cb with
      | true => ib_zero_step M1 TB c 2748%Z
      | false =>
      lazymatch goal with
      | H1 : BR _ _ _ _ ?F ?mem0 ?S ?p ?PBL M1 ?s1 |- _ =>
          let H2 := fresh "HBR" in
          lazymatch c with
          | 5900 => pose proof (BR_st_sym_next _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 1236 => pose proof (BR_st_fc_at M1 s1 TL 256 v a H1 ltac:(cbn; lia) ltac:(cbn [toff]; lia)) as H2
          | 5912 => pose proof (BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 5920 => pose proof (BR_st_static_len _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          | 5928 => pose proof (BR_st_matches _ _ _ _ F mem0 S p PBL HLb HFS M1 s1 v H1) as H2
          end;
          clear H1
      end end end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Definition IB_DIRS : list bool := repeat false 48.

Lemma ib_tail : forall regs m s,
  BRm m s -> IREGS regs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_init_block + 0x40)) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (let s3 := zst (zst s TD 30) TB 19 in
               set_matches (set_static_len (set_opt_len (set_sym_next
                 (set_tree_fc s3 TL (arr_set (tree_fc s3 TL) 256 (wrap16 1))) 0) 0) 0) 0)
    /\ (forall r : reg, reg_in r IB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB (P10 & P11 & P12 & P13 & P15 & P16 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  irun 200%nat IPINS IB_DIRS [S; 0].
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      ib_fwd HB M; exists R, M; split; [rewrite <- P1; exact Hms|]; clear Hms;
      split; [cbv zeta; lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end | fr_weak Hfr]
  end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem init_block_run : forall regs m s,
  BRm m s -> getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_init_block) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (init_block s)
    /\ (forall r : reg, reg_in r IB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m s HB P10 P1.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _).
  destruct (ib_pro regs m MS P10 P1) as (R1 & Hms1 & HI1 & A14 & Hfr1).
  rewrite <- (zst_0 s TL) in HB.
  destruct (zloop 286%nat 0%nat R1 m s ltac:(lia) ltac:(lia) HB HI1 ltac:(rewrite A14; f_equal; lia))
    as (R2 & m2 & Hms2 & HB2 & HI2 & Hfr2).
  cbn [Nat.add] in HB2.
  destruct (ib_tail R2 m2 _ HB2 HI2) as (R3 & m3 & Hms3 & HB3 & Hfr3).
  exists R3, m3. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
  split; [rewrite init_block_eq6u; exact HB3|].
  intros r Hr. rewrite (Hfr3 r Hr). rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity). exact (Hfr1 r Hr).
Qed.

Theorem tr_init_run : forall regs m ds,
  BRi6u F mem0 S p PBL m ds -> getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_init) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (tr_init ds)
    /\ (forall r : reg, reg_in r TI_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m ds HBI P10 P1.
  destruct (ti_pro regs m ds HBI P10 P1) as (R1 & m1 & Hms1 & HB1 & HI1 & A14 & Hfr1).
  set (s0 := set_bi_valid (set_bi_buf ds 0) 0) in HB1.
  rewrite <- (zst_0 s0 TL) in HB1.
  destruct (zloop 286%nat 0%nat R1 m1 s0 ltac:(lia) ltac:(lia) HB1 HI1 ltac:(rewrite A14; f_equal; lia))
    as (R2 & m2 & Hms2 & HB2 & HI2 & Hfr2).
  cbn [Nat.add] in HB2.
  destruct (ib_tail R2 m2 _ HB2 HI2) as (R3 & m3 & Hms3 & HB3 & Hfr3).
  exists R3, m3. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
  split; [rewrite tr_init_eq6, init_block_eq6u; exact HB3|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity). exact (Hfr1 r Hr).
Qed.

End WalkIB.

Theorem init_block_run6u_ok : init_block_run6u.
Proof.
  unfold init_block_run6u, A6U_INIT_BLOCK. intros F mem0 mem S p PBL ds ra regs HL HFS Hret HB HU P10 P1.
  replace (zw AddrU.f_init_block) with ((waddr! AddrU.f_init_block) : word) by (apply bv_eq; reflexivity).
  exact (init_block_run F mem0 S p PBL ra Hret HL HFS HU regs mem ds HB P10 P1).
Qed.

Theorem tr_init_run6u_ok : tr_init_run6u.
Proof.
  unfold tr_init_run6u, A6U_TR_INIT. intros F mem0 mem S p PBL ds ra regs HL HFS Hret HB HU P10 P1.
  replace (zw AddrU.f__tr_init) with ((waddr! AddrU.f__tr_init) : word) by (apply bv_eq; reflexivity).
  exact (tr_init_run F mem0 S p PBL ra Hret HL HFS HU regs mem ds HB P10 P1).
Qed.
End FXG.
