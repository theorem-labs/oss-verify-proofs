                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TrSmall6u () := KReplay.lz_vm "#%b6C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tLD!ua>1Z!uZ/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!sjY7BitsLib3BRH!w#83and00C56Stdlib6ZArith6BinInt1Z2le!v8@1!s`<3add!u&Y8DSLayout8dsl_SIZE!t3=pow!t3b=p_pending_buf!zC9or00!t5Y6MemRel;sub_franges!{N:x!{h49Datatypes6option00I!{pU6CatSim6msteps00C:!siT4D17b3D6U6Segs6u8s6u_segs!}O`mkst!t[f7s6u_rom!|-a2BR!tZV8ZlibSpec6zmodel5Trees9bi_windup!x?<4bool!yj[9!~v%Tac6reg_inC;!vd]9TrSmall6u3FXG9BW_CLOB6uK!u1A2!vLf9SendModel4BINV!sxf<DeflateState;ds_bi_valid!t&s9!t&%buf!#68=t!tDs:ds!#4Z&!|G_7TrApi6u6ubt_S8I!#8->!#8h<6modulo!tWm1!sqg7ubt_pb!srh8ubt_win1!#:ebp!~m$ow!tcg9ubt_strm!tdc6p!sm$!tbp8!#7'`6BR_out!uOb;dsl_scalars!sqb:dsl_arrays!#5FfTreeM!s0$tree_len!toc9dsl!~q$A!#@,_9!s7$!wB]!sm&6mappedC!#E>7notK!#@nB2!yVa8BR_cells!u<`4cell!ty<3nat!#J-3!sE21!tN`5!u9%!z-e6ZIface7arr_ge!#:+s>!#:++_buf!#?kl8cell2_hiC4!#9r%9micromega9SatDivModCZ_mod_nonneg!s,&!#:K;>pow_pos!sN&I!#O5<!#;7<:pow!sf&K!#Qa:1!#Cx;:comparison!t2>7!sL%e!#B\<list01I!v85:ZM!s1';!s|%!wK$!#Jt=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#4D<!v>%!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#K8A1!sxA=!sx0C!zt<4find!xSF!w6F3!#R]^3rdn!#;VC1!#`~:?!s<26BvBase=bytes_le_to_Z!#Y+<div!xzI1!#=b78eq_ind_r!#5^73and!#[^=7div_pos!#3}?!se=Bdiv_lt_upper_b!yO%!wpC5!v%=mul!yC+!sC&:!s,%_dec;Z_lt_le_dec!#4+16Specif7sum!#T{$I!#<Nq=d!s3%_state!#ZWW!#Sx=upd4!#?Jqs!#?Jg!sx&5wrap8!w~<4land!#QR<shiftr!t\m6wrap16!{t86!{t%!#CzX:Bits!wX$2=!#[}'_eq2!#A2Bdiv!#A20!}B,5Lists7ListDef6Forall02I!#EkX!#\[$8sidecond!#d7[!sn'c_denot!#^9b3mkEC!#HT;app!#AyA2!tOc2F!#`Mc3F0'K!w\i1K!#rx?5Instr;branch_!sX$2!tHY!#nS,4expr0;!snj!t^k1!vpj5!vpT3!sXT5!ujj!tHU1!tHj8!snj=!w|j3!sn`6region!|\V4!u~j<!#vl?3!vDj6C!t|c2ed!#X3_<cell_read_at!#=^<of_n!sF>9mod_small!#;u5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Gm8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eap!#tg<3na!#So8!#V}:2!#K/C5Psatz06!sOK2!tLN1!#K+?3!#E5=xor!#JS<ltb!#PQE7!#\U75False00!y%85proj2!{v=ltb_ge!sFAlt!tjF6!#N^<add_0_r!#3%c6szwrap!#D]\AuxA!sj%64_32!~G'!$0<>;bv_unsign!#4NZ!#B|+9symex_ret!#H%B1!#G9_9scs!#G:h=!t^%_o!#5>$!stb7pins_ok!#_\<prod00I!#;@h0K!t6A1!#:Rdv!v2d8vb_goa!#mxZ!so-f!soj7rg!so$I!#A-f!#OB`7flat_ok!#NU<s!#S,Z!tv'sok!t/@fst!#^qJ>Riscv!sE+8store_ok!wWc>!#3=$!su'!#8R2Peano2l!#n#54Znat5Nat2Z6inj_le!#=AA7!#@c%!#8]<to!#Au?3sub!{/d!z>&!{/d;!vV&ound!#sRl2bC!#GZ_9sym!#_g%1!|qasentry00K!slg!tZa!uK-!~Pa3run!xfd!uH$!t]%!~7<6length!$3q=N00!#>Y@5bv_eq!#57`regs!#3%[!x1+_reg!#8Fdchang!#@td7sr_pi!$,_Z!uJ&5sr_i!#8%ainv!vyc4s_pc!sh`9mem!#Bj^!v-+_log!#r}U7CatExec6wbytes!#r]RZ_to_le_!sc%!u8X!#Bv-zw_u!slY!$0`&=BR_st!$?[]!$C$@se!t&+!#rcD4!uAa8!uA&b!u<s?!u<-_buf!tua<!tu%!$E3%!tyr:se!t%+!tt`>!tt+!$H,w<!tv&!t'%!{$gbi_used!$1o9x!#KdZ!t4'7BR_eqst!sla:upd4_congrC3!#;R$7tactics<f_equal_help!#unl3ar!#vdm4parr!#vb;sym!#DFl:w8_land255!s{m7w8_hi16!#=&b:!$TE$_!#Hm[!#yL:1!thc6NoVals!wj,7!#KR%?Relation!#eG+flexivity!sTEBPreOrder_R!s]&!#]z<;le_preorder!#V1;!$;t-2!vbq0!$L`f5BRi6uC<!z8k6WalkIB5IREGS!$NQgTI!$Zg%!#A?Y!$IH%field!$M]gl!s1$!uRg7dvals6u!$-}qlen!x?t2iC!}ic7NoRead!$LB`B!x6%_write_!s3$!#WC'!#dB$4List9nth_error!t<`F!xZ%_others_disjoin!$U-bA!y\,_within!ts`8list_up!$ncb@!vy0g!#jOZ!$nN+!uY&avoids!#KJ]D!#Sz$_!#Jse!$qH0va!$QUg!$e#3statu!t$tC!$Q]0_size!t2s!$Ri-!#5;X!t,@7!yu$ap!w;wgzhea!#I7s:!t$$index!u'wmetho!u't=ds_last_flush!u-ww!z<x!t$%bit!}Lxw_mask!|@w!$j3$!v1%!#4E`6p_p!#v0[!sl/!{rw8ds_ins_!yht<ds_hash!ykx!t'+!ynw!t'+!yqw=!v5+hif!$c|wblock_star!t,t?ds_match_!#=T$!v;wprev!t3%!t+sB!u4+availabl!zVt;ds_str!wCx>!u5+!t,x<ds_looka!#3lv>!xG'!yNyC!v9$x_chain!t2zA!t2&lazy!z^y8ds_level!zTzategy!}iwgood!v1y=ds_nice!t+}l!yO%ode!t+wd!t+|!#88$!t,|;ds_heap_len!t&|max!v5wlit_buf!#?^v!|X$ym_nex!%5Vwsym_en!#L_wopt!x;w=!#Ry%ic!t+w:!#;:&e!#J\winse!#<8t=ds_high_water!t+s7ds_s!#t#c@!%2V$!#[^,!tur?ds_dyn_ltree_fc!t-~ee_dl!t-{d!u6~!t-,!u6u=!#8n$!u4z!t+/d!#@>wbl_coun!#]Dwhe!{Vu8ds_depth!#fu_Acell!}L'othe!#ia`@!s7$_out_w!#e7]!st&=!%;G$!sq'!#fzUStoreOk<!sh%_grows!$}Z;tra!$8Ga6sr_get".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
  ltac2:(KReplay.run1z (kr_t_TrSmall6u ()) [] "#3hop%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004gS1AQ!t8$5JS1B!s~$!tK$CO1S1Dg005hS1Eg006DS1FQ15Q1DO2dO3O2g006gS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1B!tt$Q1EQ!sb&!s7%!sg&p,2raO3p,3HLbg007kp,1Fp,1Sp,1pp,3PBLO4g008mS1HQ1Hg009HS1Ig009dS1J!tH$2S1KQ!s:$:BS1Lp,1Sg00:_S1MO2S1Ng00;gS1OQ!uU&!vU&P!s6$1!s%1!sB&QO1S1R!s2%SO1S1TO2S1UO2O2S1VQ!tZ$Q1IQ1Jg00<DS1Wp,1pO1O2S1X!s?$LQ!s:'!u=&2S1YQ1UO2S1ZO2S1[!uE%=QS1\!sX$N!sX+O2!s7$Y!uT%O2S1]!sS&kS1^p,1FQ!u]%!uH'2Q1C!t{%_O1S1`O2S1a!sC$!y,$bO3!t~$!sa:!s%%!uv%!s2/!xu$c!s~%dO1!s/%eO1S1fO1S1gO1S1h!s<%iO2S1jQ1P!t8A1Q1f!so%O1S1kO2S1l!sE$!{%$mO3!s`+!vZ13O2!u~%nO2S1oO2S1pg00?4S1qQ1>!s%$q!{A%?NS1rQ!|A&8!t7%sO1S1tpB1000S1uQ1u!vm%@0S1vg00A3S1wg00B?S1xp,2fxf6!{#$<!vD42!yB-!s5+2Q1_!uM'!s$5S1yQ1EO3S1zp,3memg00C@S1{O5Q!t='1!{p$f0Q1{O5S1|!ve$g00DKS1}Q1w!wt72!th7!s//!{5,~O1S20!te22!s'$2!s<33!y09!sO54!tc:1Q2!sP0!sT%5!~8%4mem0!~?1f0g00ELS26p,2dsO1O;S27!x1$5O1S28Q1?g00F_S29g00G?S2:!sZ$HFS2;O2g00IZS2<O3S2=!#41+3f1O2S2>Q1@f8f1O2O3!xp%i201rpB1120O2O2i212m'pB0121O2i221R!s3$2O2f0Q1VQ1p!{9$[Q1oQ!z,0!y_&Q1v!wh$!x9&:Q!xV'!x;$Q!x;&Q27Q28Q!tp+!tg%<!tg/!tb,!t\'!tW/!tN%HQ1]Q1n!tWG>!tWO@!tWM]Q1np,5Hbinvg00J:!x5%!x'%2!#5r1KLS2?!xF'2S2@Q1IQ!s8+!yX$9O1S2AO2S2BO2S2C!sh2LhS2D!sh-Eg00NBS2FQ!s=+Q1OQ1PQ!sk%GO2S2HO2S2I!sm/N^S2J!sm-K!tW$!s8'!#7J'2!s'$MO2S2N!w'GC!w'OE!w'L2CQ2N!sn$IQ2M!tWGG!tWOI!tWMIQ2Mg00P9!}k-HUBO3!}L%QDS2Og00QbS2P!#8<$bO2S2QQ1JO3g00RB!s_42FQ!#=P&g00SM!sG9!#;T,S2Rg00TY!sO9g00Uf!sQ'g00Vn!sN<X<S2S!sQ-Y!tk51?Q2OQ2PQ!sO'!uG&T!uG'ZPQ1wQ23Q24Q!#5+=!wR%!yu$p,4HBR0O<!#7z$[U!sg1!sN%!sb'2dsO8S2U!sR%\`Q1w!sI/2dsO4S2V!sE%]jS2W!{k+Hg00_A!sW/p!sW+X!sE%`J!u#03memO3S2Y!sD%aQS2Z!t<,Q1MO3S2[!y]$!s>&!#=03S2\!#<g$bUS2]!y|$t!t-&f0O1g00bnS2^Q1sO1S2_O3O1Q!sN,3memf1O1Q!s@%!#7G&31x!zT$3S2`O2S2aO2S2!wM$cO2S2dO2S2eO2S2f!#3w$2UQ2f!|4GR!|4OT!|4M!tN%HQ2VQ2e!tWGV!tWOX!tWM!tN%HQ!y,,2d!t^GZ!t^O\!t^M!tU0HQ2XQ2c!t^G^!t^O`!t^M!tN%HQ2YQ2b!tWGb!tWOd!tWM!tN%HQ2[Q2a!tWGf!tWOh!tWM!tN%HQ2\Q2`!tWGj!tWOl!tWM\Q2`g00c!#6^bdWS2g!#5\'Q1ag00eYS2hQ!s%7g00f8S2i!#E|$jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2p!#>o+O5S2q!ul$!t9/!#L^$!#?n$rQ2p!#:b+5S2s!sU4jQ2j!#@T+O5S2t!sJ4lQ2l!#Ag+O5S2ug00fW!sI-!t2&!#Ss'2hQ2i!#7H&g00gZQ2Og00hlS2v!#A9'O7S2wO2S2xO2S2yO2S2z!#6L%qQ2z!xxGo!xxOq!xxM!tN%HQ2sQ2y!tWGs!tWOu!tWM!tN%HQ2tQ2x!tWGw!tWOy!tWM!tN%HQ2uQ2w!tWG{!tWO}!tWMuQ2wg00jK!{,1!{&'f5g00k^S2{!#D:,|Q1K!#HV$!s7&}!s4&2QO2!tC+000S2~g00lOS30Q1PQ1TO2S31!#D=&PO2S32!so'TO2!s?'U!sl'S3!u:&S34!sN'!s\$5g00m7S36g00mSS37!t,%f1O3pB0000i242Ha!u_$4S38Q35Q36!si'U!tt-!sF$9Q!to%!~G$3:Q!td+2A!td+2G!td,;!s/'<!t#&!tO%2A!tO,!tI'=!tI0!sk,!tI'>Q2{!#Eq13?!sT'!#FY'Q!w%,T!w%23@f2g00n7S3Ag00nQS3Bg00o7!vL'O2Q32eS3CO1S3DQ3;f5Q!s3%EQ33!#3P$oXS3Fg0108S3GO1g010dS3HQ!s3&1DS3IQ2Of1O2S3Jg011bS3KQ2O!sE$2@S3Lg012dS3M!s;'3OS3Ng013nS3OQ3Og014NS3Pg014nS3QQ!sQ&Q3NQ!sG$Q!sB$5RS3R!sB:66S3S!u#$16aS3TQ2OQ1JO2S3Ug017DS3Vg017kS3W!sA$3O2S3XO4g018NS3YO7S3ZQ!t,9Q!t$$Q3Xg018nS3[g019US3\!s<$!t9%!z9$]Q10Q19O1O3O4Q!s{%^O7S3_Q2^Q3!s}$!uS8Q!tJEQ3[!t:'!#]=4!s%2;O1O1S3`!#Z833aO1S3bO2!tm+cO7O8g01:8!tL,!uB$dg01:Zf0f2Q3AQ29g01;LS3eO2S3fQ1?!s9&lf0f!y]$eO!sY$<X!w@%f!uz$S3gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!|2$8S3h!su$!#U1%f0O2S3iQ2Ff0!|>$S3jO2S3k!sH,!zD$lQ2Ff1Q3!|@$m!|e08S3nf0!#4s,nO2i297__arith!tS$9i2:7__sat15!s7$:i2;!s7&3!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=!sN'>!s=&4!s7$>!sv'?!s=&6!s7$?Q2|Q2~Q31Q34Q38Q39Q3:Q3<Q3=Q3>Q3?Q3@Q!}X$Q!}Q$p-0!y,$F!}=$Q!}E&Q3JQ!}1&Q3L!ye9!z>;g01=7S3o!sE7f3O6S3pO7S3q!{0,!zn@UQ!}#$=[S3r!{#'!z|%iO2S3sO3S3t!zD+uO8Q3dQ3g!y<%!y0%!y#%!xw%i2@4__p!y,%@S3v!uw&1HQ3i!xc%w!#7i&Lf1!t4&xO2S3y!xl/!s+$@S3zf0!sU$!#j=;!s+%d!|P5{O2!#lH$3|p,1Sp+01@O!y+%9!xK%!xh%!y,%!xz/!xo/!xd=!#;T$B!}{$S3}O2S3~!#9k+3}!#;Q+OQ1P!s7$S40!#9v'4!#S^%S42!#9v/3}!#9v343!#9v/!sk,!#9v%44!zB?41f8Q3CO1!zLwp!ytB!yi13{O2O3S45Q3VQ!#7<%!#71$SO1O3S46!z#'47O7S48!{&J!t4%tQ3]O3S49!t+1<O3S4:!t#&!z}C!zu&4;!zu+f1!z>%f0Q!yi,4<O2S4=!s@%Q3xQ1PO2!w_3!{&'4>f0Q1K!zC'C!zC'i2A!#3b%7!s7$A!zTS!s\%i2B!sm&8!s7$BO8Q1qQ3H!#Z|$4?Q4?Q1HQ1?Q1rQ4?O1S4@g01>>S4!#]-+Q1GQ1LQ1j!#Kw&O2S4B!#K~+O4g01?>S4CQ4?f0O2S4D!#`#&g01?`S4E!#\I$1@]!#g'-BQ3`O1S4FO2S4GO3S4HO2i2C2bs!w3$CO2!#6RR!{%C!zPN!#yc%!#v/$4IO2O3g01A:S4J!ym-!sQ+!v6&K!#>u'!ydA!s]$?!s+$Lf0Q4IO2!w'$Lf0!#5O$4L!s},O3!yL%f0p,1SO!#:M$!#4XT!t>'p,1S!t@$S4MQ4B!uN%aS4NQ2OQ4B!sK$qQ!y4/4@Q!y#1!#a:$!xn'Q!x_$4H!#KA%CO2i2D1z!s3$Df1Q4Mf0O6!s{DQ4M!s|Ag01B?S4O!#5D&GO2S4PQ2FQ4GQ!y]%Qg01BZ!y|-4F!#=-~!#=-0!#<G,Z!#3UJR!t='wQ3l!#3%6Sf0Q2H!#@|,q!#:In!|[@!uy2g01C;S4T!up&!|bHU!#Fr+!wg%U!|,B!#;`%4FO2f0!u^YS4VO4g01CY!xv14FQ4V!#C+~!#C+GpQ3^O7S4W!#:`IXQ3[g01DE!vb$UQ4U!#3i'!yzI!#:N-3jO2S4XQ2Ff1g01DhS4Y!v9%!#V?$!z=3f0Q2E!z:gO5O4Q1HQ4PQ4Q!~$$EES4ZQ1b!#^k,!s=$lS4[!xs$!s@0S4\Q!#z$0bO2S4]O2Q4[Q4\Q4]!#Y]Ep+01E!#Y`Mp+01G!#YcK4\p,5Hroom!ty$JQ!$%X+!#zO+4^Q4Ng01FLS4_g01GlS4`!sM$g01I>S4a!xV$!s+$!#a4'!#cN+g01JPS4bg01K`S4c!#<>0!$-g%S!#Fi%2O1S4dO4S4eQ1L!sk,!#:O-fQ!ss$L>g01L^!#cd,!w%%O1S4gO4S4hQ1LQ4f!sa/iQ1JQ1JO5S4jQ4_!wFJH!wF6S4!#Oe$}!#gqGf0f2O;S4l!ww9J!ww5S4m!wz7i2E1d!s3$Eg01MoS4nQ4_!w},!uK$IQ2Jf0!x0,!sV%S4of0Q4jg01NK!sU$!#3_@g01O!#:50O2S4pQ2E!#:k&FO2Q4P!#[B/4q!#4>$f3!#Zp$4rQ3;f6!s3&s!#@~E!#4I9!#3w?!#@a$!|m$tQ3[Q3X!#HI'u!#4b'4!#OUC!{#$FQ1b!#DA$v!s3&1!#3m0f0!~2,f;O2!#3d,?!#3L,!#FmGO2S4wO6!}3&4j!wz,g01PKS4xg01PlS4yg01R4S4z!#?d'g01S:S4{p+01Fg01T>S4|!#F>$T[S4}Q2O!#Al$}!v;$!#l0&!s5%!|f,!s6&D!s62!#4c'3F!w<$O3O3O3S4~!s,$50!sN&4G!sG,S5!s'$2g01U;S53g01V>S54O4S55O3S56g01WBS57Q2<g01XJS58g01Y<S59!~i'!$8\$5:g01ZDS5;Q!#pb9!s%UpO1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO2S5Ug01[LS5VQ1JO1O4S5WQ4}Q!xJ$\TS5XQ5TQ1kQ2lQ!uo2!sk%YO1S5ZO1S5[O1S5\O1S5]O4S5^!sm%Q!vx']\S5_Q5]Q5V!vv'7!vv%`O1S5aO4S5b!sZ'!tD%`Q2pQ5;Q!t-%cO4S5d!sH02A!sH'!tU$eO4S5f!sj1iQ2j!sH$!tm$gO4S5h!th2^NS5ig01_@S5jQ5eQ5cO2S5kQ!sw%l!sU2`HS5mg01a:S5ng01bBS5oQ!v_&Q5eO2S5pQ5oQ5k!ub'!yW&qO2S5rO2S5sQ!w7-t!t//Q5m!tQ$!sE,u!wV+cJS5vg01dRS5w!uv&1!$DS-1Q1eO1S5x!#ZB'5yO3S5zQ5wQ5k!#ia%3S5{O2S5|!vH04I!xF$iO1!xW&!x:%}O1S5~O4S60!tu1iQ5j!uY$qO2S6!uo$4S62!sK,3eQ58Q5nQ!v+%61!sQ&3O2S64!uX-65!s['u!w12eXS66g01fJS67Q3}Q67!ug$:O1S68!tO$]Q5Vg01gRS69!w/&O2S6:O2O2S6;Q!zK$6<!vb+h0!{-'!#{A$6=O1S6>Q3FQ4yO1O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6IO3S6JO3S6KO3S6LO3S6Mfl!#Tj'i8S6NQ55Q5UO2Q!s1&!uv&2S6OO3eQ!#6D,!sE$WO4eQ4x!v,$6Q5^Q6Lg01j<S6P!#{m;!#8R,:Q!#Q>$!sB-!#S0&!sK,0O3!#Pk$S6Q!#IGA4pQ!#<5&Q4rQ3;Q!#<#G!#HaA4J!#;]+!#;M@S6R!u8+f0!u0%1!s>$S!#;B-O1S6T!#;C^S6UQ2P!#GG-OQ1PQ4YQ1bg01kFS6VQ2lO1S6WO2S6XO2S6YO2S6Zg01kfS6[!sc-6Yg01lIS6\Q1HQ2@Q2F!sD0O2S6]O2S6^!sF7!tI-Q1mO2S6_O2S6`O2S6aO2S6bg01m4S6cQ2@Q6]!s+$ag01m]S6d!su$@Q3Ap-0Q2@!#Yo%nCS6e!xt$O!t;$Of!#d2$3!s4%!zn%nhS6fQ2Ff1f0O2O1i2F1y!sM$F!sS%S6g!z47Q3A!yw0O2Q6YQ6`g01oFS6h!tF'!s%-1O!tR0!s181!sS'!t,$g01olS6i!t|'20OS6jQ1O!t|&4O2i2G1m!sc$Gi2H1n!s1$HS6kQ1PQ1P!tu&1PO2S6lQ6XQ6_Q!tl84Y!tlE!sJ$!tl+Q!tg'Q6jQ4Y!tb,!t]%!tX'm!xB$b!tX'bO2S6nQ6WQ1mg0213S6og021XS6p!t\,6VQ6V!tT:6p!tN'Vf0O!#Hk&3S6qQ2lQ1m!t8'!y]$rO<S6sOBOBO<O6S6t!#kD;!z0%u!#k<+6_!#k<'6`!#k1'6v!s/'w!#k1/6_!#k136x!#k1/!sk,!#k1%6y!#3~D6vf9!#I4$6z!#I4\!#yu\V!#IT%2AO2S6{!#IN&6|O7S6}!#{#i!#l'-:!#|6,!#WVDS6~!xZ$HQ3iQ1If0!tw%70O2S71!s>$!#xe%!#3h$68O2!#W^2S72!#6V-!#r:$2S7!#W^-B!#6aX!sb%i2I!#js%!ss%IO4O3O6!#jy$!#cf@1LQ6NQ!#K+$GQ52Q53Q54O4S74Q5TO2S75Q1kO2O1Q2l!#d/&!#;B$!#ja$Q6NQ74Q5]O2O3!#dF+!#<s4^!#<s0bQ6K!#;nx!za9!#P7,!#PzE5`O2S76!z]$X!#]qI!v2$vQ1IQ5`!#Pb?<!#Pb`Q1I!#A-&a!#A9+]O2S77!w?7b!w?1dQ6JQ!#A//aQ!$?=-!s0,fF!#A/&J!#A/4J!#A/478!x?Z6RQ!#?a$!$@i'1S79!vB_S7:Q2P!#\M-!#>>,6V!#P<$7;O2S7<O2S7=O2S7>Q6[!sY-7=Q!#?R%KQ2F!s?0O2S7?O2S7@!sF7!#?R/bO2S7AO2S7BO2S7CO2S7DQ6cQ2KQ7?!s+$CQ6d!sk$K!#?H&KO2O3Q!#?C<6g!wv7!#>q&!vd+2S7EQ7=Q7BQ!#>o^!#>&'6lQ7<Q7A!#=w_!#=F'6nQ7;!s/$oQ!#=1KqQ2p!sc%O<S7FOBOBS7GO<O6S7H!#jgB0Q1PQ!wS%I!#<u+7!$;x+7B!#<u'7J!s/'K!#<u/7!$;x47L!#<u/!sk,!#<u%7M!{`37J!{`$;Q6z!#l>$!s%+!vv7}Q3Gg0227S7Ng022cS7O!#C5$3LS7P!sM$oO2S7QQ!s?$Q!s:&mO2S7R!s:1jO2!s1'iO2S7SO3S7TO3S7UO3g0245S7VO2!#6_&O3S7W!#p{+24aS7X!su$!s+$!$<Q$3O2S7Yf6!s;06O2S7Zf6Q!#qS%O4S7[O4f1!sL04O2S7\f2!s5&5O2S7]O4O4S7^!#ai`r!s+-XQ4KO3S7_!s-&`Q3VQ!$<`%!#]&%2S7a!#?b&7b!#8y+!tIW!#sg$!t,%C!$:s+7c!s}m!vV$d!t$+e!t$D!#Au<!$6Y88O6S7fO7!t#[!$7+C!u@'QO2S7g!u@+h!t_;9O6S7iO7S7j!tb[!t#9:O6S7k!ydG7dQ7aO3Q3VQ!$1r+7lO7S7m!vF~!vF%7O2S7n!tD+o!uE;;O6S7pO7S7q!#Gch!$3T+7S7rO8!s$,S7s!$;gDJ4__x!#DE$Ji2K4__x!#>n$Ki2L4__x4!s4$Li2M4__x5!s4$Mi2N4__x6!s4$N!s+$@i2O4__p!sr%Oi2P4__p!sr%Pi2Q4__p!sr%Q!#6OA!$4v$!$-V$!#sA'7t!s3/uf!s,$!#m8$J!#4{$w!s3&5O2S7xQ!$Cb'3O2S7yf9!$t#%!s:$8O2S7zf;O2S7{Q1Hf!$6<%f8f6!$6U%!sU%7zf?!s_/!xU$|Q2Ff7Q40!#Jh/!s+>S7}!#ED-!s+$J!s+$K!s+$L!s+$M!s+$N!#|5$!s+$O!s+$P!s+$Qf0Q3|Q1XQ2HQ2L!$OH+!#wu,!$k?'1S!#o-$!#D6,=fufwfzf{p+01Ip+01MOA!#CJ,!#LP_!s+$!#LEP75Q1`!#L#$p!#L#>c!#L#Bd!#Gf0fQ6I!#Gf/!$_M0!s/+fB!#Gd%!s@+!#Gc'!sI+!#Gb,~!#Gba!$`u'!$6I-!#G^T80Q2P!u%,7=O2S81Q6[!s:/!#G>%1X!{x$!sR12O2S83!sE7BO2S84O2S85Q6cQ1XQ82!s+$4Q6dQ1XQ1X!#F~%1X!#F~D!w64!#Z4&!u~'2!#Fx%!#DL%86!w#B7IQ7KQ7LQ!#C5K!#3a5!#Ac+Q!#A^-!#AT,7Zf4!#AJ+!#AG,!s:&f2Q!#A8%87!#A8k7g!#A0$88!s-$Q3VQ!#@}+89!#:[B!#@HE!#9X87hQ7fO7S8:!#;f~!xe$~!#BG'Q7iO7S8;!#AJ]!vvFXQ7aO3S8<!#>M08=!#Aj[7oQ7kO7S8>!sg+!#<^-S8?!$5sGJ!#<L$!#<D$!#<<$!#<4-!#<+$!#;|$!#;kG4!#;^,8@!s3,f!s7$AQ7w!#:\+6O2S8Bf8O2S8CQ1HQ8Bf:O2S8D!sJ,!~`$!$,9$Lf4f5!$K+&8F!#;X%|f=O2S8G!sf%Q2Ff6!#;QGS8H!#;K^!#;E$!#;B2!#Sl+!#;L&!#;C,!#7n'=fu!#;@1?!#7+,!#;@~!#;@92A!#;@Ee!#;@Bf!#;@0hQ6H!#\$0!$sD0!$<C,>!#\$&D!#\$4D!#\$48I!#\$b!$82+!w?-!#;EUJQ2P!#A$-!#[}1jO1S8KO2S8LO2S8MO2S8NQ6[!sY-8M!#[}&EQ!%80/!sT%OO2S8P!sF7!#[}/PO2S8QO2S8RO2S8SO2S8TQ6cQ2EQ8O!s+$SQ6d!sk$E!#[}&E!#[}E!ws5!#[}&!va+2Q8MQ8R!#[zk8LQ8Q!#[zk8K!s}$!#[zPj!tY%O<S8U!#qb'8V!#[wG!wM%W!#[w+8Q!#[w'8R!#[w'8X!s/'Y!#[w/8Q!#[w38Z!#[w/!sk,pB1!sF$[!{W38X!#?h-Q2!#q[W!$l],_!#o^C8!#pB$kQ!#oI,2G!#oA38]!$i,/{!#iQ/!#Ii~!#Ii:i!#5O$j!#5O>g!#5OBh!#5O0lQ6G!#4OX!#<J+!wv3!#^D-2O2S8^f1!#^j,8_!#vrZ!#AhK2!#=l'`!#@L'a!#VU:4O6O7S8b!#pSI!#x#$!#A`&8`O3S8c!#pVI!s+$!#@T$@S8d!va,!zH$!vK%eQ1If1Q1Lf1!s7%fO2!#>;9@S8gf0Q2!$JK/!#=O&wO4S8h!zq-!#qD^eO2S8i!s4'kO2S8j!yt7l!yt1tQ6!#pw$9Q3eQ29!%?B%2Og025?S8k!s:$O!#WT+Q1Jn010!s#$20000S8l!sJ%g025]S8m!%ZZ-!#l~/8n!#CT-o!sx>pO2Q1JO3O1i2R1b!wU$RS8q!tx&2<!tx/Q8k!sq+8l!s`+!s['r!#=tY!|B3!$ZF1g026:S8s!{nU4KQ4JQ3!$ZW&O6!$ZY;!#T_%!vE+O3g026^S8!%Z&%f0!yS`!v_71J!v_+eS8uQ8og027;S8v!sR$9Q8oQ2<O3S8!$sb$!w>'nO2S8x!#9{&yQ8xQ8w!s5'zg027VS8{Q!xq1|!#5-[!#JX84}Q3GQ7N!#n40lO2S8}!s:1!|-$~Q7SO3S90O3Q!#n6191!#SQ7!#S,,!s<%]f5!#SV77Yf5Q7\O4O4S92!#6LB!#kch!$Pe'93!#OkY!#7$<7O6O7S94!t#C!#Sr~!#n1+95!#Sm$96!#8`H4KQ3VQ!#8R,!s$'!#R0]!#R&/S97!#R,<F!#Q/&98!s3&1O2S99Q1HQ7yf7O2S9:!#Qf%9O2S9;!s3&;O2S9<!|u/1Lf5f6O2S9=!#erE!#Q>B!#Q8/S9>!#Q;8!#Q1-!#:d6rftfw!$\y$JO=S9?!#4B^O4O6!#8#8!#8a+S9@eQ8mQ!%X109AQ!#4R'9AQ3eO3S9BQ2R!#43%9CQ2RQ9B!s5'Dg0286!sk3E!$24~!$242!}^-93!#G:C9F!yd,0O2S9GQ99!#G5/9H!#ea,ftO2S9I!wSaS9J!wV229Q2OQ9A!#=S<9K!ws1Le!sg,!#@+%sO2Q6OO3O1!#@-4t!#@-0uQ6!wZ~!wZ@!#=rV!$L9%!#=r+!xEEM!vo$G!v@%f!#=}$Q!#=x&!xN1NQ!x?a!x8-i!wG<uO4eS9O!wJ-|Q6D!#YI%8nQ2OQ!%vo%!${?$5yO2S9P!zR%Q!#`I%8n!#VD$9RQ2r!$gQ'D!x8M!$,jC!#=},QQ!#=Y'S9S!sE4!$,[&8~!#><&!$UK%2O3!#>83O3S9T!#>:B!$+y-7\f3!#jS&9U!#jSla!#jS$9V!#jS+!#;F&!#jP{!#<sF!#l$&!#jz$9W!t[D!$%hBg028VS9X!t`U!%4K$!#PO'!v{G8`Q7d!vm%!$AQ+7S9Y!#kv\7kO7S9Z!#7q+X!xh\!%/Q&!|a%[O3S9\!#R&+8`!#ld$9]!#A>'^!s}G9]Q3]!uj&!t6'6{O3S9_!ux+!$&8-!#lU~!#lU92!#J4,9`!#lU,3O2!#lR%8Ef8O2S9a!#km%:O2S9b!#49'f4Q3{O2!#l@$!s7$5!#B8$cf4O2O2S9d!#lt+5O2f=O2S9e!sf,6!w<$Q1Lf7!t7%fO2S9g!tr&9f!#4~%h!sR%2AO2S9i!$%YJ!#BkE!#m'K!#Bn+!$%:0!#>8'p,1Sf8fpfufvp+0!$wk$H!#m'&i2S9__sat594!#h}$Si2T!s9+!#_$$Ti2U!s9+!$OP$Ui2V!s9+!%HG$Vi2W!s9+!yA%Wi2X!s9+!yN%Xi2Y!s9+!%<,$Y!#8q&JO2S9jg029:Q8nO1S9kO6!wZ+!#>m&TO2S9l!wf'Q8j!s_$!xW'!s6$P!sA%9l!#n;$2!#XH6|!#?@/60Q6Cf6!#`iJ4I!#`i$!%5c0!#`n6~!#`nA60!tV12Q6B!#`nr!#`OD!#_3V8c!#:2%m!#_3U!t{,!#^~+Q8!%%6,!#_&<Q!#^cd!#^X'61!y3862!w[15Q6A!#^U7Q8kQ!#^/&Q!#^&$!#Wz/9!s30!#]z=9p!#]@1!#]r+8rQ8uQ9o!#L?,!#Yk%9q!#Ot-9nO2S9r!vU%Q9rQ9q!s2&8{Q!tW/!#Y]q!#Xk,!#X&f!#WUD!#Vvf!#V&P!{I-!#V&r!vu=8Q99Q9:Q9;Q!#UM2Q9=!yn/s!#UTrQ!#Tey!{L-eQ9AQ!#P^39K!sJ1!#P9164!#P9<65!#P93@Q!#L#-6<Q6?!$:f&L!$p~-9!vh+t!wC$F!$sA/!#Ks%S9u!#Q0x!#D8M!tx+O3S9v!#`u/!%2LHLf0!sk,f!%RT$128Q!$us`Q2FQ9t!vQ/eS9wg029[S9xQ3}Q9xQ68Q9t!#BZ$yg02:cS9z!s\$!#T|~!#T|0!$kJE!wS@!wJ+2!s%N3aO1!s$?S9{O1S9|O2Q3VQ9v!#L,G!xk&!%8Z$BQ!si%}!$9,'!$lzE9~Q2OQ!$le$1IQ9|Q1Lf!{r/:0!$#@$:0Q!t$$!#|Z0:1!$g,/|O!%8iaO6Q2F!~D';O2Q!$f~76<!#=-0!%&~'Q4NQ1=p,2raQ1!%?Y&1GQ4cg02<2S:2Q1<f0O2S:3!x0'3!wD$:4O2O1Q1GQ:3O!$%S$12RS:5g02<\!sx$p,4HretO2S:6!%@S%F!&SW3O3S:7O2p+01DO6!tP/!uL'=O2S:8Q!t?-8O1!%'i56>O4eg02=fS:9!u`%O2O6!s$Ag02>GS::!sp0!%/\%WQ6MO3O4S:;eQ:;g02?NS:<Q4y!tI074O3!sY&6>!s/'<!%0R2!%0d'!%1J'!%1x+|!%1#3!%42'!%5D'!%5|'!%6O'!%6z'!%7M'!%82'W!%0N+O3S:=!%=0$!s$9S:>f0O4Q!uz/74Q:>O4S:?eQ:?Q4O!w^'!#Ls$!x3'D!x-&@O2S:AQ!&Y8,36!$sS$1E!%M6$!se%!sJ$!$sr+H!$sr-:BQ5TO2!sd&O2S:CeQ:Ceg02@\S:DQ:B!sZ%4}g02AdS:E!#{s$BDS:FO2S:Gg02CLS:HQ2OQ:FQ1DQ5TO4Q3FQ:!#t=$:IO3S:JeQ:J!uJ$HQ1KQ2F!%k/7!s%v9{!#5$@!s$ES:KO1S:LO2S:MO2S:N!u;$!$M~3!sH%OO2S:P!sH&!$n_2!sI%QO2S:R!sI'!$:'13bO2S:SO2S:T!sI'!%/y2!%>x$!&WG$:UO2S:VO2S:W!x2&XO2S:YO2S:ZO2S:[!w=$KQ:M!#:]Y4RQ4Sf0Q!%oH+M!%Ti/!#<qU!#PA]!$yxU8!#P>L!#:F&:L!$gf+:\!%_gI:]!tr&4=!$7^$:L!#P$5@S:^!%kq/!vlbO4Q4OQ:PQ:Z!xX$XQ:O!xXb1Z!#Z0++01I!x]~!x]?!#jgN!#j<$nO2S:_!#jS&}Q7TO3S:`!$%[4:a!#Vo+!$UEC!$TWf!#OLD!$S?[7kQ!$R\F!$hf,:\O8S:b!$R@':c!#disB!$g6E!$Q{$8CQ8DQ1Hf<Q!$QA,>O2!$Q8$!#62$d!|U%S:e!#PE:S:f!#c7^!s+$!$ea<!$QEZ@!|G_!~8&RQ:YQ4OQ2KQ:Q!~8b!$<|-fz!~6~!~6E!y#6!}L-!$y}D!$x|D!}LE!$wgD!$24[7iQ7l!}LE!$\c,:\!#ZP+S:g!#o4~!#o427vQ7wQ!$pk$7|!$pa%f;!#mv%7!$[s+:hO2Q8GQ!}G'!}D=i!}D_!}>0!$ovW!$[Z:!};[TQ:X!};$EQ:S!};c!%w%-{!#B&~!#B&t!#{{,c!#AMJj!#AM&XQ3m!#AF6k!%rz2{!#AIgWQ36!wz$@Q:V!wzcB!%D72!w}~!w}t!#\0:pQ6|!#4R-!#GEKU!#Z]+!xsJl!u3&1Hf1Q7!#ZN$f1!sp$!y%7mf0Q2@!w:pO4Q1EO4!s$'!#O+&IQ1Jg02ClS:n!#S'%I!#S'/oQ5SO2S:p!#\R%p!#J<$!&t]/Q:nQ:oQ5YO2S:q!sO&q!sO>ZO2S:r!sO&r!sO>[O2S:s!sO&sQ3b!sO;\O2S:t!sO&t!wi%2Q36!#yJ$O2O2S:ueQ:ueg02E0S:vQ:oQ4}Q:E!$`a$O2S:wQ:H!$`o%5SQ:LO4S:x!sK$!s@/Y!s@&y!s@4Z!s@&z!s@4[Q3bO4S:{!s@4\Q:UO4S:|Q3FQ:wO1S:}!#Xy-~O2S;0eQ;0Q1EQ36eQ36eS;1g02F9S;2!w{&J!w{-Q:}O2S;3eQ;3Q4Og02GBS;4!#Yc+!sY%K!xV/;5Q:Hg02HJS;6Q29Q5zQ2<O4S;7O4S;8Q1HQ!si/!sV$Q!sQ&{!sQ&9O4S;:!sQ@w!%lF%!#XK/~O1S;;!#Vo%;<O3S;=Q3eO4S;>O4S;?!syC!%iO$!#pu%3S;@!sd&AO4S;B!sdF!#aS&PO3S;C!sd&DO4S;E!uEFi!uE'1Q1g!u='FO3S;G!sq&HO4S;I!sqFk!v80!%l6,;JO3S;K!sv&LO4S;M!svE;JQ5yO3S;N!s_&OO4S;P!#Xz$;QO2S;RO2S;SO2S;TO2S;UO2S;VO2Q!&8+'2rO2S;WQ1IQ9PQ40O2S;X!#7i~!#7i6!&MANQ!$56+!#7EH;Y!tg'!&Lf/!$,h$!#7F5;Z!#[W/OO3S;[!#7C^!vl7~Q42Q43Q!&JX1!vx841!%+S'Q!#[l~Q!$:5$!%<K'S;!#[dJ;!#[d,!#G~$1!$26$!yf%^!w+7_!#[o/RO3S;`!w+-!$lVg!#9?+!$3}$;!$3}%;a!xm&!$3r%;a!t}/bO2eg02IPS;c!sY$zO2eQ29p-0g02JUS;d!}=&;7O3S;eg02K2S;f!}b/g02L6S;g!sP0hO4Q!sz%;hO2!$,Q,101eQ;8eQ4OQ;:Q;V!$Hg0!%`x%Q9R!tq&i!$HI'!~#+8nO2S;jQ;i!$,-~!$,-~!$,-~!$,-:!#3Y$!$\2'S;k!$,1tS;l!$,4NJQ!$[Mu;m!$[MXwfyf|f}!#5_$=S;n!}Y-!}STS;o!#5bm!#dnEU!#dJ2;p!$Ok77Y!$Of56!$Of&;q!$Ofk8`!$<Z$;r!s-&sQ3VQ!%MZ+;t!#[?d!#Zu^!$/'H7n!%Q$2;uO7S;v!tGZ95!$N,$;w!}kJ!$@F&!$Lo&!#:Q,xO!$L`~!$L`B!&Cz-;y!s3,f2O2S;z!#g:%1Hf:!#;n%3!#\n'O2S;{Q!#];$<O2S;|!s}&9=!&]s5!~t[!#]#S!#\v6!~},Bfzp+01Ap+01N!#=^$>S;}!#3',!#=^h9jQ!$Jb$!#=f4kO2S;~!$K;$<0O2S<!&af%Q;~!vW,S<2O2e!#<k%5{!#=g'Q!#=b+9O3Q!#=Z0Q!#=U+9O3S<3!#=U'<3!#=U5:!#=U$?Q;U!#~M&!tz%a!#?O&p,1SQ;<!tb&O2S<!#@1'`!s>$S<5!$DJ$g02LSS<6!t],1GQ1aO1S<7!%<1$3eO3S<8O2S<9!#6TjQ!#YxoZQ47O7S<!#4>,!%,6\!$</01`O2S<;O3S<<!~Y'<=!$<rO!w5%>!#3G1!$6pE<!$}U$HQ3iQ4!sk$@!zV/f1!tl&AO2S<B!#G6'!xe-!}d/S<C!&bN$!|L%2S<D!|LqQ4OQ<5Q<!%u_Z!%%gA!w:A<;Q3VQ<>!$@kAQ<5!%%'`S<Eg02MSS<F!|@-!%y;$!#R%~!#R%><=!#MTI<G!#QW+<B!#MB5<HQ!#Q8~!#Q8~!#Q8Q!}Z%<<Q4tO3S<I!}R1!vmJJ!#QC1Q<AQ1b!&r}<<KQ!#Q1rQ6\g02NbS<L!&G]'2p!#8U%!#\}&bO2S<MQ6e!#ad%<LQ6VQ1Ig02O<S<N!s`+!sX'!%\<%!#?H'<O!%yp,!~=~!~=<!$S\$4t!~=DM!~=aO4S<PQ1=!#6f&aQ:3!#g4%3Q1LQ1aQ7;O2S<Q!#<D$RfVf1g02O^S<S!s[-2Q1<f!vX$TO2S<UQ2FQ<TQ<QO2S<V!#hJ$!s<+!s~%1b!#h/%<WQ6cQ<UQ<V!sJ3!%K,-bO1S<XO2S<YO2Q6fQ<UO1!%Ln@<TQ<T!xK&!tg%ZQ<QQ<Y!%L\9L!%L\EL!sS&!&?[41L!&?[9<[!uf$a!y}'aO2Q7;Q<XQ7F!%Kd$f0O4Q<W!z$Z!t_&!$cZS!#>sV<<Q!$sJL8`Q3[Q<I!#>A'!#@>`X!tI0S<\!tLG45!tL+S<]!#L&H!x~'!{E%Lf0!#?_%^f1!#t1&1LQ<^!{&+!sQ%!%Eu$Q2Ff2!#@$$3{!{I'_!#Jf4f0!|E&<O2S<`p,1Sf:O3S<a!~/_i2Z3Hx!~r%ZS<bO2i2[2Hx!uO$[!{'%O8!#ty2!#`9%!u\%c!#`L-!#B;,!}z$!#Gl%Q!#Gg1<cO1g02PES<dg02PeS<eQ;<!%qK%S<f!#G~%O!#JK$!#J'1=O4!#JT4>O3S<g!#JW<!sF$!#a-+<!#a-6?!#JW$BQ;T!#a-2!#a1+n!#L6%iO2S<j!v2-!#8]+k!ul8f0O1Q<dQ<e!#9q+J!uf%l!uf-!w;$DS<m!#L&%;jQ!t:%n!vp$!t&9!$r=$<o!$pP,!#K^$pO2S<q!#[4s!#[7B!s5$7QQ7T!$@f&!%+e;}Q7SO!%+X7<r!#4L'!#[AD!#ZPf!%Bx^7fO7S<s!tSD!&,xZ7kQ;uO7S<t!#Z{]pO7S<u!#6UB;!&-pA9m!#[20<v!%$p0S<w!$C2~!$C2;!#Zv$!%<q$2O2S<xQ!%$h$9O2S<yQ!&&L,9c!#[2&<z!}y+f9O2f?O2S<{!~5,9f!#56'9!&x]-<|!&&bN<!&&b~!&&b&!#[iCf|p!%$?&!#[p-AS<~!#9;,!#RJjkQ<p!#G3~!#G3:!#WO$4K!#G3Ck!#RJa=0Q!#RE-8n!#JG'!#j~~!#j~+!#jc,!#5v~!#5v+!#iHD!#hID!#h&,<v!#38'=1!#gM~!#gM2!#g#';{Q!#f]$9s!#fU?S=2!}v_Q!#e`rQ6\Q!#R0-!%Ah&!#R5/!#4Y'=3!#R:4Q!#R55<O!s96!#R/~!#R/C!}zD=3!#R/c=4!#R/+8n!#R/18nQ6V!&t5,=5O2S=6O2O2S=7fRf1Q!#R7'8n!#PD$=8!#QK%=6O2S=!&=R%!s<+9n!sd%:Q6cQ=8Q=9!sB,!t@%!#PN-!x3&1S=;O2S=<!#R&$=8!#R&H<ZQ=6Q=<!#Qw_<[Q8nQ8n!#QF%8nO2Q=5Q=;!%vgR!yr6S==!#R1+S=>Q=:!$%lq!s%%!#ET$!%KD4!$_o'7R!#E];=?!#zJ8!&6q&7!%bA+f2!s2-!%KI0!%r1,7O2!%bv0O4S=@!#T,v!#k1+!%r5$8O2S=AO3S=B!#TFS!sr%=B!#{w$=C!#S-+=D!#EiC!tsF!t,%A!t,&E!&9C4!t3a!&R@-c!&7v+!#GrX!#?fE=A!t1'7i!&7]\hQ7k!sdE!#IID!#XKH8!#qz&!#IF+S=FO8S=G!#=5`i2\4__x!sR%\!s+$!#=CK!#YP/f5O2S=H!#YO/=H!#;2-I!#6\$J!#I&%1Lf6!sE/K!#~J,!#88%!&Mi$Q!&MG$:!s0+<!s0+>!#ZP'6f7!tG%7!t#$f!&qG2!#>u3L!s/'M!#>~Q\!#?+4!&9;U<`!#Iv+:!#~c&!#Iv+RO@S=N!#<-^!s+$Z!#W[%!#[v0!#~i-HQ!#~K/!wU,O!#[s-!#X%9<0O1Q!#Xq/!#[Y4@!#[Y6AO3S=P!#[Y<!sF$Q!#[Y'=Q!#[Y5B!#[Y$EQ;S!$#2/9nO2Q;i!y0'!#BT+PO2S=R!u@99nO1S=S!#ZC2=T!%D28!#Z@u!#YI~!#YIY!#Y&f!#XcD!#5yD!#7zE!%EM'S=UQ;x!#XD0!#XA~!#XAA<xQ!#X,$<zQ!#Wb-<|!#J1$9h!#WRM!#LW^!s+$QQ!#VMv=RQ=T!#KQ~!#KQ@3]!#KQCR!#VMbV!#VM/9!#VM+!$I~~!$I~~!$I~x=U!}%h!%O\[JQ!%OGu!$H_`!#\\~!#\\~!#\\~!#\\2!#KJE9m!#K<'!$-k,!#8,y!#7|C!#]6-1LQ9s!#Ao+!$Dr{!#]@t!#YU-9!#YU29nQ!#YH$WO2O2!#YE09!#YE&X!#YE&WO2S=Y!#YE%X!#Y%+!%_2-!#It$ZQ6cQ=XQ=Y!sO3!#Y=$[!#Y=%X!#Y=LWQ=[!#Y=b9nQ9!#Y=&9!#Y=+!#XR-Q=Z!#XOw!#Wk,!#Vix=C!#VPZCQ!'~E,!#RK,!#Q'b!s+$!#P{Z=I!#Pr0I!yy1Q!#O7fQ!#N:{1!$'2,=OO2Q<!#Mz%!#K`:=O!$$&+P!ua-1!#N4?C!#N46D!$N=>DO3S=\!#N1+\!#N15E!#N1$IQ;R!$N=0jO2S=]!#5e$!$N@$F!$N@+=^!sP'i!s>$S=_!ua91jO1S=`!&Tu$!#N>$aO2S=b!$N;~!$N;D!$MtEu!#`{J!$M-$!u{$c!$M-T=dQ2OQ!$L{$3y!#Yp%1!w3/!{a/S=eQ!$LYv=_Q=a!#y5~!#y5;sQ3VQ=c!#IfC_!#Ifbf!#If/!&ig%!ugYvQ3z!$Jz~!$JzMQ4;Q4>!$HXv!#uI/jO2Q=R!#u/L!&e|'Q=VO4S=g!$E],j!$E]2jQ8KO2S=h!#3a$ifV!#@$-1j!#@$%j!#@$&hO2S=k!#6a%j!#?W+!,1j$!#?{%lQ6cQ=jQ=k!sJ3!#>g-PO1S=mO2S=n!#@3%j!#@3LhQ=n!#@3b1jQ1j!$Dj&jO2Q8KQ=mQ8U!#@3-l!$Dj~!$Dji3t!#?xS49!#?m4!$CLW4L!#>}/4L!xv+Q!$B{6Q!$Bd`!s+$ZS=o!#>KC!$BW%iO2S=p!$BW/F!$BW/!#<':=p!#>f';F!&j/%S=q!#>d?G!#>d6HO3S=r!#>g<!sF$s!#>g+s!#>g5I!#>g$MQ;Q!#>g0lO!$e~/JO2S=t!#>g'u!sP'k!sA&v!#>g9lO1S=w!'\J$!#>g$xO2S=y!#>g~!#>gg!#cPD!$e]2kO2S=zO3S=!'cl'=|!#?UP!vi$}O3S=~!#?XR>0Q!#?X'1!$eU,kO2S>1O2S>2!#?m+JO2S>3!#?p6>4!#?pxvQ=x!#?p~!#?p:=zQ3VQ=}!#?pCv!#?pa>5!#?p0!'yd$!#Q<Y!{<Y!$eF,=|!$aWI>6!t='wQ>!$aG6>7!$eF~!$eF~!$eFX={!~-'mO2S>8O3S>9Q!$eQU>:!u$&!$eQ'>1!s{$!$eQ:>;!#Cw~iO1Q2l!$:=1!uY$<!#D/LlQ1mQ6r!$:-~!$:-B>8!~%C><f!$:-b>=!#FX,l!#FX2lQ6WO2S>>O2O2S>?!#FX1l!#FX$>@!#Ev%>>O2S>A!#>S$!s<+!so%1m!#FX%>BQ6cQ>@Q>A!sJ3!#E4-mO1S>CO2S>D!#FX$>@!#FXK>>Q>D!#FXclQ1l!#FX&lO2Q6WQ>CQ6s!#FX,>B!#FX~!#FXi={!#FXS>!#FXj!$b~$kO2S>E!#Fb/>E!y$+!#Fb}>F!#FbJ!tq$G!#Fb/JO2S>H!#Fe-!#D%9>G!#Fe+J!'yZ%S>I!#Fe?K!#Fe6LO3S>J!#Fe<!sF$K!#Fe'>K!#Fe5M!#Fe$P!%`x%!#`g+tO2Q;XO2S>L!s<&!%Oo$2S>M!#I59tO1S>N!#FQ,>OO2S>P!#FQ~!#FQ~!#FQ,=~!#F8&>QQ;\!#EMFRQ!#EM1>3O2S>SQ;^!#E12T!#E1w>MQ>O!#E1~!#E1;}Q3VQ9[!#:-C!$x?aS>U!#E1/=t!#E1~!#E1C>Q!#A7JV!#E1,S!#A#6W!#E1~!#E1~!#E1Y~Q!#D~$X!#D~WY!#D~33!#D~@Z!#D~t!#AO-=t!#AO1=t!#AO%[!#@a$\!#AO0=t!#AO%]!#AO&[O2S>^!#AO%]!#A'+=t!#AO,_Q6cQ>]Q>^!sJ3!#A?$`!#A?%]!#A?L[Q>`!#A?b=tQ=t!#A?%=t!#A?9_!#A?~!#A?j~!#A?TX!#A?n!#?9$a!#A?0a!#A?~!#A?'b!#A?C>HO2Q;b!zb&!#>Q9>H!#@y'5y!uF$O1S>c!#@y?N!#@y6OO3S>d!#@y<!sF$e!#@y+e!#@y5Pe!%tm/!s$%g02QBS>!s~1!%r2$!t%$O2S>gQ;7Q4}Q>gQ;9!s/'>!s/'A!s/'D!s/'H!s/'L!s/'!zq$>gO!+ad&>h!%qV,>iO4S>jeQ>jg02RKS>kp,2fxQ1wg02SWS>lQ2h!s%~!s%G5}O1S>mO1!s$uS>nQ4}Q!&i6$!s/V3e!sA63FQ29O1O3S>oO3S>pO!&Of0>qQ4}Q1rQ:FO1Q4CQ:F!+>I$>r!s?6cO2S>s!s?6eO2S>t!s?6gO2S>u!s?/2^!sG&!s9,>rQ3F!s4'!t{%v!tr/wQ:IQ:~Q>ip+01LQ50Q51!%vn$Q1y!+q2-g02TdS>xQ6=Q4}!tP$;!#WL$!s4%!s=0jO1S>y!s7-kO1S>z!s7-lO1S>{!s7-mO1S>|!s7-nO1S>}!s7-oO1S>~!s7-pO1S?0!s7,5<O1S?!t_'5jQ59Q5:Q6:O2!+_{$?2!sB-TQ5VQ1iO1O2S?3!s?']!s/'e!uN'!uW+!sJ+r!tA-D!uw+5;Q5E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40RO1Q3F!y9%3!s$?S?4!sGAO3O3!&VH$UmS?5g02W3S?6!%x3%2lQ?2O4S?7Q4}Q?5Q!s@%!+k=%!+dW'?8!sE1!+iR$!sE,9!sE-!%{\+2!#^r%5~O4!sf1!+j~$jQ5c!sl$PO1O2!sJ0kQ1J!sf,g!sf?q!$di$FQ?5!$j=%?:!uq,S?;Q>m!vx$!&%t-}Q4F!s{%:wQ!&'2+!&&y'!&&h'!&&W'|!sj32!%}T&:KO1O1S?<!sw,!sJ+!u8&!sB8j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=85<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=%!&2p-!s$cS?=!&gc$;6Q5z!s/'{!s/&;=!s/'@!s/'C!s/'G!s/'K!s/'NQ3FQ;6!#B8'?>!s/'?O!#5E$!#CQ%;6O2S?@Q!&-\$!tH%5{!#35%@O1S?AO3Q??!sX&!s%&FQ2OO2S?BQ6pO2S?CQ:FO2S?DQ:HQ!s4$!s/$BQ6pQ:H!sV%!+tw$O4!~Q'O4!#5M+!s^C1iO4!$>;$!#5@'!sYC2AO4!%f'$5e!t4K`!sY+c!sYKkO4!#`h$5]!vS&DO1O3S?E!w7'FO3O9S?GQ:>Q3AQ:Eg02X9S?HQ3H!&k^$2S?I!t,$!s9+Q!sU$O4S?JO2Q1?Q?Ig02YBS?KQ1wQ>lQ>nQ3eQ>qQ>wg02ZCS?LQ1y!#AO$g02[OS?M!tr$0O2S?NQ>iO5Q!&lw&8Q?JO3dQ3fg02[oS?OQ16f0O1Q16f1O!&t~$?Q16f2O1f1f0!'6V':2f3f2O2!s/%!&|3$?!,1H%!sI,2f1!sI%2f0O2!sc%16f3O1!sA$!,iH&?QQ?P!sB&4O1!t$$!sB&g02\Mf2!tJ%f0n20!#K}&12!s-%0i2]2b!#NM$]i2^2b!'1k$^!s+$HQ!uJ4?QpB112]!s+$^!s+$Hf0Q1<Q1zQ1GQ1yO1S?R!#nj&y!w?%!uG$!sK%!uI$Q1<Q?RO2O3dO4i2_1HpB212_S?Sf4f3!u%&L!,87,Hg02]1S?T!&=s%M!&=s-?Ug02^6S?VQ?GO1S?W!w3%HQ28!#PJ%!-=p$2_:S?Xg02`BQ:Ig02aJO2S?YQ?WO2O2!'4:$?ZQ!&qR&!wJ%S?[!&q^%O!,8@4!ti%bMS?\!#OM+?UQ?GO4!,:24M!,:22!,qL%0!&q}%!u@$cQS?]!u@&^O2O1g02dSS?_Q?U!sc%g02eZS?`!sK&aO3!su$!-FM&!x'$2O2!v^/Q!vY+N!vY0bQ!vL0!us+!uj+P!z_'c!um2Q!uh0b!uh:N!uh1S?d!uk5bQ!u^%Q?_Q?b!sx'!uL9!,>;IP!tE3e!,B^'!,>;KQ4jO;S?f!,><8R!y1%gO!,C8F!wI2P!wI0h!wI=?gO3S?i!w@@h!w@/?e!v}5h!v}/h!v};!to0Q!to0jQ?Wf1!to5!v&+S!v&%kO3S?l!t{@j!y=:Q!wv3m!u>+1!u>'j!u>/j!u>9!y5JT!t=3n!y5+!x^;V!uZ%oO3S?p!xaF!vj+S!&L%-?Wf3!vg51@f6!t,%qQ?o!#3g3!va0!s{%T!wg0r!xq0n!vY+4!vY'r!vY/r!vY;!tc47!tc%s!uy&W!s5%t!toGU!to0u!xe:U!wN3v!u2+5!u2'u!u2/u!u27!xcJX!t;3w!xcDZ!uh%x!~CH!v[29!sb%y!sq&Y!s5%z!v[GX!v[0{!xL0!-'Q+8!v@'{!v@/{!v@9!t57Y!t50|!wj:Y!vU3}!tP+9!tP'|!tP/|!tP5!whJ\!t93~!whD^f!,S<J!uv5[!}P0!w&-~!uX+<Q!'0--\!vO/@0!uk-@0!uk7!uV3]!uV2@1!t7+=Q1G!#A[&!uO$]Q:7O2!#>=%f]S@2Q!s%4!sr&<7g02g_S@3Q2pQ4fO2O3S@!~[$9jO1Q@3!#Ux'!+?6,S@5O3S@6Q<7!sH$pQ!,Ti0PO2S@7O2S@8O3Q=S!sm/4GO2S@9O3Q=`!s>$!'Wa$S@:O3Q=w!s9$l!s9&;O3Q>N!s9'LQ2PQ9t!+B6%5:!#4$$!%5-'@<O2S@=O3S@>!ve&S@?!#rd+!vp$!vU3!wf+]!wf0@Q6=!wf+@!wf';!wf>!-DK1S@A!t7+>!wf3^!wf+S@BQ!t|+!zG%ef0O1Q@?Q4nQ2OQ9jQ2O!t=5_!t=3C!t=+?!t=3_!t=$S@D!t@%E!x{5Q!x`$!tG%!vU$F!xH$!x''!ws'!wh'!w]'=!v-+!w&$Df0Q8n!%9w%!w4%!u{/@B!tG9<o!tC&G!tC'S@H!tF'S@I!tI'S@J!tL'S@K!tO'S@L!wZ'4nQ1=Q@EQ1=!vO5`!vO3M!ti+@f0Q!sl+!u@$Rf0Q@Dg02h\S@NQ@DO1S@O!uM,!w3/@D!sc,!#y4\!$$Y>!#x[A!,rJ-4t!,r:S>aQ!$Yc%bO!,q|>!$/,T@P!t1&=tQ!$`f%!t1$S@Q!-GE%!#GwJ!x#%!#3e$;S@Rg02ibS@S!scKHLb!si-Q4ff0O>S@T!tNKQ@4g02jnS@U!sh'O2S@VO;S@W!$1P_!#~w8!%Qo$8^f1Q7YO4S@X!$#/C!y;?!&M?%!+aW'@!'r9Z!+4{<5O6O7S@Z!$:2dg02lJS@[Q!&Kl%XO3S@\!$${G@\Q3[!u^,O7O8S@]!${WS@!wb0;!%nj,2O2f4O2S@!$v6'JQ<eQ1Lf2f3O2S@_f2O2S@`!$04$@`!'pw$!#Ye%@a!#?Q,!${E4@f0Q2L!%mb<Wp+01UO6!}J_!u,08n!+1^-@b!u'&b!,bp&O2S@cg02lmS@d!|yNQ@4Q@VQ8nQ@b!&}R,1!$0&{!$/#?c!#5w,XQ@\!#5wI!y+%!tK&!#4u$1Lf0f!vI$!xa$0Q<eQ@ef0O2S@f!#6:+!xG%!,:\-!w,0g!x-_f0OBS@h!#4fLGg02n4S@iQ@V!,qh'Q@VO1Q@bQ4!wf-O1S@jO4S@kO2S@lO;S@mQ!#6aOQ@GQ@lQ@7f0O>!tqMHQ@U!s^%O2S@nO;!#6Ou!#6?D!#5jD!#53fQ!#5-$9m!#5-%o!#5-Ho!#5-3!#5'd!#4r3Q@_!%ZF,!~\$!'$h%@p!#4v-!#4s_Zp+01X!#4sm9!#4s0!'&A%@q!#4s+Q!#4kQHQ@nQ9nQ@qQ4G!#4d~!#4d=9m!#4d0o!#4d^Q@e!#M=-r!#4k+r!#4k$s!#4k2Q!#4Td!~^MIQ@iQ@n!#4L,nO1!wD$bQ4GO1S@tO4S@uO2S@vO;g02oTS@w!xBPIQ@v!+Ck$!#4GMJg030_S@xQ@vQ2PQ!-XK%S@yO2S@zO;g032:S@{!tYPJQ@z!tYTKg033GS@|!sc%O2S@}!tN$4dS@~!tNPKQ@}Q@<p,3Hbuf0O?!tTMLQ!tD&60SA0!#Z4Fm!-&#6A1!#Z4>o!#Z44SA2!#Z74fKQA0!tI>l!#OW1A3!#Ns'L!/4H-!#[j71@fNf1O2!tb&nf1O2SA4!#[s:Q@LQ4!#TT5k!tR3!#qm+K!'kn$!#PI+!#muL!t<$jO;SA6!u'3M!u'-m!u'%7!vj38O2!#S1%!sN%k!#Uu$A9!#S>+!vJ/!#R{-i2`2r!-bq$`f;!'m-$+01iO6Q4OQA6QA8g036JSA:!yiNQ4jf0g037PSA;!#Mv$@uQ4hQ@7Q4iQ@yQ1J!s%%g038YSA<Q2Og0396SA=Q!-3S8@bQ@jO4SA>Q@qO3!sL'eQ4fO3Q@tQ4gQ!sn$Q2OQA=!v@%!sL&A>O2!sW+O2Q@qQ4fQA<g03:DSA?!#7[$!sa1!#IY%A@!s_%O1!s-+A>Q4eQ3AQ!s_'A@!t</O1O2!tX&!sG'!uB5O3SAA!-6/<O3SABQ@jQ4d!uK-!st%!tg'C!se3O2SADQADQ@b!#=?,!#|k$AC!tq&ADO2!#;G~!#;G;@\Q4J!$Q[-!#;<Q@f!$$v%!#:rjSAEO8g03;SSAF!y1$dQ@jg03;o!#Gj-O4O8O8!vQ~!vQ>oQ4JQ;r!vQ\sQ;y!vRpO8Q!vJ&gQ@tg03=D!'Ss,!$f@YhQ!-dH0p+01^O!'|hb4O8Q1?QA=!#4%$O3e!#`Z~!#`Z8!%2;+]O3Q4JQ7`!#`ZQ!$sn$PO2Q7u!x8'Q!,dg`!y3'7Q4iO3e!$0l&JO2SA!+YW%!#7H$O3eSAHQ!s;+1J!s;'IO=O>!#:H$fEf1g03>VSAJf1Q4}Q28Q:@!s/&!+#5+cO!+#5%AK!sB3;;!sB+L!sB320!sB+M!sz42Q1QO1!sG+N!sG4R!sB+O!sB02A!s=$Q3FQ28O1SAP!$>60Q2;Q3ff0O5O2i2a2Hr!w^$!#;n$0!$Z0&i2b4HBR!#e%$bi2c3HBR!s3$c!s9%!s2-_!s8Gi2d3Hms!s3$d!s+%i2e4__r!sG%e!tN$di2f4Hinv!s4$f!&cE$n211100001012!s/$0!#p5$_i2g3Hf!u7%g!sSEh2H!/Jx$h!sRC!s+$2!sL'0!sL-123000i2i1e!u-$ii2j4Hsok!s4$ji2k3Hf!up%ki2l3Hv!s3%li2m5Hpin!uy%mi2n4Hsc!$q1$ni2o3Hs!v$%oi2p3HR'!s3$p!-Fz-w!#Q@%pi2q2C!$9w$qf0O1Q4]Q4ZQ1J!-&O/!-Nt%!s;0SAQQ!-Nt0!|&$R!sU%AQQAR!#za8!-J-$27Q!-I/8f0QAQ!-N''4^Q4NQ4_Q!-M_%!#>K<!#A-%SQ4f!}:&5SAT!-L&LK!#I%5!t}$!-KQ9M!#|4H!s-$EQ!-KD3of0QATg03?a!uO%!#6uw!#Zp8!&\%E!#7V?!$r5$!-r}'AU!#[gB93QAU!#Z]FQ!+i6%If!&uA$Q1HQ<xQ1If2!&h_%!#Z&4!+9B/;f>O!']k`2SAV!-K/'AT!-K/+!+91%!+5L-!']t&4|Q2OQ50g03A0SAWO3SAX!#|D'AYO3SAZQ!-FD&!+4R,!-?x$!-EY$aO4SA[!s@,2<Q66!-CJ+]O4SA\Q!+5N2!+5`'!+5r'!+6+'!+6>'!+6P'vQ5zQ;@O2SA]Q6@O3SA^O3SA_O3SA`O3SAaO3SAbO3SAcO3SAdO3SAeO3SAfO3SAgfo!#;+%6NQAY!->y'AY!->y,Ah!+:62AY!->y/AZQ5^QAfQ!->tH=!->t36QQ6UQ6ZQ!-:v1Q6\Q6^Q6bQ!-3D76uQ6wQ6xQ!-2,H!%,{%6~Q!--54CO!,=u~!,=uB!$'C'JQ!y}/i!'Pv$Aj!--#DAi!--#AAY!--#/AZQA[QAe!#4T~!#4T2!#3]-!#4=B[Q7!'DE&!%1@CAkQ2O!-41$1b!$w1&5!-8A08SAl!#3^/?!#H8`Q!+Ev$AY!$nS$Am!s4'aO2!wA6A[!wA1\QAdf2Q2FQAhQAm!sX7\!|n1dQAc!--[II!--[378Q7:Q!-+587@Q7DQ!-#IC!,a{Tp!%uz7!,a~-!,{O`7_!#~K0An!yu+!,quD!s+$!&;Vr1IQ7t!#]C$oQ!,nw~!,nwKxfzf}f~p+01Lp+01P!,nw~!,nwCAj!,nwDAi!,nwAAY!,nw/AZQ5fQAb!,nwGE!,nw27~Q80Q!,lu783Q85Q!,j{~!,j{7!,j:a88!{{2p!{{+!,e<~!,e<78@!{r%qQ!,cF~!,cFBx!{g2?!{g~!{gF!,cFCAi!,cFAAY!,cF/AZQ5hQAa!,cFIA!,cF38IQ8JQ!,`{88PQ8TQ!,\=C8WQ8YQ8ZQ!,Z~C8\Q!,YO1~!#BX~!#BXCAj!,YODAi!,YOAAY!,YO/AZQ5lQA`!#B:Y8dQ!,U-=zO4!vM-!#^DUI!#@8&eO2SAr!s4'kO2SAs!uP7l!uP1tQA_!+uT+!,S=-!+tI$8oQ8vQ8yQ8zQ!,NCZQ97Q!,DaZ!-'2,MO=!vJ_O4O6Q9@eQ!,D,$9CQ9DQ!,CL[9FQ!,Az0wO2SAt!toe!,A:1AY!,A:$Ah!+p#4AY!,A:/AZQ5uQA^!uH[MQ9NQ!u9a!u1,Ar!u%<u!#Gc0]Q6@!,>q2!,>[$9n!,>Pu!,=I,!,<ra9VQ!,<Yp!,;heQ!,:=D!,9vD!,8zK!&LO&!,8l~!,8lJ9`!,8P&9aQ9bQ9dQ!,7Z$!,7?$<|Q!,7&~!,7&dsfxfyp+01Cp+01K!#@g/S!s+$!+wm$U!s+$V!s+$W!s+$X!s+$Y!&jC+!,5j,AY!#Vs%u!,5j'AsQ!,5j/A!&Or-1LQAu!,5o9AYQA]!}r0!+|d-9tQ9uQ9wQ9yQ!+xK^9~Q:1Q7!#a[a!+sy'AY!+sy$!#TD7!+sy-AZ!+sy9:5Q!+ry'IQ!+rf&G!+rf4AY!+rf$Av!+rf,AvO1!#_V56>O4eQ!+ra$AZ!+ra>!+oZ/AY!#aa&WQAgO3O4SAweQAwQ!+rQ4Ai!+rQ=A]!#b[3!+r,N!#co'A[Q:=O3SAxO!%3@6Ay!+qm3AiQAyO4SAzeQAzQ!+qm1KQ:@O2SA{!+q_4J!+q_1!sJ$!#_R+K!#_R/|!+q_1A}eQA}eQ:DQA|!t7&IO3SA~eQA~Q4OQ:NQ!+livPO3SB!,kBa!tYX:]Q!+jV1PO!+jV~!+jVeLO!+jV~!+jVX!+ioO!#TM,!+gI~!+gI=AqQ!+fV~!+fVK!#TU2!+fV~!+fVc}O!+fV~!+fV~!z3$!#dW+!+d3~!+d34AoQ!+c<~!+c<Bxfz!#[P;!yy[!+c<{~!yy~!yy<Q:jQ!+ab4~O!+ab~!+abfC!vK~!vK>lQ!+_+7CO!+_+zQ!+_#'L!#@K-B1!+_#$B2!$[;$B2!+^,9B1!+_#$B!%tl%B3!sO>ZO2SB4!sO&4!sO>[O2SB5!sO&5!+_#9B1!+_#$B6!sO&6!+_#7B7eQB7eQ:vQB1Q:~O2SB8eQB8Q;1Q!+\x'M!ut-!+\x$B9eQB9Q4OQ!+\s4N!vJ0:Q;7O4SB;Q!+X$1B:Q!+X$';@!+\]$B!s'$=!sQ6;>O4SB>!s@7AO4SB?!s@7HO4SB@!s@7LO4SBA!s@7OO4SBB!#Ek$BCO2SBDO2SBEO2SBFO2SBGO2!un$WQ!+Y%ZQ;YQ!+Vn1RO3SBH!{,_!tY7!&23W;]Q!+TU1UO3SB!,t[-!#g\g!zm,!#Rh$B:!#Rh$BJ!+TU0BJ!+TU,BKO!+=g$B:!+TP-Q;!%uN0B:Q!+S}&!s1%!%tl3B;eQ4OQB=QBG!#]s/<jpB!+Sj&;jQ<!+S_YQ;lQ!+N=Z!'eQ3R!#e/`SBL!y4k!#?U>!'+bO!$~v@rQ!+M7/BM!#Ax'!'a2~!'a241IQ;yf2O2SBNQ!'`e`!+H?`}p+01Dp+01Q!}H%>!y#-!}EfSBO!+H?<B:!#nn$BP!$E:$BQ!}S,!&y6,!&_Z&BR!}X';@O!+HA4B<!&y&1B:!&#_+B<O3SBS!}q+BS!}q6=!}q%>QBFQ4OQ<4Q!+G3m<?Q!+B{-UO2SBT!w3qQ!+B{'<EQ!+@JiQ<GQ<HQ!#9:~!#9:M<JQ<KQ!#9&rQ!+8]$<RfYf1Q<!&/zD!#94$1`O2SBU!#9G-!+,PIBUO1Q!+,6=B:!+,6/!+,$1B:Q<!#9{+!++r6B>!{0%?QBE!#9{+!+'S$<nQ!+&i~!+&i/!'OOO!#73,!'}Q~!'}Q=BNQ!'{i~!'{iK}!#=<'C!#7E2!$7]qQ!'{i'!'y=<BLQBO!'<0%=7fUf1Q!'jA|!'8pO!'fqa=EQ!'fX7=F!#trg!'8CT!'af$=Kf3O2Q!'`D&!zNR!'`Ax}!zK1U!#`e`!s+$!'`>CBRQ!'_v=BQ!'_v@!#>d$!#6A'!'_h1B:Q!'_Z&!s1%!#6A4!+<5$B@QBDQ4OQ=^Q!'7Cm=dQ=eQ!#>>v!'4`$!'24s!#>>~!#>>M!'24$!#>>s!'1>$=ifYf1Q!'%7HBJ!'%7$BV!#>>/!'%7HBVO1Q!'%#=B:!'%#/!'$q1B:Q!'$c&!s1%!z{5@!z{%AQBC!y'$uQ!'#Wm>0Q>4!z{yvQ=xQ!&y?lQ>6Q>7!z{~!z{P>:Q>;!z{u!&W8$>?!z{$!&iPHB!&h]$SBW!z{0JO2SBX!&iPEBWO1Q!&i@=B:!&i@/!&i21B:Q!&h|&!s1%!z~5A!z~%B!#h:%>LQ!&h+m>RQ>T!z~x!&e`$!&c4lQ>VQ>W!z~~!z~QYQ>Z!z~|\!z~%!#N;DBXO2QBKO!&W7?BXO1Q!&W#=B:!&W#/!&Vq1B:Q!&Vc&!s1%!z`5B!&Vc4Q>!si1!&Uj%!&VQ&B<Q!&VQ4!&Uw+SBYO4SBZeQBZQ!&Up+!&5q%!&RiF!s/+!&Rc-SB[Q!&Q@0!s4/!&RI/!&R>0>uQ!&Q[+SB\!&QY%BYp+01OQ50QAW!#kT$!&QY1Q!&QTE!&QL'!&QD'!&Q<'!&Q4'!&Q+'!&P|'!&Pt'!&Pl'!&PY'!&PI=5k!s/'!&P@-CO1Q?4O3SB]O3!s$AQ!&KN%!&MF'!&M0'9Q!&K>&SB^Q5}Q?!&@b&!&@}'!&@k+!&@},!&@K$SB_!t,+!&@>0;@O4Q?AO3QB_Q?FO9SB`QAyQ3AQ!&<G3!s@$O4SBaO!&<G%Q!&<B1B[QB\Q!&<=,Q?NQBY!&<,/Ba!&<,$Q!&8D<!&0A-!#q?-bQ?VQB`O1SBc!&8:7Q?XQ?YQBcO2!&7~&BdQ!&0X@BbQB`!&0X>BbQ?]!tE&e!%tH&B!&4_'`!sA&fO!&75NQ!uO0gQ!uG0BdQ!&2j+kO3SBh!u8@g!u80m!u85gQ!u0-g!s]'!u$9!%$zIS!%H-1Bi!&6iUATO;SBj!%%T8Uf1O2SBkO!%~eF!v}2S!v}0l!v}=!t,3!vz4l!vz/Bi!vz5l!vz/l!vz;!tl0T!tl0mQBc!&6f,BdQ!&3p0!ta4m!x]0!&2V+!&61&Bm!ta/m!ta9!xUJW!xU3!&61+!w~5!&/M2O!&5zAV!#}'-Bc!&5z,!wi,qQ!&0KHW!vr0o!w|0!&5q4Bo!vA/o!vA;!tZ2sQ!&2r2!tZ9X!tZ0p!wu0!&2#+!&5A&Bp!tZ/p!tZ7!wsJ[!ws3q!ws>!&--%!&0WK!v$0!&55&!1I15!v19[!v10r!we0q!v1+!&52&Br!v1/r!v19!t57\!t50s!w@0!&2=+!&4o&Bs!t5/s!t55!w>?@C!v{Da!&4T]^!|&0!u=,!&%7,!&4T0_!uq0t!uP/t!uP7!st%!&&i+!&493`!&/Q'!&+b,6!&,d:SBu!t%&SBv!&1p2!t42!u&+`!u&0w!&1p,B!#5D'^O!&1p<a!{W3x!t7+!&1p3a!&1p+ByQ!t|+!wc%!&1p$Bv!&1p@!1N{1SBz!t=+!&1p3b!%Zy$B{!t@%|!vb-F!&1HX!uS0By!sw-G!&0v'B}!&0v'B~!wa+C!%_U'!%\k$B|Q!&0v6c!%?e2!t<&@f0Q!si+!tk$Rf0QB{Q@NQB{O1!tp,!v-/B{!s[,Q@PQ!&,P+@RQ@TQ!&'Dw!&'4br!#kn8!&$XcBNQ!&#if!%qtb@cQ@hQ@mQ!%l2QGQ@l!%jWRB}Q@xQ@lQ@yO2SC1O;Q!%kuPB}QC1!tDT~Q@|!s^%O2SC2O;Q!%kkPB~QC2!%kkXC0Q!t?$!%kf7!%k@$BjQ!%jo7H!%jo5!%g0,I!%jT4!#9j11@fKf1O2Q!%jH=C0Q!%jH'!%j,,H!$az$C!t+/!uiNATO;SC3!t\3J!t\%!%iy2C4!%iy'!%il9I!#3t3`f8!%if2C3QC4Q!%iaJ!w_$QATf0Q!%i\'kQ!%Nf$4f!%i\-!%g5&=QAAQ!%fW$@j!%h|5!%f=8A@!%f4$AEO8!%ZL%@jO2!%]v+kQAS!%Zh+4fO!&dV&!tW$O3eQAHQ!%ZS/Bf1Q!%ZN6!%Z;'!%Z$'!%Ym'!%YU'AOQ!%X~0!%X|-!vx$!%Xv1pB!%X71!%XgFd!s+-!%XF%!s+$f!%W=Gg!sLH!%X1c!tl$i!s+$j!s+$!%X0$l!s+$m!s+$!+E#$o!s+$!%WO-AV!%WO+r2C!vW%rf0O1QAR!%Up1!%Uj6!%U_&C5!%U_LJ!%U_QL!%U_P!%PS9G!%PS%4!0t>2JQ!0sR%C6QAWO3SC7!#C<'C8O3SC9!%Ph5!%PW-3e!%PW3C:!%Oe$C;O3SC<O3SC=fmQ!%#<'C8!%OB'C8!%OB,C>!$nj2C8!%OB/C9Q5^QC<!%OBI;!%OB~!%OBYAO!%OB~!%OBKHQ!xW/?Q5TO2!%O?DC?!%O?AC8!%O?/C9QA[QC!&92YQAkQ!%M?1=O!%M?fC8!%M?$C@!s4'!%M?5C8!%M?/C9Q!{=$f0Q1IQC@QC>!sX6C:!sX0!$z@{!v30}O!-oHjC8!$zM$C@!uR6!$zM-C9!$zMEG!$zM'E!$zM4C8!$zM$CA!$zM,CA!$zM4C8!$zM/C9!$zM0!$x+/C8!#4F&WQC=O3O4SCBeQCB!$z?5C?!$z?=C:Q!$yJ&SCC!$y<3C?QCCO4SCDeQC!-$?$!$y<,I!$y<$CE!$y<4H!$y<1!sJ$!}L,I!}L0F!$y<1CGeQCGeQ:DQCF!t7&IO3SCHeQCHQ!$y<$!#};/JO2SCI!%j|%:LO2SC!s9$KQ:Z!$[/$!$yepNO!$di~!$di;!$yb3!tVb!$h3$!vD$!s/$IQCJg03B7Q2OQ1Ig03Be!s1+CZO3Q1JO4Q3AQ3Bg03D?!'?;$!$s;~!-PV~!-PV>!$>{>!,K^4!-eb5!$saM!-Zof!,#4:f!%nCF!&IR,!%:yd!0Q3,!-eb+!$K$~!$K$;7xQ98Q1Hf8Q1I!&Xr$O2Q9b!-el$:hO2Q!-eO<!#X8?!$K`TK!$vySvfxf{!$az$J!~J%!$}tf!$vy{|O!$vy~!$vyO|O!$vy~!$vyfAO!$vy~!$vyRAO!$vy~!$vy$J!#>0/L!$vy$CM!$u,$CM!$v#9CL!$vy$CN!sO&N!sO>ZO2SCO!sO&O!sO>[O2SCP!sO&P!$vy9CL!$vy$C!06\%CQ!$vy7CReQCReQ:vQCL!$vy$CSeQCS!$vy/K!ut-!$vy$CTeQCTQ!$vy7L!vJ0UQ!-QL45yO3SCV!$vm$CWO4SCXQ!$u]1CU!$v9$CY!s@7LO4SCZ!s@7OO4SC[!#Bh%!ux$]!#Ay$=]!$v&\!$LF%!'z7`C^!$<Lk!$uu4SO3SC_!tn-!#Qig!#Ez,LQ6NQCU!$uu$C`!$L?$CaO2SCb!$DE%C`!$u{,Cc!$u{%CUQCV!$kI5CW!$kI1CU!$kI+CWO3SCd!$<E$CUQCd!$<E4CXeQ4OQCYQC]Q!$S|x!$kI+!~N$e!v~qQ!$T1@!yFn!$Ri$!y6s!$Ri+W!$RiB!y:/!$RVICa!$RV@CU!$RV>CU!$RV'!s1%!yU5Y!yU%ZQC\Q!$RVy!yHx!$RVy!%J]s!$RV]!zht!$RV'W!$RVKC`!$RV$C!,j,+C`!$RV$Cg!$RVECf!$RV@CU!$RV>CU!$RV'!s1%!z~5Z!z~%[!$RV}!z~w!$RVz!z~~!z~OYQ>Z!z~|\!z~%!$RVDCgO2QCcO!$RV?Cg!$RV@CU!$RV>CU!$RV'!s1%!z`5[!$RV-!$RP/CUQ!$R5$CWQ>hO3SChO4SCieQCi!$R/L3eQ>o!#a5&jQ!$Qq0>vO3SCk!$L4%Chp+01MQC6!$QA~!$QAfa!tQ,5A!'xC/BO1Q!$Q8`!'u\,O3SCl!$Q=/CVQ?>O3Q?AQ?>Q?EO9SCmQCC!$PX7!s@$O4SCnO!$PX9CjQCk!$PX0MQ2OQC6O2QCh!$P`/Cn!$P`MN!#J~/oQ?VQCmO1SCp!$P`>CpO!$P`'CqQ!'^T@CoQCm!$?^+!'^94CoQ?]!tE&r!$;8&C!$E\&?`!sA&sO!$P`NO!uO0tQ!uG0CqQ!$La'!#i6$Q!$C@DCt!u>/!#z},O!$8w9!uV+tQ!uN-!$?d&!uF:!#|A>?m!$PcUC5O;SCu!#|X%!']00O!$PLGQ!vi0v!vi4!$T=@Cv!xm0!$T=4Cv!v=/v!v=;!ta0R!ta0wQCp!$PA,!xL+!$#7'T!xLFw!xL:R!xL:!$Pm&Cw!u5/w!u59!xD@v!xD+!wm+!$PR+tO!$PROT!#V\-Cp!$PR,!{Z,qQ!']TJ!w'/x!x50!']9+!$PR&Cx!u~/x!u~;!tZ2!'_<&X!$MPJV!tc0y!w{:V!w{:!$Ps&Cy!t{/y!t{7!wy@}!wy>!uG%[!$PXN!v-,y!$SZIY!u}0z!wb0!']1+!$PO&Cz!ue/z!ue9!t57Z!t50{!w4:Z!w4:!$Pg&C{!tM/{!tM5!$Pg?1!w2D_!$Pg]\!|?0!uU,!'YU,!$Pg0]!v10|!uP/|!uP7!st%!'V=+=!'V=-!sW&!$Kv&C!$Kv+C!$Kv+D!$>=&SD1!$PY2!s~/!tt/^!tt/D2!$PY,D!tC'Cl!tt4!$SS+>Q@EQ!tG+!vx%!$O|$D1!'WE5!$R1,?f0!s_/!'W&'Q!'Vu8>Q@D!sV,!$M04!$HhN!uO%p,2ds!$GORC}Q@x!s`%@yO2SD3!$HoSC}QD3!tFT~Q@|!s^%O2SD4!$HoSC~QD4!$HoXD0Q!t?$!'5WHg!$<s9!}K;i!}KGfD!'5Q@!2},1SD!#3c+E!$I{4!tY21@fGf!'3L+!2}L?QD!$J+,!tO-e!#519D!$1q$D!$JDVD!#Bs%D!'5K3F!t}-g!t}5SD7!'5H1eQ:7O2!}>,!v>/!}>4`f5!$JW'c!$JW$D6QD7!$JWK!yG$QC5!$JW,!$Ci,!$Cs5!s0,!$Js-3AQA=!'1u-Q!$J-$!sr6O3eQ7EQ!$<B$!s~6!$JB6>!$JBN!$J0+!$J+e!$Il~!$Il~!$Il3!$If+g03De!xY&!#\?W!&h7W!$,~E!0_+'SD!+i@+D!&t}G!&h7$JO2!&u+%JO!%`V/!$>f/:O!$>fc!tG$rf0O1i2s1si2t1ln200112s01021112t!s'$!sZ$!2_4$qf0O1!sL?i2u3Hh!x<%ui2v3R!s3&v!s+$!zO%vi2w3Cp!0{i$wi2x5C594!yE%x!y?+0!ye9i2y5C593!u7%y!yn7!sU1z3C1!sS%z!sSE{3C!tW&{!sS=i2|1!+d\$|i2}3_H!1XT$}i2~2M!$1o$~!t9D302MSpB0130!sRE13_H3!sS$1!sSE23_H2!sS$2!sSE33_H1!sS$3!sSE43_H!s3$34!sSE52_H!sR$5!#3$>!vc$366USTRM8pB2136i37!s6%1!s6$7i385UWIN!s5%8i394UPB!s4%9i3:3US!s3%:i3;3US!sm%;i3<5Hpend!tT$<i3=3Hb!z3$3=!y|D3>3Hbv!sS$>!sS?!{;%0135i3?2HD!s2$?!v<E@3HPB!sS$@!sSEA3HS'!sS$A!zT>3B3HL'!ur$Bi3C2P!xF%Ci3D3P1!w~%Di3E4reg!~,$3Eo").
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

(*     (             ,            ): symex_open and ob_sc .. ob_sok copied word for word (   , same names) from      's
   D17b/D6P/Defl6w_2p.v (         , itself from          's D17b/J6B/Ifw1.v         ): SymEx2Tac.symex with its five
   side-condition assertions left OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch is finished in the same
   sentence. ib_tail proves them in separate sentences, last goal first (its one symex run was 3.5 s u as one sentence).
   The engine (SymEx2Tac) is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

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
(**     (             ): [irun] with the run's five side conditions left open (goals 1-5; the run's goal is 6) *)
Local Ltac irun_open fuel pins dirs pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in iVB in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs iC fuel dirs NoReads pinsv vbv NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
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
  ltac2:(KReplay.run1z (kr_t_TrSmall6u ()) [] "#1Esp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g00?NS1>Q!ss&8!sP%?O1S1@pB1000S1Ag01FLg03F4p,1Fp,4mem0p,1Sp,1pp,3PBLf1f0O7g003LS1B!t$%3fS1Cf3g004gS1DQ!u/$5JS1E!tu$!uB$FO1S1Gg005hS1Hg006DS1IQ15Q1GO2dO3O2g006gS1Jp,1SO1O3Q!t-$Q1Cf4Q!s|$Q1E!uk$Q1HQ!sb&!s7%!sg&p,2raO3p,3HLbg007k!u=%!u6/O4g008mS1KQ1Kg009HS1Lg009dS1M!tH$2S1NQ!s:$:BS1Op,1Sg00:_S1PO2S1Qg00;gS1RQ!uU&!wL&S!s6$1!s%1!sB&TO1S1U!s2%VO1S1WO2S1XO2O2S1YQ!tZ$Q1LQ1Mg00<DS1Zp,1pO1O2S1[!s?$OQ!s:'!u=&2S1\Q1XO2S1]O2S1^!uE%=QS1_!sX$Q!sX+O2!s7$\!uT%O2S1`!sS&kS1ap,1FQ!u]%!uH'2Q!wu%bO1S1c!sg%E!yJ$S1dO3!t{$!s^:!s%%!us%!s2/!xr$e!ux%fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1l!sK%mO2S1nQ1S!t>A1Q1jO1!s$%S1oO2S1p!sE$!{{$qO3!s`+!v]13O2!v%%rO2S1sO2S1tg00?4S1uQ1=!s%$uQ1A!s%$Kg00@0S1vg00A3S1wg00B?S1xp,2fxf9!z\$;!td11!s/7!s%2!tr$y!u1%z!u<'!s$5S1{Q1HO3S1|f8g00C@S1}O5Q!tN'1!tN72!s%=c!t9?~!t9%20f0Q1}O5S2!}@$Kg00DKS22Q1w!x]7!t451!s/1!{s+23O1S24O1S25!tI026O1S27!t_228!yt9!sO59!tf:1Q26!sR1O1S2:!#58<0g033GS2;g030_S2<f7Q1MO2!s'$O;!v'$3G>S2=f1O1!z\$!#4W&1!#4W,2Q1TO!sG$!vo$>O2Q1JQ1MO1O3S2?Q16Q15O1S2@Q1Bg00F_S2Ag00G?S2B!tS$HUS2CO2g00IZS2DO3S2E!t:,3f1O2S2FQ1Cf;f1O2O3!#7o$i201rpB1120!{L%O2i212m1pB0121O2i221R!s3$2O2f0Q1YQ1t!u>$^Q1sQ!{h7Q1v!xh$!z1&=Q1|f<!y7$Q!y7&Q!y2%28Q29Q!v}@Q2;Q2<f;!vs2Q!vn,2?Q2@Q!uc+!uZ%?!uZ/!uU1!uO'!uJ/!uA%KQ1`Q1r!uJGAQ1|f@!uJa?!uJRC!x2%G!uMM`Q1rg00P9!tP-HUBO3!y[%QDS2Hg00QbS2I!#6&$dO2S2!z7$3g00RB!s_3g00NBS2KQ!#;F&g00SM!t,4!sG$!#9J,g00TY!sL9g00UfS2L!sQ-Vn!sQ<X<S2M!sQ-YB!uQ6Q2HQ2IQ!sO'!uL&N!uL$!x9$ug02AdS2OQ!s%0HQ2HO2S2P!s-&Q!s-&R!s-&S!s-&TQ2Tg03IcS2UQ1wfH!#>5$3JgS2Vg03L1S2WfG!td%1Sf0O4O5i231d!wc$3O2!#5z$\`S2XQ1w!sQ$SfFO4!s>%]jS2YfF!xy$g00fWS2Z!sM$!vp+!#@Z&g00eYS2[g00f8S2\!#:Q&g00gZS2]Q!xN$hlS2^fFO1O2O7!#41%2Hg03M=S2_!un$!sE&!#;7&!tG%`JS2`!{--fG!s@'aQS2a!u,%Q1P!{e&a!to-!so,<g00bUS2b!{2$@!sq'0!u3$bnS2cQ1?O1S2dO3O1S2eQ!sQ'fI!{u$!s?%!#4\&41x!{^$4!{^'!s$%!}jGKQ1|fJ!}jaI!}jRM!#46MEQ1uQ!ys$Q!yn%J!v~$2VQ2WfI!yd1!y_,!sY1K!sY-J!sY7!tx$X!sQ+fJ!z3$Q2YfJ!u=&!z%$K!z%4Q2[Q!yw,Q!yr$Q2^fJ!ym2Q!yh+J!yh2Q!yc1K!yM+K!y^3K!y^7Q!y1/M!y14!y+[OQ1|fN!y+aM!y+RQ!y+M!sJ%f0!xQ,M!xQ-L!xQ1!xK,N!s;$M!xK+M!xK/N!xKLM!xK<M!xKAN!x:+N!xK3N!xKDP!xKJ!uc'O!uc$N!uc+N!uc/O!ucLN!uc<N!ucAO!uR+O!uc3O!ucDQ!ucF!{-GSQ1|fR!{-aQ!{-RU!#BDO!ws%Q!ws$P!ws+Q!ws/R!wsLQ!ws<Q!wsAR!wb+R!ws3R!wsDT!wsH!uN$R!uN/S!uNLR!uN<R!uNAS!u=+S!uN3S!uNDU!uND!zAGWQ1|fV!zAaU!zARY!zAQYfT!w^/V!w^LU!w^<U!w^AV!wM+V!w^3V!w^DX!w^F!uB'W!uBLV!uB<V!uBAW!u1+W!uB3W!uBDY!uBB!yxG[Q1|fZ!yxaY!yxR]!yxQ!wR$Y!wRLX!wR<Y!wRAZ!wA+Z!wR3Z!wRD\!wRD!t]4Z!t]A[!tL+[!t]3[!t]D]!t]@!y/G_Q1|f^!y/a]!y/Ra!#VbP!vm1\!vmA^!v\+^!vm3^!vmD`!vmB!t;3_!t&+_!t;3_!t;Da!t;>!x$GcQ1|fb!x$aa!x$Re!~1Q!vK0a!v:+b!vK3b!vKDd!vK@!sk$c!s|3c!s|De!s|<!wGGgQ1|ff!wGae!wGRi!wGQafe!v43f!v4Dh!v4>!si$g!siDi!si:!vuGkQ1|fj!vuai!vuRm!vuSi!uyDl!uy:f5Q2afk!w]+g01PKS2fg01PlS2gg01R4S2hQ1wflg01S:S2ifmg01T>Q2Hg01T[S2jQ2H!si$!s0$!#`q$oXS2kQ2HO1O3O3S2lg03A0S2mO3S2ng01U;S2og01V>S2pO4S2qO3S2rg01WBS2sQ2Dg01`Hg01ZDS2tQ2[!s%~2!#=m$O1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3Eg01[LS3FQ1MO1O4S3G!w9$gQ!vN'XJg01Y<Q1E!#q5+Q3EO2S3HQ!s^-I!s^&3IQ2kQ2gO1O3S3JO3S3Kg00k^S3L!y'%dO2S3MQ1N!#zK$!s7&!s4'2J!#X&&!s+%S3Og00lOS3PQ1SQ1WO2S3Q!#go&SO2S3R!so'WO2!s?'X!sl'S3S!s/'T!sN'!s\$Ug00m7S3Vg00mSS3W!t,%f1O3pB0000i252Ha!{~$5S3XQ3UQ3V!si'X!tt-!sF$YQ3L!#h$13Z!uJ'!#hh'Q!u^,N!u^3[f2g00n7S3\g00nQS3]g00o7!u%'O2Q3ReS3^O1S3_Q3SQ2HQ2kg0108S3`O1g010dS3aQ!s3&1DS3bQ2Hf1O2S3cg011bS3d!|Q$g012@S3eg012dS3f!s;'3OS3gg013nS3hQ3hg014NS3ig015RS3jQ!sQ&Q3gQ!sG$Q!sB$66S3k!}u%6aS3l!}k%O2S3mg018nS3ng017kS3o!sA$3O2S3pO4g018NS3qO7Q2cQ3hO1g026:!t47Q!tK9Q!tF$Q3pg01A:Q3mO4Q3qO7O6O8g01:8!s[,iO2S3rg01:Zf0f2Q3\Q2Ag01;LS3sO2S3tQ1B!s9&lf0f!w8$sO3dg01<X!uI%f1O3O4S3ui264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#v<$9!x$$KQ1Mf0O2!#D0$f1Q!#pk$26^!y-/!yv$9f0p,1Sf_O2i2:7__arith!t$$:i2;7__sat13!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=!sN'>!s=&4!s7$>!#8'%!x4$i8S3vQ2q!~I$Q!s1&!~L&2S3wO3O1eQ!#7m%!sC$GO4eQ2fQ2gQ2rQ3IQ3JfZ!#F\%!sf&HO2Q3wO3!s_1IO4eS3x!sb0!#3I%Q3xg02=!s?&O2O6O6O6g02>GS3y!si+!#4$%GQ3K!wd%zeQ3zg02?N!s`$!t;$mQ2ifnQ2nQ2oQ2pO4S3{O3!#4d,!s/2G!#4v+O3O3S3|f0O4Q!tE%mQ3{Q3|O4S3}eQ3}g01B?S3~!#<d%1Cfo!#}[&G!#}Q$40O2S41Q!$3`,3VfkQ1H!#^0$!s_%!sG$!vM$ifo!tz/42!wP$!s^&O2S43eQ43eg02@\Q42fo!u-$O!x+$2BDS44O2S45g02CLS46Q2HQ44Q1GQ3EO4Q2kQ45O1O3S47O3S48eQ48Q3~!tX$NQ2!#k@%!$%A1!s%~!s%g:!$'#2!s$~!s$&S49O1S4:O2S4;!#R}%!$6C%!#5V$4<!#:0&!vj/!$1H'y!su3=O2S4>O2S4?!xV$!wZ$NQ4;Q3MQ3OQ3QQ3TQ3XQ3YQ3ZQ3[Q3_Q3Sp-0!#8\$Q3`O1Q!#8R%Q3cQ!#8>%Q3e!#7a94nS4@!#6oUmg017DS4AQ3p!#6r%S4Bg01=7S4C!s`7f3O6S4DO7S4E!#8=&Q4BO8Q3rQ3u!#6H$!#6<$!#63$!#6'$i2?4__p!#69$?S4F!uc&!w/'f!|h$Gf1O2S4H!s:&1!#=6/9!s+$?S4If0!$:h$!{F8!$3''f!wS%J!wb1KO2!$;3$4Lp,1SfmO!#6p$:!#6N$!#6k$!#6`-!#6U%!x$xQ!w{:4D!w~@g01=[S4M!#;z$Q!#=@$4KO2S4NO3S4OQ4Ag019US4P!sJ$!#=a$SO2S4QQ10Q1V!#3=$R!xb+SO7S4T!x?+!#==AQ3n!tD':O2!#=C&!xqB!xi%!xf+f1!x3%f0Q!w[-UO2S4VQ2Kf1!t&$!xn5f0Q1N!x%OO4Q3~Q!}A$!s/$<Q4>g03B7!tV$Lg03Be!s1+CZO3Q1MO4Q3\Q3]g03D?!uX$1HO4!#83%!$B?'2ClS4WQ2ifp!#85/XQ3DO2S4Y!#FI$4Y!vE%!#3`04WQ4XQ2[Q3DO1S4ZO2S4[!sW&[Q4=!#DZ$VO2O2S4\eQ4\eg02E0!s\$jQ2Og021XS4]Q2HO2S4^Q46Q!s4$Q3DQ4:O4S4_Q2jQ!s@/4ZQ4=O4S4`Q2kQ4^O1S4aO3O3S4bO2S4ceQ4cQ1HQ3VeQ3Veg02F9Q2ifq!uW-Q4aO2S4deQ4dQ3~g02GBS4eQ1wfqQ2ifr!v'0fQ46g02HJS4g!#Bv$dRS4hQ3E!#6M9!s+%!$Ch$4i!#6Z2j!s\-!sY%iO1S4k!sH,lO3S4mQ2DO4S4nO4S4oQ1KQ!to'!t_$Q!tZ$Q!tU%!sz0!t^-4!t$$pO1S4q!tQ/rO3S4sQ3sO4S4tO4S4u!t/A!u^2!st1v!#4p5!tC%w!sM/xO3S4y!tC&zO4S4{!uLBx!tF4wO1S4|!sz,}O3S4~!sz%50O4S51!u?N!s%%gO1S52O1S53!t#+54!tI352!uB-55O3S56!tF&7O4S58!tFA55!tI4h!sw/9O3S5:!sw&;O4S5<!u?ElO1S5=!t#3!#8~-S5>O3S5?!t#&@O4S5A!t#Bm!sw'1Q1!zS&S5BO3S5C!sm&DO4S5E!smBo!tf0!{E-5FO3S5G!sr&HO4S5I!v[BFQ!{z$5J!s[&KO4S5L!#EX$5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5T!#@P%!#AG$!#<d$4jO2S5UO2S5V!#<{,4lO2Q1RQ!#=-%:O1S5WO2S5XO2S5Y!#<4zE!#:WImQ4AQ!#;~2!u@$ZO3S5[!#;U&5\!#:kHS5]!u'&!#@B&Q1Of1!sz&^O2S5_!#@P55`f0Q!#?f%oO3S5a!#:fFS5b!v^7PQ1SQ!w'%cQ!#Y='5!#Y=+5!#Y=+5d!s/'e!#XX%!#Y$$5!#Y$,!#Xz%5f!#Xz/5!#Xz25g!x%,5df5Q3^O1S5h!x6`!#?gI!x03lO2S5iO3!xL$P!s9$QQ1;O3S5j!xA+k!#@-O4!{<&f1!{:%!{#%l!#?u>rO3S5m!x8%i2@!#TE%5!s7$@!xIA!sJ%i2A!s[&!tl%A!#?V%!yn&Q3vQ4f!#`E$5n!yz&oO2S5p!tz%Q5n!t{/qO2eg02IPS5r!~u$mO2eQ2Ap-0g02JUS5s!#3-&nO3g02K2S5t!#3L&g02L6S5u!sI-S5vO4Q!ss%5vO2n010!s#$20101eQ4oeQ3~Q4uQ5T!#Q=%!~{1r!tj&!#A@%LQ4j!s;$S5w!#ZS&2LSS5x!tS%1JQ5UO1S5yQ2{O4Q3sO3S5zO2!{m65cQ5eQ5fQ!zV1Q!zO$Q!#HjoBQ4SO7S5{!#Lm+!sP95\!{,Q!v$$|!{,%!zw+!#G~DQ!#M]$4GQ4UO2S5}!w?$_!z~,!w=,!#\|5!tC$~!zt%!ziM!z^%Q3~Q5wQ5z!#7~@!wB3g01C;S60!v6&!wL'!vI?5Z!v3$|!v3&!v/;Q5wf0!uB-!u<<g02MSS61!z#%5UQ2{Q!#6]7!yn@!#5?~!#5?,5[!#O$&dO2S62O3S6!y;2!#:LH64!#541Q5^!s{$!#8,2!#:G&65Q!#5$&!xf-!y2Hg01lIS66g02NbS67!#pZ&Q2{O!$gl$!$kH&!uK$8g01nCS69!#Ko%67g01kFS6:Q1Lg02O<S6;!sj+!sb'3\!v5$!$l%&S6<Q2{Q1d!s?'!t%$=O<!z^QQ!zYP!wa&!tR,>Q4AQ62!ziC68!ziIO4S6?Q1<!#61%5Ug02<2S6@Q1;f0O2S6A!#>%$6A!x@$UQ6:Q2{O1S6BO2S6CO2O2f7f1g02O^S6D!so+Q!sj%!u'$EO2S6F!sm$EQ6CO2S6G!#7M$!s<+!t'%!vr%HO2O2S6Ig01m4S6JQ6FQ6G!sR32Hf!#?5$4Q1dO1S6KO2S6LO2g01nhS6MQ6FO1Q6!#ji$HQ2K!sY/!s4$!xz$MQ2Kf1f0O2O1i2B1y!sH$B!sN%S6N!u&$E!xc&!uA%OQ6CQ6Lg01oFS6P!t/'!s%-1O!t;0!s181!$[>%!t%%g01o!x[$2Hg020OQ1O!td&4O2i2C1m!s]$Ci2D1n!s1$DS6QQ5UQ5U!tk&5UO2Q6BQ6Kg0213S6R!{V&!u`&:!x'$!tZ84]!uW':f0O!#~'&4S6S!{Z&6=O<S6TOBS6UO<O6f0O4Q6I!{bC!tJ%!#7H224aS6V!uq$bQ2Hf!x]$Wf!|&+O4S6X!#<0Y!#88@[Q4AQ!#sh%2!|c+Y!|]+!sc?6YQ3nQ63!#<&'!#=9B!#]~B4AQ!tIP4O!tI+S6Z!#dCDE4__x!x8%ES6[!wT&!#C{%Of0!#Cl$6\f1!~B$f1Q1OQ6\!}<&]!#B%+f1f2!sI%2!#>4%!|z$^!}^%!#KK4ES6`f0!~`&8O2p,1Sf6O3S6!#KRGi2F3Hx!#4n$FO2i2G2Hx!u=$G!zU%O8!#^m,!#Ew/!#D30!#D$&Q!#C{-o!z@$PES6bg02PeS6cQ4r!v&$O1!#D7%O2O2eQ!#F-+Q4sO4!#F]%Q!#FX+tO3!sK/!#FN+tO3S6d!#FN'6d!#FN5u!#FN${Q5S!#pe&!#Rb/vO2S6eO2S6f!#Fe-xO2S6g!#Fh1v!s>&h!uf56eO1S6i!#Fc,6j!#Fc~!#Fc-!#FDD!#SXU!v6$kO3S6l!#N=&6m!#G2P!vJ$nO3S6o!#G5U!#G&$!#T?-!ta$pO2S6q!#G?+!t3$r!#GB5Q!#G8^6hQ6j!#?X~6kQ4AQ6n!#?HCh!#?HHQ!#G-&6eQ2{!#ZB~!#ZB$6m!#F-Js!#YT+6q!#Ev6tQ!#Y2H!#IP~!#IP]6lQ!#IE$u!#IEWv!#IE26p!#IE@w!#IE[Q!#EZ-6eQ!#EK06eQ!#EC$x!#EC&Q!#E>'6e!#Bq%y!#E4&!},$z!#E4%y!#D`+6e!#:v%{!#:T$|Q6JQ6yQ6z!sM3!#Dw$}O2Q6MQ6y!#Dr?!#DM'6OQ6xQ6}Q!#D=^6Q!tN$e!#Bj&e!#CV&Q!#BX$~!#BX+|!#BXVQ!#B4x6l!#@YS6u!#A|4!#@aD!#@Y%70Q!#@Y4vO2S71!#@Y/7!#Of%7!$Q3$!#@7773Q!#?{H!s+$F!#G?%!#?n6!#_0'5n!t\&4!#QB%!s9%xO2S75!#=O,!#=D674O1Q6bQ6cQ4x!sm$!#?z=y!#?z6z!#?z:zO3S76!#?z'76!#?z5{eQ3~Q51Q5R!#?z/6gO2S77!#?n-}!#_U3x!s;$S78!#?k5gO1S79!#?k,7:!#?k~!#?ks6o!#?R&7;!#?RP!v1$<!#_^W!#?O-6rO2S7=!#?E+}!#_^7!#?B_78Q7:!#?B~6nQ4AQ7<!#?BB78!#?BRg!#?B~!#?B'7;!#<'I7>!#?B+7=!#;s57?!#?B~!#?B~!#?B%o!#?B$7@!#?BV7A!#?B3r!#?B?7B!#?Big!#?B2g!#?B$7C!#?B5g!#?B$7D!#>]%7CO2S7E!#5H$!s<+!sl%!#9_$FO2O2S7GQ6JQ7DQ7E!sM36KO2S7H!#?B$7D!#?BK7CQ7H!#?BcgQ6g!#?B&g!#?B07I!#?B'7G!#?B~!#?BRo!#?BS7@!#?B^JQ!#?B4xO2S7K!#?B0K!xa&L!#?B=M!#?Bp75!#?7/!#<p0!#<e675!#?4+}!u=$!#?4=~!#?4550!#?4950O3S7N!#?4+N!#?4451!#?4$8Q5Q!#X0654O2S7OO2S7P!#?@,55O2S7Q!#?C054!s>&R!u\6OO1S7S!#?C-T!#X0~!#X0~Q2H!v6&UO3S7V!#?\'W!#?\O!vJ%XO3S7Y!#X0f!ta%ZO2S7[!#?i'!t3%\!#?lsRQ7T!#?l~7UQ4AQ7X!#?lCR!#?lQ7O!#?l~!#?l+W!#<UJ!$2^,7[!#<E6^!#?l~!#?l~!#?l$7V!#?l%_!#?lW`!#?l27Z!#?l@a!#?lh7O!#?l17O!#?l%b!#?l47O!#?l%c!#?l&bO2S7d!#8D%c!#?E+7O!#:1%e!#?l$fQ6JQ7cQ7d!sM3!#?l$g!#?l%c!#?lLbQ7g!#?lb7!tQ$!#?l$7O!#?l1h!#?l+f!#?l~!#?lQ7V!#?lT_!#?l^iQ!#?l3!#7&$j!#?l0j!xa&k!#?l=l!#X0v!t\%m!#?w-!#8^$n!#?z-!#=D6m!#?z'55!sm$!#?z<56!#?z67!#?z:7O3S7o!#?z+o!#?z58!#?z$<Q5P!#?z/7QO2S7p!#?n-9!#X0255!s;$S7q!uM6QO1S7r!#?k-s!#?k~!#?ks7!{C'S7t!#?RP!v1$u!#X0c7\O2S7v!#?E+9!#X0uqQ7s!#?B~7X!vj$u!#?BCq!#?BRQ!#?B~!#?B+t!#<'Jw!#?B,v!#;s6x!#?B~!#?B~!#?B%Y!#?B%y!#?BWz!#?B3\!#?B@{!#?BiQ!#?B2Q!#?B%|!#?B5Q!#?B%}!#?B&|O2S7~!#7d%}!#>s,Q!#9_$80O2O2S81Q6JQ7}Q7~!sM36KO2S82!#?B%}!#?BL|Q82!#?Bc!s%$!#?B%Q!#?B083!#?B'81!#?B~!#?BRY!#?BTy!#?B]84Q!#?B45O2S85!#?B/85!xa&6!#?B<87!#X0qn!#?7/!#<p0!#<e7n!#?4+9!u=$!#?4=:!#?46;!#?4:;O3S88!#?4'88!#?45<!#?4$AQ5O!#X07=O2S89O2S8:!#?@->O2S8;!#?C1=!s>&<!u\589O1S8=!#?C,8>!#X0~!#X0~Q2H!v6&?O3S8!#`:&S8A!#?\P!vJ$BO3S8C!#X0g!ta$DO2S8E!#?i+>!#?it8<Q8>!#?i~8?Q4AQ8B!#?iB8<!#?iQ89!#?i~!#?i'8A!#<RI8F!#?i+8E!#<B58G!#?i~!#?i~!#?i$8@!#?i$8H!#?iV8I!#?i28D!#?i?8J!#?ih89!#?i189!#?i$8K!#?i489!#?i$8L!#?+%8KO2S8M!#5n$!s<+!sl%!#:-$N!#?i$OQ6JQ8LQ8M!sM3!#?i$P!#?i$8L!#?iK8KQ8P!#?ib89Q89!#?i%89!#?i1Q!#?i+O!#?i~!#?iQ8@!#?iS8H!#?i^RQ!#?i4=O2S8S!#?i0!%HZ%8T!#?i=U!#X,w!t\$V!#?t/>!#?t/!#=>7V!#?t+>!sj$!#?t=?!#?t6@!#?t:@O3S8W!#?t+W!#?t5A!#?t$EQ5N!#?t0nO2S8X!#?h-B!#X&21m!s;$S8Y!uM51nO1S8ZQ2u!#?e'[!#?e~!#?e~!z4$mO2S8\O3S8]!#?e'^!#?eP!vJ$_!#XCc1Of1!t^&`O2S8a!#?b+B!#?buYQ8[!#?b~8\Q4AQ8_!#?bCY!#?bQ1nQ2u!#?b~!#?b%^!#<KJb!#?b,a!#<;6c!#?b~!#?b~!#?b%]Q4QO3S8d!#?bWe!#?b3`Q1S!#?b=f!#?b]6Q!$l0-uO!$l00SO2S8gQ!$l',Q6:Q1LQ!$ky56<Q2uQ1S!$ki&!sb$h!$ki~HQ!$kY$4Q!|BDg!|BIO4!#Bi+1n!#Bi11nQ6:Q2uO1S8iO2S8j!#Bq41n!#Bq%k!#Bq&jO2S8l!#;>%k!#BJ+!&Vw$2S8m!#Bq$nQ6JQ8kQ8l!sM3!#A]-SO1S8oO2S8p!#C%%k!#C%LjQ8p!#C%b1nQ1n!xQ'nO2Q8iQ8oQ!$ieM6S!y>&8hO<OBS8q!#C_+n!#C_~!#C_R]!#C_Td!#C_^rQ!#C_3!#:|$s!#C_0s!yO&t!#C_=u!#C_v!t\%v!#C_/!#AC0!#A868v!#C_+B!sj$!#C_=C!#C_6D!#C_:DO3S8w!#C_+w!#C_5E!#C_$IQ5M!#C_0pO2S8x!#C_-FO2S8y!#Cb1o!s>&z!#Cb5pO1S8{Q2w!#Cb'|!#Cb~!#Cb~!z7$oO2S8}O3S8~!#Cb&90!#CbPFO2S91O3S92!#CegoO2S93O2S94!#Ce+!t3$5!#ChszQ8|!#Ch~8}Q4AQ91!#:LCz!#ChRpQ2w!#Ch~!#Ch$90!#@QI96!#Ch+94!#@A597!#Ch~!#Ch~!#Ch%~!|A'qO2S98O3S99!#CsV9:!#Cs293!s{$!#Cs:9;!#Cskw!#Cs1!uA$<!#CsLwQ1q!#>H&!sb$=!#Cs~!#Cs&98!|MC9!#esIO4S9>!#Cv,p!#Cv2pQ6:Q2wO1S9?O2S9@!#Cv5p!#Cv$9A!#C9%9@O2S9B!#96$!s<+!st%!vD%CO2O2S9DQ6JQ9AQ9B!sM3!#BR-qO1S9!t/$F!#Cv$9A!#CvK9@Q9F!#CvcpQ1p!xT'pO2Q9?Q9E!#CvR!yA$9=O<S9GOBS9H!#Cy'9D!#Cy~!#CyR~!#CyS99!#Cy]9IQ!#Cy4oO2S9J!#Cy/9J!yR&K!#Cy<9L!#Cyw!t\$M!#Cy/FO2S9N!#C|-!#AR59M!#C|+F!sm$!#C|=G!#C|6H!#C|:HO3S9O!#C|'9O!#C|5I!#C|$L!%fY%!uL+8yO2S9PQ5Y!#y3+F!%P6$9Q!#F:5yO1S9R!#Ch,9S!#Ch~!#Chs9!%?T&S9TQ5k!#BdT95O2S9UQ5l!#BHm9QQ9S!#8y~91Q4AQ5i!#8yCQ!#BHQ8y!#BH~!#BH+T!#>~JV!#BH,U!#>n6W!#BH~!#BH~!#BH$92Q!#B=$X!#B=WY!#B=35!#B=@Z!#B=\!#?3-8y!#wn2yQ!#?'$[!#?'48y!#?'%\!#?'&[O2S9]!#?'%\!#>\+8y!#8W%!%=U$9_Q6JQ9\Q9]!sM3!#>s$`!#>s%\!#>sL[Q9`!#wncyQ8y!#wn&y!#>s'!#>:$a!#>:+_!#>:~!#>:Q!#Qf$!#>:PX!#>:^bQ!#>:3!#<I$c!#>:0c!xa&d!#>:=e!#>:p9NO2Q5q!z>&!#;^59N!#=t'4l!u,$!#=t=J!#=t6K!#=t:KO3S9f!#=t+f!#=t5Le!%|d%!s$3g02QB!s{+!&5I$!s~$O2S9gQ4nQ2jQ9gQ4t!s/'z!s/&50!s/'7!s/';!s/'@!s/'D!s/'H!s/'KQ2kQ9!&8U'!s$1S9hO4S9ieQ9ig02RKp,2fxQ1wg03NOS9jQ2[!s%r4ZO1S9!%se&9!'@7$9mO1S9n!s2%oO1S9p!s2%!%ye,!s$/S9rO1S9s!s4'!vK$2AQ2D!s/7kQ2A!&;M'9ug03OcS9vQ47Q4bQ9hfsQ2lQ2m!%~7$Q1{Q1|frQ1}g02TdQ3FQ1~O1S9wQ2jQ44Q2t!#QV%!s4+!&MB&!s9-u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!s4+3E!s/%g01_@S9xQ3E!u+$!&#T0!%{++O1S9yO!}z$!sf$!sX8!'??+S9zO1O2S9{!sV=!&%3'2Q!'Bd2S9|!se%}!t}'!&Bf$!u&+a:Q9{Q3Fg01gRS9~!&Nd%!tm+!t76!s%+8O1S:0!t9+:!s/+2!v<+!tF+2tQ36!va/37!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!s40@!s40A!s40B!s40CO1Q2kQ44!}}9!s$OS:3Q2jg02UmS:4g02W3S:5!%|[%2w!&Rq+Q2jQ:4Q!sB%1o!sB>mQ2u!sB:5=Q2{Q3FQ2:!sB55Q2{Q!zl;!&/{/F!yh1!xP%6O1O2!sz34!t>'9!t>44x!t>$}!s=3v!sY'8!sY5j!sY${!&EH$:!wE8S:7Q9k!ws$^Q!&3}+`!s/'!&4-&2\!uY&4!'V_$:8!t;%!sJ0!#][%!sB8u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!v2932!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!&<>$!s$c!t+$gQ4m!s/'s!s/'y!s/'~!s/&56!s/':!s/'?!s/'C!s/'G!s/'JQ2kQ4!#AA7S:9O3Q2k!#Bm%4gO2O1Q:9!s9&!s%%44Q2HO2Q4]O2Q4!$nZ$9S::Q3|Q3\!&?}$X9S:;Q3a!&T$$2S:<Q46Q!s9,Q!sU$O4S:=O2Q1BQ:<g02YBQ1wQ9jQ9tQ3sQ9uQ9vg02ZCQ1{!#@5$g02[OS:>Q2HQ2lO2Q9hO5Q!&U8&8Q:=O3dQ3tg02[oS:?Q16f0O1Q16!&jw&1BQ16f2O1f1f0O!'J,&6@f3f2O2!s/%1O2O3S:!'cR%!sI,2f1!sI%2f0O2!sc%16f3O1!sA$!&k_%S:AQ:@!sB&4O1!t$$!sB&g02\Mf2!tJ%f0n20!#GY&12!s-%0i2H2b!#Io$Hi2I2b!&MH$I!s+$DS:BQ!uM4:ApB112H!s+$I!s+$DS:Cf0Q1;Q1|Q1JQ1{O1S:D!#gG&{!w<%!uM$!sK%!uO$Q1;Q:DO2O3dO4i2J1HpB212Jf4f3!u+&L!&p',Kg02]1S:EQ2ift!&Cz-:Fg02^6Q::O1S:G!w0%KQ2@!#Ki%!'W;$2_:g02`BQ47g02aJO2Q:GO2O2Q2DO3S:HQ!&Y~'!wA$S:IQ1Cfvf!&om3!tZ%bMS:JQ1wfsQ:FQ::O4!&qk1tQ1|fsQ!'^0/0Q!&ZI$!u%$cQ!u%&KO2O1g02dSS:LQ:Ffsg02eZ!sD&MO3!sk$!'a1&!wb$2O!&w6-KQ!v5%u!v50NQ!v'0!uX+!uO%w!uO8Q!uJ%tQ:N!uJ7uQ1|ft!uJ:NQ!u@%Q:LQ:NftQ!u1:!&uHFwQ1|fv!'`W$:O!&uK[u!&uKQy!xh%P!'&hL!wD-w!wD0Q!wD=!t-3!w>,vQ:Q!w>/:O!w,5Q!w,/Qfv!w,5!ta,x!ta0RQ:Gf1!ta5!ur%z!y#?wQ:R!y#7xQ1|fw!y#1!&bn&:R!tx/Rfw!tx3!xwG{Q1|fz!xw&S!xw\y!xwR}!xw%T!xwL!w6%z!&Qn-:Gf3!w351Cf6f1O2Q!t'3!w3,zQ2if{!x%0U!y+0S!v=+4!w2'U!w2/Ufz!w25!tU47!tU$1Cf~!xh?{Q2if|!t[0V!xx7|Q1|f{!xx15!tl'V!tl/Vf{!tl1!xvFp+01@Q1|f~!xy&W!xy\}!xyQp+01Bf!'%BO!w,19!w,&p+01A!w0?~Q2i!u^%!w3/X!xh0W!vz+8!vz'X!vz/Xf~!vz3!t,&!t$&!t0$A!t00Y!x=6!sL%1|!w>&!xC/9!tG'Y!tG/Y!sP%!tJ-!xDJD!t4&C!xG&Z!xG[!wo$!xJUF!xJP!vi+B!vi&C!~P0!wp-Z!vO+<!vO&!sW%D!wB0[!vb/[!sw%!vb0!vM3E!vM&D!vM&\!t5+=Q1J!#^t$:]g02f]S:^Q!s%:!sh%5yg02g_S:_Q2{!$@?&9zO2S:`O2S:aO3Q6iQ!sE%28O2S:bO3Q79Q!sX1|O2S:cO2S:dO3Q7S!sX'9O2S:eO3Q7r!sX1:6O2S:fO2S:gO3Q8=!sX':O2S:hO3Q8Z!s9$!#=V$S:iO3Q8{!s9$w!s9&jO3Q9RQ!s-$!vK%S:k!#n1+!wK%!v<2!wK+E!wK0lQ9w!wK+l!v:%:7!wK>F!wK&E!|$1>Q:]Q!w;AEQ5yQ!vw+!vl'!vU'!vJ'!v3'!v$'!uu'!uj5!zu%ef0O1Q:kQ:BQ!#HY&20Q:!&7j&1~!#HQ120!#HQ+]!#HQ%!#HL$!#4f&!'}/$~!+-0&;!sj$dO3Q:]O3g01AaS:mQ1<Q:]!sV$!vA3H!vA&G!zf&n!vD+@f0!vCBG!vCkS:o!vF&i2K1b!y2$Kf1Q20f0O6!u'5G!u'&F!xF1?!vk$!u%@F!xFrg0360S:p!#6@FJ!u+&I!u+%!#6=]H!#6=TL!#6=Jf@Q:p!u<>I!u<&H!wB1AQ!+'X'!uM\G!uM6A!#TP+<Q1CfAQ2>O2S:!$NB$MO1O3!ug1G!ug&K!ugCQ:oQ3~!#40&!{^-!y\$o!uAUQ:o!uB,F!uB/S:r!uE&@!uE2@!uE&s!uE,S:t!uH01CfB!#@%,J!uN5S:uO2S:vO2S:wO2f0Q3~Q:rQ:wfh!'lo$!v|$p,!'lr&!to$p!'lu&iO4O5g03PkS:x!sS&H!sS1!'z6+jO4S:yQ1PQ9l!#g&%:`f0Q3\Q1>!'{X%4]O2S:zO1S:{g03R;S:|Q:zQ2VQ9lO3O2Q!'6M+3RYS:}!sA%!sv&2\O5Q3!'6[$3SmS:~!$#PA4FQ4I!&dj'!uS$O!&}UZ!$/]~!$/]EO!$/OV;0!$/O/6^!$/G:;1!&bv'!~%$!vD0!$/TN1LQ1!%gO$S;2eO@!y|%!#6b%H!#6b&!yZ&g03U>S;3Q2HQ:yQ9lQ:`O4O5Q!z+$!s[&I!s['S;4!z:'!sY%!z@%H!z@+kO4!sj'S;5!zH$m!#nh%28!zH%:{Q!z0,m!z00Q!z'&!sY+!z'+Q!y~VG!y~yQ;0Q!wr2J!wr\!wg1Q;4!#;A&!w,1;5Q9mQ28!w`0!wc&J!#;|2S;6!sd2!wq-!+#]+l!wq,!t''S;7!wy$n!#sz%:c!wy6n!wy8!sY'!wyaH!wy~!wy1K!wyl6!#@4&!w;27Q9nQ:c!wy3!w|&K!#@z:S;8!x+7!x2/!++6+m!x25!tD'S;9!x:$o!#yR%29!x:6o!x:8!sY+!x:`I!x:~!x:1L!x:l8!#E@&!wI29Q9oQ29!x:6!x=&L!#F9BS;:!xE=!xK/K!xK+n!xK=!t]'S;;!xS$p!$#{%:f!xS6p!xS8!sY'!xSaJ!xS~!xS1M!xSl:!#Je&!wW2;Q9pQ:f!xS9!xV&M!#KiJS;<!x^C!xd/!+1n+o!xdE!tv'S;=!xl$q!$-,%2:!xl6q!xl8!sY+!xl`K!xl~!xl1N!xll<!#PK&!we2=Q9qQ2:!xl<!xo&N!#QZRS;>!xwI!x}/M!x}+p!x}M!u7'S;?!y,$r!$4P%1M!y,6r!y,8!sY'!y,aL!y,~!y,1O!y,l>!#VJ&!ws2?!v3$M!y,?!y0&O!#WdZS;@!y8O!y>/N!y>+q!y>U!uP'S;A!yF$s!$;4%!yF8s!yF8!sY'!yFaM!yF~!yF1P!yFl@!#\b&!x%2A!v3$M!#Td%VD!yH;!yK&P!#^1bS;B!ySU!yY/O!yY+r!yY]!uk'S;CQ1PQ5FQ:jf0Q:~Q:mQ4]Q2wQ4]!#VT'WTS;DQ2VQ5F!&up&3!yT$pB012D!y|,!sL+9?!sH&dQ:>Q1?Q:jO2S;Eg03XaS;F!#iH';GO6!z>TN!z>~!z>1Q!z>_!uNB!$em_!$hb%!%%7C!$W+$5FO2!$euI!xn0!$ng$!xc+2Q1P!#a#%D!uS~!$c6&1Q98!'>o%N!u^G!ty$1qO2Q4K!ufL!s_+9?O2S;!'ZB$eQ1LQ;H!ue$eQ;EQ;GO6O?!#3U,B!#i1&!~'+CO5Q2OQ2!$_R$!#a^&R!sF'!}s%Q!}s+!+OU$!sw+!#3y=S!#Zk+I!#V1+J!#Q6+K!#Kz+L!#FM+M!#@_+N!#:X+O!#46+P!#mG';Q!#4A`R!uL+1!#4AdO5Q1BQ3a!y3%!t_YS!t_+2!t_eg03Z1S;R!#i&'!#hf+S!#hf+!t@'O6O3i2L3HF!#ad$Li2M2Hf!s2$Mfs!y6$OQ2!%\%&!y?+V!y?1U!sv'Q46!yj%f1!yJ$!yLKW!#qRj!y1aV!u>52f1O4!y>~!y>NW!tl53f2!tlgQ!yF8W!yF9!y?%!y9%i2N1z!s1$Nf0!y>$OQ2QQ2!$mT'!yG'Z!yG1Y!uA4!s/$R!w8+!yTP[!yT~!yTNZ!uK>!wo$!ya~!yaR[!ty>4f3O4!yn~1[!ynE!yi%!yo,Q!yo$!$tK1!yr'^!yr1]!uR=!s/$Q!wV0!z#P_!z#~!z#N^!uXG!x5+!z4~!z4R_!u-G5f4O!zA~!zA%_!zAQ!zG,P!+w`'Q!zJ8b!zJ1a!uhF!s/$P!wy4!zWPc!zW~!zWNb!ueP!xX0!zd~!zdRc!u;P6f5O4!zq~!zq+c!zqW!zw,!zq=e!zq1d!uuO!s/$H!x;8!z~Pf!z~~!z~Ne!urY!xr4!{3l3\!{3+!+Ky$!+D9'!s5$g03[9S;S!va$!sJ+!+aB'!sJ'\SS;T!sJ2!+s0+g03^7S;U!sG&O2S;V!sa'0N^S;W!sa0g03_VS;X!s;3`nS;Y!s;3bHS;Z!s;3ccS;[!s;3e=S;\!s;3f[S;]!s;3h5S;^!s;3iOS;_!uY1!,1Z&!sJ+jiS;`!s_3lHS;a!sO2mNS;b!s:2nTS;c!sc3omS;d!s;241JS;e!s;32gS;f!s;34DS;g!s;35bS;h!s;37AS;i!s;38aS;j!s;3:?S;k!s;3;bS;l!s;3=>S;m!s;3>]S;n!s;3@:S;o!s;3AYS;p!s;3C=S;q!s;3D_S;r!s;3F8S;s!s;3GTS;t!s;3I2S;u!s;0Q:`!sD+JPS;v!sD128!sM'c!sM+KnS;w!sM29!sM'f!sM+MLS;x!sM2:!sD+NkS;y!tm3PGS;z!sY1!|k04QcS;{!sG&O2S;|!sL&!s;+!sq+SBS;}!s;3T^S;~!s;3V9S<0!s;3WTS<1!s;3Y2S<2!s;3ZMS<3!u&2M!s/2g04[gS<4!sb3]ES<5!#:5+f!#:5+S<6O1Q!+YC'S<7O3!s$~!s$=2!#>C-!x4&!#66/Q!#61@Q!#6+2!#5g&Q!#5b1Q!#5]1Q!#5X1Q!#5S1Q!#5N1Q!#5I1Q!#5D1Q!#5?1Q!#5:@Q!#551Q!#500Q!#5'0Q!#4~1Q!#4y1Q!#4t1Q!#4o1Q!#4j1Q!#4e1Q!#4`1Q!#4[1Q!#4V1Q!#4Q1Q!#4L1Q!#4G1Q!#4B1Q!#4=1Q!#481Q!#431Q!#4-1Q!#4%1Q!#3|:Q!#3wCQ!#3rCQ!#3m:Q!#3h1Q!#3c2!#3F:Q!#3A1Q!#3<1Q!#371Q!#321Q!#3,1Q!#3$CQ!~{2Q<5!s6+!~c'O3S<8!}gD!s$v!vu'!~V3Q!#4S$!u?%!~T3!sC0!,70,;U!s@$!%;A$2HQ;W!sP/;X!s40Y!s40Z!s40[!s40\!s40]!s40^!s40_!s4/!~S4!sQ0!~QB!sR0d!s40e!s40f!s40g!s40h!s40i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!s40s!s40t!s40u!s4/!~'-!s=/!~%7!sF0!~#6!sF0!}},!tJ0z!s4/!yq0{!s@$S<9!yt+<!t2';}!sj0~!s4/<0!s401!s402!s403!s4-g00LhS<:!s91KLS<;!sZ04!s4%!#=Y~!#=Y>S<<O3e!#Tz^!#O[G!wy%!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y~!#>Y$<:!s62;!s6'!#>;~!#>;=9lf7O4Q9mf6O4Q9nf5O4Q9of4O4Q9pf3O4Q9q!#|]fQ!#4Wc!#\h$fp!#\hW7f6O4!#b`~2:Q<6p!#bN,epB012L!s+$Mi2O2d6!s2$Oi2P2d!,ZT$Pi2Q2d4!s2$Qi2R2d!$6:$Ri2S2d!$0a$Si2T2d!%?2$T!+-s$i2U1pn200112U01012112N12Ni2V2p!$xE$V!sQ%!sL3U12N!sF~!sF$fr!+vU&!xYaP!vm'fsO!#gRyP!#gR8g01MoS<=!u7b!$25+t!u7f!#TV'UQ1wQ!$1S'f0O5i2W1l!w]$Wf1!u`9Q!u`7S<>f0O6!#hHGR!#hHr<>O5Q3~g00[!tM$!u&+!uQ%p,1p!u5,R!#Y4-?O8Q1!,[k%!v#'<?O4S<@!s>$YQ<?O1S<A!s4$Z!sL%!#@-+1!,I0?!sb&BO2O7S<C!$sP%2!,Ci&<B!,Ce+S<D!t0$!,?--Q;QO3S<E!s?$a!tl'1PO3S<F!s;+!,7E3S<GQ!,7H0!wUBU!$8M'<H!$8M'<I!$8M'<J!$8M'<K!$8M'<L!$8M'<M!$8M'<N!$8M'<O!wm%f1O4!,8l5S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<V!$up&<@Q<Vg04^]S<W!wG$Pp!$As%RQ8yQ:jQ!s>&O!s>,1p!s>-N!s>-nQ:i!s>'M!sn-9Q:h!s>'!$D5'RQ7QQ:g!s>'K!s>-OQ:e!s>'J!s>,6gQ:d!s>'I!s>-eQ:b!s>%p!$95%!s@&5UQ:afp!zA%!sB1O4e!$F8S!yI$X!$@#HNeS<Y!$FBeTO3S<Z!tB-!$FEQS<!&eCB5]Q5`Q!uNIS<\Q5Ve!$E>&{!$E>,U!$E>'S<]!$vt%012DS<^!u}T64Q65Q!um\1LQ6C!$w9$<_eS<`Q<_e!$L9&aO2S<aQ;F!$}F$O2S<bO6!uH1_Q1LQ<]!sE$!s4$!&57$UQ5!|M$c!sE&8;!%E=$!sG'!%89%!%h1/!+q-1b!%h#'<d!%h4,<eO2S<f!t-&g!t-&!sv71Q!s_1hO2S<i!tV%!tP0!-1J,!+nP+O1S<jO2S<k!t9&l!%+5,!&?$F!$~,;g028VS<m!&#WT!+Sp$!&R^19zO2O3S<!+7%'!t$:!&$pV!+G#$!+hZ'!tlG8C!&$p+!tXn!uk2<e!uk%o!tnT!so3h!so%p!u+,!tVPj!se%q!tV0!s$%!&;<D!|L%6]!&'Q$9zO2S<r!|5/6\Q6\!zn%!sL'5>O2S<s!|]3f0!v2$S<t!sX4!{_%u!{_,f0!u-$S<v!sR$!{>'1!+_o'O1!#3U,!#7`=!u5%C!~[/!~P%6C!~P1!}^%6CQ!}6&!|['S<weQ!s&$aQ<bO6O<!#A:&I!#9u/<YQ!#7CC6sQ6t!#7CKxQ6f!#7C66e!#7C,y!#7C/z!#7CTvQ6w!#7C`x!#7C%{eS<|Q<{!#7C'bO2S<}!#7C%28O2S<~!#7C8y!#7C46eO2S=0!sE&!#7C2<f!sG&1!sG&!#64+<k!sA&2!#5djQ!#5_WuQ4AQ!#5I}!+JK'!tVG!#5Iy!#53$!tXP!#4uK!#4_$!t&+!#4_P72Q!#4U371!y7%72Q!#4K2<t!sD0!#47'<v!s>$!#4,bx!{E/!{:%6x!{:1!{/%6x!{/'!z|'S=3eQ=3eQ<}Q<~!#4,-J!#4,S7>Q7?!#4,J=4Q77!#4,7g!#4,+=5!#4,-=6!#4,S7AQ7B!#4,_7!#DJ%=7eS=8Q=7!#4,'dO2S=9!#DJ&cO2S=:!#4,7=5!#4,5gO2S=;!sE&!#4,6!sG$<!sG&!#4,0!sA$=!#4,~!#4,C!+4u$!#4,~o!~SH!tV%!#4,~!tXQ!#4,Ro!#4,XL!#4,5K!#3g%L!#4,7!sD-!#4,/K!#4,c7!#A4/!{:%7!#A41!{/%7!#A4'!z|'S=>eQ!s&$9Q=:!#4,-K!#4,T]Q7^!#4,K?Q7P!#4,67O!#4,,@!#4,/A!#4,T`Q7a!#4,`b!#4,%BeS=CQ=B!#4,'eO2S=D!#A4&9O2S=E!#4,8@!#4,47OO2S=F!sE&!#4,5!sG%G!sG&!#4,/!sA%H!#4,~!#4,D_!#4,~4AQ!+3O'!tVG!#4,~!tXQ!#4,Q!t&+!#4,Qk!#4,5j!#3g%k!#4,7!sD-!#4,/j!#4,db!#4,/F!s:&!#4,0G!s<&!#4,&!z|&S=IeQ!s&$DQ=E!#4,-L!#4,TwQ7x!#4,KJQ7p!#4,7Q!#4,,K!#4,/L!#4,TzQ7{!#4,`|!#4,%MeS=NQ=M!#4,'gO2S=O!#A4&fO2S=P!#4,8K!#4,5QO2S=Q!sE&!#4,6!sG$R!sG&!#4,0!sA$S!#4,~!#4,Dy!#4,~!+$&-!tVG!#4,~!tXQ!#4,RY!#4,W86!#4,48!+I`%86!#4,6!sD/!#4,-85!#4,d|!#4,/Q!s:&!#4,0R!s<&!#4,&!z|&S=TeQ!s&$OQ=P!#4,-M!#4,S8FQ8G!#4,KUQ8:!#4,689!#4,,V!#4,/W!#4,S8IQ8J!#4,_8!#5X$S=XeS=YQ=X!#4,'hO2S=Z!#A4&:O2S=[!#4,8V!#4,489O2S=\!sE&!#4,5!sG%]!sG&!#4,/!sA%^!#4,~!#4,C!'j=$!#4,}!'tS'!tVG!#4,~!tXQ!#4,Q!t&+!#4,QT!#4,5S!#3g%T!#4,7!sD-!#4,/S!#4,c8!#<L/!{:%8!#<A1!{/%8!#<6'!z|'S=_eQ!s&$ZQ=[!#4,-N!#4,TbQ8c!#4,K`Q8X!#4,'u!#4,+1n!#4,,a!#4,/!,IDSQ8eQ8f!#4,`j!#4,%ceS=dQ=c!#4,'iO2S=eQ;F!&0Q'=f!#4,+u!#4,,a!#4,41nO2S=g!sE&!#4,5!sG%h!sG&!#4,/!sA%i!#4,~!#4,Dd!#4,~4AQ!'hs'!tVG!#4,~!tXQ!#4,R]!#4,Xt!#4,5s!#3g%t!#4,7!sD-!#4,/s!#4,dj!#4,/g!s:&!#4,0h!s<&!#4,&!z|&S=jeQ!s&$eQ=f!#4,-O!#4,S96Q97!#4,KkQ8xe!%L,51p!#4,,l!#4,/m!#4,S9:Q9;!#4,_9!#\m$S=neS=oQ=n!%J~'!u21!#3o$l!#3o5pO2S=p!sE&!#3o6!sG$q!sG&!#3o0!sA$r!#3o~!#3oC!'N\$!#3o~~!~=H!tV%!#3o~!tXQ!#3oR~!#3oW9K!#3o49J!y7%9K!#3o6!sD/!#3o-9J!#3oc9!#cK/!{:%9!#c@1!{/%9!#c5'!z|'S=seQ=s!%TL+!#3o'P!#3oTVQ9W!#3oKtQ9P!#3o68y!#3o,u!#3o/v!#3oTYQ9Z!#3o`[!#3o%weS=xQ=w!#3o?u!#Mg5yO2S=y!sE&!#Mg6!sG$z!sG&!#Mg0!sA${!#3o~!#3oDX!#3o~!'IH-!tVG!#3o~!tXQ!#3oQ!t&+!#3oQd!#3o5c!#3Q%d!#3o7!sD-!#3o/c!#3od[!#3o/y!s:&!#3o0z!s<&!#3o&!z|&S=|eQ=|!#3o-3~Q<AQ<Ufl!u4$!$PC+g04_lQ<?!%dZ$EQ11Q!'1_$S=}!&F<$!sS1aL!sS'!sF9b!ss212Q!/Uo$O1S=~!sX7d!sx,!sF8e!sx0zO1S>0!sN7gJ!sN'!sF9hh!sn/9O1S>1!sN7jD!uX1!sC0k\!sC/!xT'!s$'eQ<!+7q$<CQ<Tg04m5S>2!#81$!$U:J!#8U$1O2S>3!$QD%!si&!/2tC>3!$Q]%!sW&N!sWGnQ:i!sW'M!sWF!$R7$!sW&L!sWF!$RP$!sW&K!sWGOQ:e!sW'J!sWF!$S&$!sW&I!sWGeQ:b!sW%p!%dB$!sYD!$S\$h!#8aB!%mZ^!,rA%>!#5o'!%mO=!'k=&!,r~&!%mQL6:!'AJ,!sf+eS>4!uRB!$Uq&1]!$[h+!%|HLS>5!#?8R!&MD&!'O'm!-PK94O6!waA!$JJ'6YO3S>6Q4AQ!-Km'!'O#,!skHg01DE!x_&6YO3O3S>7Q!&NvSE!s+$?!vD,1Kf2Q!$J5%f1O2S>8Q!/eZ$!s<&1g01DhS>9!xf'f!#8}$>:!#D%%!&OW1E!s+$?f0Q1[!{p&!xh/P!&b&%!#CrSS>;Q<\!#jC+<^Q<`!$JW&S><!#j]5!%&L-!u6,!$c$%!u:$=!$U3$>!{K$<!zb,O!#CUD2H!y~;V!wm$Wf1!,t^%3O2O4S>?!z=C!#D'V!y5&!,tQ$!-ou%2S>@Q4N!%yI$!-XZ'!snA!z\%>!#g{+S>A!z_+!tgW!z[%!tm%>@Q5ZO3S>B!tZH!s[&BQ62!u:2!{KKi2X4__x!$t&$X!wq,!y,'f!%|%&!{L%>8!{:'C!sI&>:Q1Of3!,uI$>D!{s'Q>!+YJ$f!y7&!{a8X!#C?$!{b6HO4S>E!{e-!#CP9!zM%6C!zM0!$S'+@Q>4Q>5Q>;Q<x!{w-zQ<|!$FI&S>F!{w6>=!$N}$>G!{V$y!{Vh!{?E!yaq6kO3S>H!yaOH!ya]!yY3!y95vO2S>I!y9,I!y9FQ!xuH!wl$6x!xu3!$Ks%!xu-=4!x[,=6Q=8!$?9&S>J!xu:gO2S>KQ1LQ=5!xu~!xu~nO3S>L!xuOL!xu~4xO2S>M!xu,M!xul!wl$7!~l3!$Dc&!xu/?!xu-AQ=C!$8%&S>N!xu97OO2S>O!xu$@!xu~!xu}7UO3S>P!xuOP!xu~54O2S>Q!xu,Q!xul!wl$7b!xu3!$=S%!xu/!~R-=LQ=N!$0q&S>R!xu:QO2S>S!xu$K!xu~!xu~XO3S>T!xuOT!xu~55O2S>U!xu,U!xul!wl$7|!xu3!$6C%!xu/U!xu-WQ=Y!$%a&S>V!xu989O2S>W!xu$V!xu~!xu}8?O3S>X!xuOX!xu~5=O2S>Y!xu,Y!xul!wl$8K!xu3!$/3%!xu/`!x['uQ=bQ=d!#zQ&S>Z!s@,!xu/1nO2S>[!xu$a!xu~!xu~\O3S>\!xuO\Q4Q!xu{1mO2S>]!xu,]Q1S!xui!wl$8j!xu3!$#{%!xu/k!#ou+=mQ=o!#ff&S>^!#p75>=!#|3$>!s4$=l!xu~!xu~}O3S>`!xuO`!&Mb'!xuvoO2S>a!xu,aQ1q!xui!t6$9!#CH0!#l8+!xu/t!xu-vQ=x!xu,b!xu98yO2S>c!xu$u!xu~!xu}91O3S>d!xuOd!xu~5FO2S>e!xu,e!xul!wl$9[!xu<<C!#n#$DQ<SfdQ<D!s5%EQ<Rg04nDS>f!%C@/P!#mb&!s=1O!#mH&!s=1N!#m-&!s=1M!#ll&!s=1L!#lR&!s=1K!#l8&!s=1J!#kv&!s=1I!#k\&!s=/!#kd$!#kB$`Q<\Q!#aS2!0F:$!%<6+!&`-&2!+51&5Uf0!+5#$0Q!-\c$p,3HFS!+;I-5U!#d]$g!+5N$6CO2S>hO2Q1KQ!s;+!-\J$>iQ6JQ>gQ>h!sA,L!+;/$>g!+;/Af1f!-aS%!t>%j!-[T$Q!-Xg,>i!#kLA6[Q6`f0f8p!-Ry&>k!ye-!#eV@F!ug%!sa$1!+85'Q!uP%le!~f&!+7A%!v{/BO3!#]K+9Q<xQ!#]'2!sR%!%0B+!wO46e!wO-x!wO96e!v7%m!vw&xO2S>n!wO&!s;'!-Be$>o!wO$mQ>n!sA,!-BY%>m!wOG>j!-BW&!-AT+>o!wEB70Q73Q!w9P!vw<!-Eu$!%$B,9Q=4Q!#[,2!sR&g!vw=g!vw,7!{H:6g!vw%p!vG%7!{H$!+<Q%!s;+!--B$>r!vw$pQ>q!sA,!--6%>p!vwJ!--4$!-,1,>r!vwCJQ7M!vwkg!vw&!#YO&9Q=?Q!#Y/2!sR%!$u~+!vw47O!vw-b!vw97O!vw%s!vG&bO2S>t!vw&!s;'!,qM$>u!vw$sQ>t!sA,!,qA%>s!vwKbQ7gQ!,p<,>!,0'AQ7iQ7l!vwj!,t]$3!#WQ+9Q=JQ!#W12!sR&Q!vw=Q!vw-|!vw:Q!vw%v!vG&|O2S>w!vw&!s;&!,]&%>x!vw$vQ>w!sA,2!vw&v!vwK|Q82Q!,[q,>x!vwB84Q87!vwkQ!vw'!#US%9Q=UQ!#U32!sR%!$cb+!vw489!vw,!,HB$!vw589!vw%y!vG&KO2S>!-RU%!s;+!,H8$>{!vw$yQ>z!sA,!,H+%>y!vwJ!,H&$!,G#,>!,PYAQ8RQ8U!vwj!,KH$3!#SU+9Q=`Q!#S52!sR%!$ZT+!vw41n!vw-j!vw91n!vw%|!vG&jO2S>}!vw&!s;'!,0>$>~!vw$|Q>}!sA,!,/z%>|!vwKjQ8pQ!,-?,>!'$eB8rQ8u!vwj1nQ8i!vw$!#QW%9Q=kQ!#Q72!sR&p!vw=p!vw,!+oI$!vw6p!vw$?0!vG%9@O2S?1!vw%!s;+!+o?$?2Q6JQ?0Q?1!sA,!+n{%?0!vwJ!+ny$!+m=,?2!vwB9IQ9L!vwkpQ9?O3!#Ib+9Q=tQ!#O92!{D&y!~i=y!vw-[!~i:!+$U$?3!vG&[O2S?!/yb%!s;+!+[3$?5!vw$3Q?4!sA,`!vw&3!vwK[Q9`Q!+Yz,?5!vwCbQ9e!~iky!vw43~Q<FQ<Qg04oRS?6!$M`%Q1!&xw%Q?6!$Zd%Q1P!%gn$!s9$!0IV&!%h4$!s9$M!s9+=Q:h!s9$L!s9'7rQ:g!s9$!0O\&!%i6$!s9$J!s9+9Q:d!s9$!0]-%P!%ir$Q?6p!%e\&Q!'0\&f\!/h>$!s$/!uE$GQ<P!sk$!$>o+!$$M%!uH-!sA3!uP-!sA4!uX,!sA4!u`,!sA3!uh-!sA4!up,!sA4!ux,!sA3!v$0!sC3!v0%X!v061<Q2eg050]S?7Q:jQ<OQ9Rf1Q!s4&NQ8{!s4&iQ<MQ8Z!s4&hQ<LQ8=!s4&gQ<KQ7r!s4&eQ<JQ7S!s4&dQ<IQ79!s4&bQ<HQ6i!s4&ap!%o4%f1fY!/&s%5!s$3!zj/O!s$2!'fyK;QQ<?O;e!{k$Li2Y2Ev!s2$Y!s8'Z2HF!s2$!$Sg$L!s2MQ3~!'ga&:vQ!/m_-@Q40O2S?8!/mQ,S?9Q1!'h0/!0l`+eO!0l[%?:O2S?;Q1J!'xk'yO2O1S?<O3S?=!sh<2Q2!/}}$!sm%>O2S??Q1JQ:`O1S?@O3S?A!sd;24!s_+BO2S?C!s_$cO1S?DO3S?E!tE<U!s_+FO2S?GQ1Jg025?Q:`Q!+W{&!u5$!sJ$I!sn8>!si'JO2S?K!tJ$!sZ$LO3S?M!tG93!tG+NO2S?O!0}X%S?PO2S?QO2S?RO2S?SO2S?TO2g051eS?UQ1<Q?8!'zj/H!'zj-?Vg052CS?WQ:3!x4$O2O!/r`+f<Q40O1Q3\!tb$!xK'2S?XO6Q?9Q!'wz$!s?'!s2$BQ1<f0!xx-!{9$KQ?X!'pF$40O2f0O6i2[1A!yp$[Q3~Q?=Q?TQ!u$&;!u$&?VQ!th%?:!th&?<f<Q?:!tb+?<O2S?YO6Q?=!t\&?<!tV/?<!tP,Y!tP%?:!tP%!tK-AQ?S!tK'?!tK4>!tK'@f<Q?>!tK,@O2S?ZO6Q?A!tK'@!tK0@!tK,Z!tK&>!tK4EQ?R!tK'C!tK4B!tK'Df<Q?B!tK,DO2S?[O6Q?E!tK'D!tK0D!tK,[!tK&B!tK4IQ?Q!tK'G!tK4F!tK'Hf<Q?F!tK,HO2S?\O6Q?I!tK'H!tK0H!tK,\!tK&F!tK4MQ?P!tK'K!tK4J!tK'Lf<Q?J!tK,LO2S?]O6Q?M!tK'L!tK0L!tK,]!tK&J!tK0!tB&O!tB4N!{h+!+J\&C!|C%!s@'S?^f<Q?N!t\,^O2O6!}m&?OQ?^O3Q<=!t^$!sk1I!sk$S?_!t0%<!~I,B!s@&`f0!u0'f0Q?_g02h\Q?_O1!t0+!uD%NO2Q?_O3!}7'!'w9$!s>%!v#,!11^&!sw$p+01EQ!t1$!u|&!s+%!#9^0=f@O!-Ym$:tQ:u!vG&!'xf$!vG/2>!vG,1MO1f<Q2!|#,!'y;&2S?aO6!sq$m!s>-!wr/!'yf'!ww'aQ:q!wp-2@Q2Ef:f1g03>Vf!&>T$@Q?:!s/'>!s/'B!s/&2!s8+F!s/'J!s/&!#6O':0!#6O%Q2kQ2@O!+V-1Q2CQ3tf0O5O2i2\2Hr!tl$\!s+$0!vP/i2]3Hms!t{$]!s+$Ji2^4__rc!s4$^!sY$]i2_4Hinv!s4$_!&8f&111000!&8f$!+S#$!sF$Ji2`3Hf!tB%`!sSEa2H!1$4$a!sRC!s+$2!&:5'!sL-124000i2b1!#>z$bi2c4Hso!#HA$ci2d3Hfb!s3$di2e3Hv!s3%ei2f5Hpin!uy%fi2g4Hsc!$VE$gi2h3Hs!v$%hi2i2MS!s2$ii2j3Hg!uX%ji2k3HmP!s3$k!tk7!ue1l3HmS!s3$l!sSEm3Hag!s3$m!sSEn4Hle!/FZ$n!sTEo3Cp!+2B$o!sSEp3HL!t$%p!sSEq4Har!v;%q!sTC!s+$M!s+$3!&?V,0!xG1!sR%!sr=i2r6USTRM8!wf$ri2s!s6%!$h:$si2t5UWIN!s5%ti2u4UPB!s4%ui2v3US!s3%vi2w3US!sm%wi2x2_H!tK$xi2y2HD!s2$y!uyEz3HP!/Lq$z!sSE{3HS'!s3${!uY?|3HL'!tg$|i2}2P!&D_$}i2~3P1!ss%~i303HBIpB0130i312ds!s2$!sR%Ci324reg!s:%2o").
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
  intros regs m s k HB Hk HI P14. pose proof HI as (P10 & P11 & P12 & P13 & P15 & P16 & P1).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & _ & _). unfold mapped, dsl_SIZE in MS.
  assert (FIN : forall R (pc : word) a,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_init_block + 0x2c)) : word) m s6u_rom) (mkst R pc (wbytes m (zw a) (Z_to_le_bytes 2 0)) s6u_rom) ->
    a = S + 212 + 4 * Z.of_nat k ->
    IREGS R -> getr R 14 = zw (4 * (Z.of_nat k + 1)) -> (forall r : reg, reg_in r [14; 17]%bv = false -> getr R r = getr regs r) ->
    exists R' m',
      msteps s6u_segs (mkst regs ((waddr! (AddrU.f_init_block + 0x2c)) : word) m s6u_rom) (mkst R' pc m' s6u_rom)
      /\ BRm m' (set_tree_fc s TL (arr_set (tree_fc s TL) (Z.of_nat k) (wrap16 0)))
      /\ IREGS R' /\ getr R' 14 = zw (4 * (Z.of_nat k + 1))
      /\ (forall r : reg, reg_in r [14; 17]%bv = false -> getr R' r = getr regs r)).
  { intros R pc a Hms -> QI Q14 Hfr. exists R, (wbytes m (zw (S + 212 + 4 * Z.of_nat k)) (Z_to_le_bytes 2 0)).
    split; [exact Hms|]. split; [| split; [exact QI | split; [exact Q14 | exact Hfr]]].
    change (S + 212) with (S + toff TL). apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); [exact HB | cbn; lia]. }
  destruct (Z.eqb_spec (Z.of_nat k + 1) 286) as [E|NE].
  - irun 20%nat (IPINS ++ [(14, EShl (EVar 33) 2)]) [false; false] [S; Z.of_nat k].
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ (zw ?a) _) _) =>
      apply (FIN R _ a Hms); [lia | ltregs HR | lreg HR | fr_weak Hfr] end.
  - irun 20%nat (IPINS ++ [(14, EShl (EVar 33) 2)]) [false; true] [S; Z.of_nat k].
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ (zw ?a) _) _) =>
      apply (FIN R _ a Hms); [lia | ltregs HR | lreg HR | fr_weak Hfr] end.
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
  (*     (             ,            ): the run with its five side conditions open (it was 3.5 s u as one sentence);
     the run's goal 6 first (irun's closer, then the old continuation), then the side conditions, last goal first *)
  irun_open 200%nat IPINS IB_DIRS [S; 0].
  6: (match goal with
      | _ : regs_ok _ _ _ |- _ => idtac
      | |- _ => side_closer
      end).
  6: (lazymatch type of Hms with
      | msteps _ _ (mkst ?R _ ?M _) =>
          ib_fwd HB M; exists R, M; split; [rewrite <- P1; exact Hms|]; clear Hms;
          split; [cbv zeta; lazymatch goal with H : BR _ _ _ _ _ _ _ _ _ M _ |- _ => exact H end | fr_weak Hfr]
      end).
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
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
