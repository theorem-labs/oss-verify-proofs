(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TrStored6p () := KReplay.lz_vm "#$ZSC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrI!v>=Z00C9!t:T2E17BitsLib2BR!t{V4D17b2DP5DPImg5psegs!x4>Z02!v0f9SendModel4upd4C56Stdlib6ZArith6BinInt1Z2le!tZ@1!s`<3addC!xK15Logic3notI!s?72eq00C<!v_Y3D6P:TrStored6p3FXG4Walk3FRM!t<83and!x_[6MemRel4cell!uw=subK!{D;3nat!|S/!sE71C!|M@;bv_unsignedC8!y$UPropExec4getrK!}`D1K!vd74True01!w|s5TREGS!y<:x00I!ufU6CatSim6msteps00!vQ`mkst!~I[3D6P6Segs6p7s6p_rom!zDY<TrSmall!}}$8tsb_lenA!srY:SymEx2Expr2zw!sjY8DSLayout=p_pending_buf!#80;4bool!}9[9!u#%Tac6reg_in!|Z<4lis!|z?!sF%1K!tuA2!#8i`3BRH!vtb8dsl_SIZE!#3x<pow!|B9or!#5Aa;sub_franges!v$a6BR_out!v'b;dsl_scalars!sqb:dsl_arrays!#<GfTree!}H$9tree_len!toc9dsl!|_$A!x1`9!s7$!wB]!sm&6mappedK!#C>B!|?b8BR_cell!wZg<DeflateState:ds!#4L&!t%s9ds_bi_buf!t$s;!t$%valid!x+`5!vrk!#Gy%7arr_get!ugs>!wl,!vnZ!#?F-eesApi6p:call_frame!#>=^9u64_range!#G^=t!#CD@4BvWf!|S,5Lists7ListDef6Forall02I!xZY!#;b$8sideco!#Fe]!sn'c_denot!#=@b3mkEC!#Fq;app!vm<6modulo!#>icNoVals!smc2F!#@Cc3F0'K!xKi5!snY!#Cx,4expr02!t^j3!sn`6region01!uLj3!uLj1K!#Y{?5Instr;branch_!sX&!u8i!#N782ex01I!#FR@!#LR_3rdn!#={C1!#]1:?!s<26BvBase=bytes_le_to_Z!scSZ_to_le_!sk$K!#U';1!#Vu78eq_ind_r!#Ge<mu!#T|<6of_nat!wR:q01!#6a_B!v60_of_ZC!yTc2e!#>i`<cell_read_at!v6<>pow_pos_nonnegI!#U{<0!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!u@$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!}^=uni!t\?4ki!#4&$!tXK!sQ77EnvRing5PE!#86$!stC3Op2!#Ro>!u'$1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#T3A1!sxA=!sx0C!xo<4find!zL<9mod_smallK!zKM!vsE5Psatz06!sOK2!tLN1!{q@3!{SF8!sJF6!yrE3!sIE1!z=I!spF4!u&F5!sJF!t9F7!smF7!uOI5!#5y75False!#5&A!#k3<7add_0_r!#JoB!#:D`9scs!#J$h=!t^%_of_rev!stc7pins_ok!#6e<prod00I!#Boh0K!t6A!#?f85proj!x0==mod_pos_bound!sh=2!#>Vdv!w7d8vb_goals!w8<3nat!#fYd8f!t6&!y8drg!so$I!#Kaf!#ST`7flat_ok!#Rg<snd!t0`6sok!t/@fst!#HIJ>Riscv!sE+8store_ok!wWc>symex_!su+!#5M4;ZifyClasses;rew_iff_rev!#6=2Peano2le!#Bc7!sk/5mkre!#IW34Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!#KT8!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@Eapp!sK69SatDivModCZ_mod!#H{%!s,&!#MJ<to_na!#8{c8!}s&!~dd;!z3&ound!#zPr2tC!#Vh_9sym_state01!#4T`sentry00K!slg!#Wkj:!snj8!snj;!#=Z+!$-T53I!x9j!#8y`3run!{Zd!x6$!t]%!#8`;6length!$52=N00!#iF@5bv_eq!#;``regs!#9R[!zw+_reg!#>odchang!#Y8Z!sn-sr_pi!#xQZ!uJ&5sr_i!#>Rainv!vyc4s_pc!sh`9mem!#J_^!v-+_log!#ccU7CatExec6wbytes!#a@<div!sC<4lxor!#=k76!#bA$!uRY!#{?&<BR_st!#y>y:se!t%+!tt`>!tt+!#z2$!tvr<!tv&!#{7]!tx'=!tx+use!sri!#~}y;se!t&,!tv`8!tv&b!tqs?!tq-!z^j!$#/-s!$#/g!sx&5wrap8!vga7BR_eqst!sla:upd4_cong!#n;<4land!usm6wrap16!#Hi<shift!t]?notC3!#>0$7tactics<f_equal_help!tzm4parr!#H^r6s6p_b0!s}y1!s}y2!s}y3!z|Y!$DM/@!{%$!$Bt-!#3`q=d!s3%!#G_a!#ti$@cell_write_other!#>j]D!#GB$_!#ys/!#yX;tra!#Csa6sr_get".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition SB_CLOB : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
Definition tsb_src (F : franges) (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state)
           (buf : option Z) (bufp stored_len : Z) : Prop :=
  stored_len <> 0 ->
  exists off, buf = Some off /\ bufp = p_window p + off /\ 0 <= off
    /\ off + stored_len <= arr_len (ds_window ds)
    /\ cells DPImg.psegs mem (p_window p) 1 1 (arr_len (ds_window ds)) (arr_get (ds_window ds))
    /\ (forall j, off <= j < off + stored_len -> 0 <= arr_get (ds_window ds) j < 256)
    /\ 0 <= p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63
    /\ disj_franges F (p_window p) (arr_len (ds_window ds)).

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word).
Variables (sp : Z) (buf : option Z) (bufp len last : Z).
Hypothesis MEMCPY : memcpy_run6p.
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation W := (p_window p).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).
Local Abbreviation nb := (sb_nb ds last).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
(* 1.4 (unit-d, shared step 5): the inline bi_windup stores bi_used (`sw a3,8(a2)` at        , S + 5944), a junk
   range of the layout that BRH's frame does not name; BitsLib.BR_st_bi_used keeps BR across it *)
Hypothesis Hbu : sub_franges F (S + 5944) 4.
Hypothesis HBR0 : BR6p F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_stored_block ds buf len last) <= PBL.
Hypothesis Hlast : 0 <= last <= 1.
Hypothesis Hlen : 0 <= len < 2 ^ 32.
Hypothesis Hfr32 : call_frame F mem S PB PBL sp 32.
Hypothesis Hsrc : tsb_src F mem p ds buf bufp len.

Definition CLOB : list reg := SB_CLOB.

(* [comment removed for export] *)
Lemma HR1 : tsb_hP ds + 1 + 1 + 1 + 1 + len <= PBL.
Proof using Hbinv Hroom.
  pose proof Hroom as H. pose proof Hbinv as (Hbv & Hbb & _).
  rewrite tr_stored_block_eq, tsb_tail_pending in H by assumption. exact H.
Qed.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia
            | symex_read_auto ].

(* [comment removed for export] *)
Ltac br_fwd2 HB M :=
  lazymatch M with
  | wbytes ?M1 (zw (S + 5944)) (Z_to_le_bytes 4 ?v) =>
      (* 1.4: the bi_used store (S + 5944) is crossed with BitsLib.BR_st_bi_used (sub_franges F (S + 5944) 4 = Hbu) *)
      br_fwd2 HB M1;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M1 _ |- _ =>
          let H2 := fresh "HBR" in
          assert (H2 : BR _ _ _ _ _ _ _ _ _ (wbytes M1 (zw (S + 5944)) (Z_to_le_bytes 4 v)) _) by (eapply BR_st_bi_used; eauto);
          clear H1
      end
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwd2 HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 + 4 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ =>
              first
                [ let Hi := fresh in
                  let ty := constr:(0 <= a - p_pending_buf p < PBL) in
                  assert (Hi : ty) by lia;
                  pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
                  clear Hi
                | pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                    ltac:(lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                    ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia)
                    ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                    ltac:(rewrite length_Z_to_le_bytes;
                          solve [eapply sub_franges_mono; [eassumption | cbn; lia | cbn; lia]])) as H2 ]
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* 1.4 (unit-d, after               ): the common tail is         (1.3.1:        , which at 1.4 is an `sh` inside
   the bi_valid < 14 path); the head stops there and t1_blk / tail_run / tail0_run start there *)
Definition hC : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrP.f__tr_stored_block + 0x118))] [].
Definition hVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17);
   (37%nat, 2); (38%nat, 2 ^ 32); (39%nat, 2 ^ 63)].
(* [comment removed for export] *)
Definition hPINS : list (Z * expr) :=
  [(10, EVar 32); (12, EVar 38); (13, EVar 37); (2, EAdd (EVar 39) (ELit 32))].

(* [comment removed for export] *)
Definition TREGS (regs R : bvmap 5 word) : Prop :=
  getr R 9 = zw S /\ getr R 8 = zw len /\ getr R 12 = zw (S + 5936) /\ getr R 11 = getr regs 11
  /\ getr R 10 = zw 65535 /\ getr R 2 = zw (sp - 32).
Definition FRM (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  cell DPImg.psegs m (sp - 32 + 24) 8 (bv_unsigned ra) /\ cell DPImg.psegs m (sp - 32 + 16) 8 (bv_unsigned (getr regs 8))
  /\ cell DPImg.psegs m (sp - 32 + 8) 8 (bv_unsigned (getr regs 9)).

Local Ltac hrun dirs rds pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in hPINS in
  let vbv := eval vm_compute in hVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs hC 90%nat dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.


Lemma E16 : 0 <= bv < 32 -> 0 <= bb < 2 ^ 16 -> (Z.lor (szwrap 16 bb) (zaluw ALU_SLL last bv)) mod 2 ^ 16 = nb.
Proof using Hlen. intros H H'. unfold sb_nb. apply nb_eqm2; [exact H | rewrite szwrap_eqm by lia; apply Z.mod_small; exact H' | reflexivity]. Qed.

Lemma div_mod_byte1 : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof using Hlen.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eq6p : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof using Hlen. intros e nb E. rewrite div_mod_byte1. apply byte1_eq. exact E. Qed.

Lemma srl_eq_exact6p : forall l b, 0 <= l < 2 -> 14 <= b <= 16 ->
  zaluw ALU_SRL l (szwrap 32 (0 - b + 16)) = Z.shiftr (wrap16 l) (Buf_size - b).
Proof using Hlen.
  intros l b Hl Hbv. rewrite (szwrap_small 32) by (change (2 ^ (32 - 1)) with 2147483648; lia).
  rewrite zaluw_srl_small by lia. rewrite wrap16_mod', (Z.mod_small l) by lia.
  rewrite Z.shiftr_div_pow2 by (unfold Buf_size; lia). unfold Buf_size. f_equal. f_equal. lia.
Qed.

(* [comment removed for export] *)
Definition HCLOB : list reg := (2 :: 8 :: 9 :: SB_CLOB)%bv.

Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell DPImg.psegs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac tregs HR Hfr :=
  let A := fresh "A" in
  unfold TREGS;
  repeat match goal with
  | |- _ /\ _ => split
  | |- getr ?R ?r = _ =>
      first [ rewrite (Hfr r) by reflexivity; first [reflexivity | assumption]
            | symex_reg HR r as A; rewrite A; first [reflexivity | assumption | f_equal; lia | rewrite zw_u; reflexivity] ]
  end.

(* [comment removed for export] *)
Local Ltac hfin Hms HR Hfr P1 :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd2 HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          eexists R, M, _, _; split; [exact Hms|]; clear Hms;
          split; [eapply BR_eqst; [exact HB|]; clear HB
                | split; [unfold FRM; rewrite <- P1; split; [|split]; frame_cells | split; [tregs HR Hfr | fr_weak Hfr]]]
      end
  end.

Lemma head_run : forall regs,
  getr regs 10 = zw S -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m1 X Y,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_stored_block) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f__tr_stored_block + 0x118)) : word) m1 s6p_rom)
    /\ BR6p F mem0 S p PBL m1 (upd4 ds (tsb_hA ds last) (tsb_hP ds) X Y)
    /\ FRM regs m1
    /\ TREGS regs R
    /\ (forall r : reg, reg_in r HCLOB = false -> getr R r = getr regs r).
Proof using HBR0 HLb Hbinv Hfr32 Hlast Hlen Hroom.
  intros regs P10 P12 P13 P2 P1.
  pose proof Hfr32 as (Hsp & HFf & Hmf & HfS & HfP). unfold dsl_SIZE in HfS. unfold mapped in Hmf.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof HR1 as HRm. pose proof (tsb_hP_range ds) as HPr. clear Hroom.
  assert (P2' : getr regs 2 = zw (sp - 32 + 32)) by (rewrite P2; f_equal; lia).
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  unfold tsb_hA, tsb_hP in *.
  destruct (Z.leb_spec bv 5) as [C1|C1].
  - hrun [true; true; false] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)] [S; PB; pend; bb; bv; last; len; sp - 32].
    pose proof (sb_nb_range ds last) as Hnb. pose proof (E16 ltac:(lia) ltac:(lia)) as E.
    hfin Hms HR Hfr P1. st_eq; [ | lia | exact E | reflexivity].
    f_equal; [lia|]. rewrite (byte0_eq _ nb E). apply wrap8_land255.
  - destruct (Z.leb_spec bv 13) as [C2|C2].
    + hrun [true; false] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)] [S; PB; pend; bb; bv; last; len; sp - 32].
      pose proof (sb_nb_range ds last) as Hnb. pose proof (E16 ltac:(lia) ltac:(lia)) as E.
      hfin Hms HR Hfr P1. st_eq; [ | lia | exact E | reflexivity].
      f_equal; [f_equal; [lia | exact (byte0_eq _ nb E)] | lia | apply byte1_eq6p; exact E].
    + hrun [false; false; false] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)] [S; PB; pend; bb; bv; last; len; sp - 32].
      pose proof (sb_nb_range ds last) as Hnb. pose proof (E16 ltac:(lia) ltac:(lia)) as E.
      pose proof (srl_eq_exact6p last bv ltac:(lia) ltac:(lia)) as Er. rewrite !Er in Hms.
      hfin Hms HR Hfr P1. st_eq; [ | lia | reflexivity | reflexivity].
      f_equal; [| lia]. f_equal; [f_equal; [lia | exact (byte0_eq _ nb E)] | lia | apply byte1_eq6p; exact E].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition tC : cfg := CFG [] [] [EVar 37%nat] [AddrP.f_memcpy] [].
Definition tVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64);
   (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)].
(* 1.4: the common tail first loads bi_valid (`lw a3,4(a2)` at        ); var 40 is that value Y mod 2^32 (the loaded value only feeds the bi_used store) *)
Definition tVBY : bounds := tVB ++ [(40%nat, 2 ^ 32)].
Definition tPINS : list (Z * expr) :=
  [(9, EVar 32); (8, EVar 35); (2, EVar 36); (10, ELit 65535); (12, EAdd (EVar 32) (ELit 5936))].
Definition tPINS2 : list (Z * expr) := [(9, EVar 32); (8, EVar 35); (2, EVar 36)].

Lemma ret_ok_zw' : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof using Hlen. intros z Hz H2. apply ret_ok_even. rewrite u_zw_small by lia. exact H2. Qed.

Local Ltac trun Hms HR Hfr VB C rds pins dirs pv :=
  let R := fresh "R" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs C 70%nat dirs rdv pinsv vbv NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Local Ltac bits8 :=
  rewrite ?wrap8_mod', ?wrap16_mod'; rewrite <- ?Z.shiftr_div_pow2 by lia; rewrite <- ?Z.land_ones by lia;
  change 65535 with (Z.ones 16);
  apply Z.bits_inj'; intros n Hn;
  repeat first [ rewrite Z.land_spec | rewrite Z.lxor_spec | rewrite Z.shiftr_spec by lia | rewrite Z.lnot_spec by lia
               | rewrite Z.testbit_ones_nonneg by lia ];
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); try lia end;
  rewrite ?Bool.andb_true_r, ?Bool.andb_false_r, ?Bool.xorb_true_r, ?Bool.xorb_false_r; try reflexivity.

Lemma s6p_b0 : forall l, wrap8 l = wrap8 (Z.land (wrap16 l) 255).
Proof using Hlen. intros l. change 255 with (Z.ones 8). bits8. Qed.
Lemma s6p_b1 : forall l, wrap8 (l / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 l)) 8).
Proof using Hlen. intros l. bits8. Qed.
Lemma s6p_b2 : forall l, wrap8 (Z.lxor l 65535) = wrap8 (Z.land (wrap16 (Z.lnot l)) 255).
Proof using Hlen. intros l. change 255 with (Z.ones 8). bits8. Qed.
Lemma s6p_b3 : forall l, wrap8 (Z.lxor l 65535 / 2 ^ 8) = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot l))) 8).
Proof using Hlen. intros l. bits8. Qed.

Local Ltac len_bytes :=
  rewrite ?upd4_pending_buf;
  repeat first [ apply s6p_b0 | apply s6p_b1 | apply s6p_b2 | apply s6p_b3 | reflexivity | lia | f_equal ].

(* [comment removed for export] *)
Local Ltac tfin Hms HB1 :=
  lazymatch goal with
  | Hm : msteps _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwd2 HB1 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hm|]; clear Hm;
          split; [eapply BR_eqst; [exact HB|]; clear HB | ]
      end
  end.

(* [comment removed for export] *)
Lemma tail0_run : forall regs (regs0 : bvmap 5 word) m1 A1 P1 X Y,
  BR6p F mem0 S p PBL m1 (upd4 ds A1 P1 X Y) ->
  0 <= P1 -> P1 + 1 + 1 + 1 + 1 + len <= PBL -> len = 0 ->
  FRM regs0 m1 -> TREGS regs0 regs ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_stored_block + 0x118)) : word) m1 s6p_rom) (mkst R ra m' s6p_rom)
    /\ BR6p F mem0 S p PBL m' (tsb_tail ds A1 P1 buf len)
    /\ getr R 2 = zw sp /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r (1 :: 2 :: 8 :: 9 :: CLOB)%bv = false -> getr R r = getr regs r).
Proof using HLb Hbu Hfr32 Hlen Hret Hsrc.   (* 1.4 (unit-d): the tail writes bi_used at S + 5944 *)
  intros regs regs0 m1 A1 P1 X Y HB1 HP0 HP1 Hl0 (C24 & C16f & C8f) (P9 & P8 & P12 & P11 & P10 & P2).
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB1) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB1) as (C40 & C16 & _ & C5940 & Cpb). cbn [upd4 ds_pending set_bi_valid set_bi_buf set_pending set_pending_buf] in C40.
  cbn [upd4 ds_bi_valid set_bi_valid set_bi_buf set_pending set_pending_buf] in C5940.
  pose proof Hfr32 as (Hsp & HFf & Hmf & HfS & HfP). unfold dsl_SIZE in HfS. clear Hroom.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof Hret as Hret'. rewrite <- (zw_u ra) in Hret'. unfold ret_ok in Hret'.
  trun Hms HR Hfr tVBY tC [RVal (EVar 40); RVal (EVar 33); RVal (EVar 34); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] tPINS [true]
       [S; PB; P1; len; sp - 32; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); (Y mod 2 ^ 32)].
  all: try solve [ (unfold cell in C5940; eexists; split; [exact C5940 | rewrite bytes_le_to_Z_of_Z; reflexivity])
                 | exact (proj1 (Z.mod_pos_bound Y (2 ^ 32) ltac:(lia)))
                 | exact (proj2 (Z.mod_pos_bound Y (2 ^ 32) ltac:(lia))) ].
  lazymatch goal with
  | Hm : msteps _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwd2 HB1 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hm|]; clear Hm;
          split; [eapply BR_eqst; [exact HB|]; clear HB | ]
      end
  end.
  { unfold tsb_tail, tsb_lenA. replace (negb (len =? 0)) with false by (subst len; reflexivity).
    st_eq; [len_bytes | lia | reflexivity | reflexivity]. }
  symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9. symex_reg HR (1%bv : reg) as A1r.
  split; [rewrite A2; f_equal; lia|]. split; [exact A8|]. split; [exact A9|]. split; [exact A1r|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma t1_blk : forall regs (regs0 : bvmap 5 word) m1 A1 P1 X Y,
  BR6p F mem0 S p PBL m1 (upd4 ds A1 P1 X Y) ->
  0 <= P1 -> P1 + 1 + 1 + 1 + 1 + len <= PBL -> len <> 0 ->
  FRM regs0 m1 -> TREGS regs0 regs ->
  exists R m2,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_stored_block + 0x118)) : word) m1 s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) m2 s6p_rom)
    /\ BR6p F mem0 S p PBL m2 (upd4 ds (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1) 0 0)
    /\ FRM regs0 m2
    /\ getr R 10 = zw (PB + (P1 + 1 + 1 + 1 + 1)) /\ getr R 11 = getr regs0 11 /\ getr R 12 = zw len
    /\ getr R 1 = zw (addr! (AddrP.f__tr_stored_block + 0x1b8)) /\ getr R 2 = zw (sp - 32) /\ getr R 9 = zw S /\ getr R 8 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb Hbu Hfr32 Hlen.   (* 1.4 (unit-d): the tail writes bi_used at S + 5944 *)
  ltac2:(KReplay.run1z (kr_t_TrStored6p ()) [] "#6Lap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1>Q1=g003LS1?Q!sy&8!sg%@O1S1ApB1000S1Bg003nS1Cg005<S1DQ!s%$g005ZS1Eg006[S1Fg007bS1G!t^-1!s+1!s%2!sM/!u0&HO1S1IO1S1JO1!s$,S1K!s5/!s9%LQ!t:6!s/%KO1S1M!sW3NQ!tk9!sO4Op,1Fp,4mem0p,1Sp,1pp,3PBLf4g008@S1Pp,2dsf3f2f1f0O5O;g009RS1Qg009nS1Rf3O2S1SQ!s8$:LS1TQ!s%-f4!t[$3O1O2!s0Ap,3len!s-$PBLO2g00:iS1Ug00;BS1VQ1D!sI%Q1RO3O1g00;\S1Wf9f8!sT$=0S1Xg00=KS1YQ1Ff9Q1Tg00>MS1Zp,2sp!t;$!y<$[O2S1\!s6$JO1S1]O2S1^g00>jS1_Q!s%7g00?IS1`!vY%aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gg00?hS1hQ1<p,2raO2S1iO5Q1XQ!tj,Q!tP&!z{$jO2S1kQ1gQ!s\$g00@RS1lf:g00ASS1mQ15!sT$!{V$ng00B6S1oO3S1pO2O2O5!t$3nO2S1q!sx+Q1lf:Q!sn,1Q!|N%rO1S1sQ!sq%t!sq%!vn$BRS1uf;f<!s4$ChS1vQ!|^&vQ1B!s%$Xg00DBS1wQ!{~$EES1xp,2fxf?!t9$<!zI41!s/1!s;2r!z]/y!zn1!s='z!tz&{f=g00FFS1|O5Q!tF'1!tF@2!s/7!xp$}!t;7!tA'~!tA%20f0Q1|O5S21O3!x;$EQ1FQ1LQ1NQ!|]?0Q!|X&g00GQS22f<f;!{X&3!|>0;!|>KS23Q1RQ1RO5O;!tZ$Wf>f0O2!s2$VQ1=Q1l!v,&5!v,'4O1S2!s'$5!uI&6O2S27g00H]S28!|@%IaS29p,1pO1Q23O2O!ud'!s|71!s|&:O1!sy&;O2S2!z-$>Q2;O2!sc>IO1S2=!s^&>O2Q28!v4&1O3S2?!s_<3!t<+@!s\$!x^7!yo/!yb92AO1S2BO3S2C!vU?!#7\$2D!tA&E!tA&\O1S2FO3S2G!sd3t!uB&1S!u@%H!sG3p!uc4IQ16Q15O1S2JQ1Vg00JnS2Kg00KNS2Lf0g00LUS2MQ2JQ2@Q!s/&6!s/'>!s/&!wa0HO1!vH&!sD4!vF+!uT&N!sQ=1Q2NO1S2O!sG&g00M5S2PQ2JO1O3!s$-2g00MUS2QO3S2R!uh,3f!zq$SQ1lfAf1O2O3!#<e$i201rpB1120O2!s$5i212m2pB0121O2i221R!s3$2O2!sf%f0!#5N%;Q1^Q1gQ!#6f0<Q!#6S,Q1lf=Q!#6-1<Q!#5{1=Q!#5]+!so,=!so3>!so3=!so3>!so+Q1uf?f@O2Q!#6B6Q1wQ1F!#4p'CQ1{fAQ1|O5Q!#3n[Q22f@f?!#3i7?!#3iLT!#3i3B!#3i027!{p$TQ!#37+T!#372!~j%B!~j-!~7%!}&%!|J%!|/%2I!{0$!yN'!yE%E!yE/!y@=!y:'!y5:?!x-3@!x-3@!x-3A!x-0BfC!#6Z1D!~E3!sD3!~B3!sF2!#5G%Q1Tp,1S!#4p0!#:S32:!}\%U!#4i&VO1S2WO1S2X!s9'YO2S2ZO1S2[!t;5;O2Q1lfC!#796DQ26!#6E+1!s%E2O!t@%\!s,%]O!#6Z5^O1S2_O3!t50EO2Q2FO3!w|'!{wGGQ1{fE!{wfDfC!{w8C!{wM`!{w4F!{wD`!{w9F!wP$S2a!{zVI!{zYf0!wS,F!z|@G!z|BG!z|&[!s>5!uK$bQ!uN'!sA/!y{$!y%0G!y%7!s[-H!tVBH!tV:H!{W%2b!s>5!tS5H!tS3!zTGKQ1{fI!zTfHfG!zT8G!zTMc!zT4J!zTDc!zT9J!x/&d!zTVM!zTeJ!x^BK!x^:K!u,&eQ!u0'!sA/!xa5K!xa5!sY-L!t4:L!yl&e!s>5!t15L!t11!yjGOQ1{fM!yjfLfK!yj8K!yjMf!yj4N!yjDf!yj9N!wc&g!yjVQ!yjeN!x<:O!te&hQ!th'!sA/!x?5O!x?3!sW-P!y0&h!so2P!so7P!so/!y-GSQ1{fQ!y-fPfO!y-8O!y-Mi!y-4R!y-Di!y-9R!wG&j!y-VU!y-b2j!yt$!tP&k!w}2S!w}7S!w}1!sU-T!sU7T!sU,!xRGWQ1{fU!xRfTfS!xR8S!xRMl!xR4V!xRDl!xR9V!#ImZY!#P@$m!~ZaV!w`7W!w`,S2np,3HLbg00N5!w$%!vy/O4!uG$XQ1QQ1Rp,1SO2S2o!s5$Tp,1Sg00O7S2pO2S2qg00P?S2rQ2DQ1GQ2\O1S2sO2S2tO2O2S2u!st/!v[+O2S2v!sy%!s:+!#d5&S2wQ2tO2S2xO2S2y!#_Z$P\S2zQ1QQ2q!sl-!s7$w!ts%O2S2{!sS%Q6S2|p,1F!#K0324!#H{&}O2S2~Q1n!wp&!sV%2ZQ2D!s80!#Kr31Q2W!#Ij'30O2S31!sE$7O1S32O3!sr+!uO1!#<e%S33O2S34O2S35!|5G\Q1{fZ!|5fYfX!|58X!|5L36!|54[!|5C36!|59[!|5[^!#5^[2uQ35!s~$yQ34!wBG`Q1{f^!wBf]f\!wB8\!wBM7!wB4_!wBD7!wB9_!wB[b!wB]!w9%XQ2{Q3!#8mGdQ1{fb!wBfaf`!wB8`!wBM8!wB4c!wBD8!wB9c!wB[f!wB]{Q33g00R?!v\Ic!v\'fbfaf`f_O5S39f^O<!#6]$SDS3:!sq/fc!sh'Q39O8!sL%TOS3;Q1F!sC%Q39O4!s?%UYS3<Q39O1!s6%W0S3=!sO'p!sO-X9S3>!tu-fc!vU$g00Y@S3?!t#&2p!vk%3?fc!#6r3Q1=Q1U!vf$A!sl'0O1g00ZDS3@Q1@O1S3AO3O1S3B!sQ+fef1O1Q!s?%!#f5&31x!w=$3!w71!tJ$!v,1d!v,+!vg'c!vi%O5S3C!v?$Q!v:%!sP$Q3C!#<d$3<Q3C!v5$Q!v0%d!v0%!sE'!v'0d!um+d!u~3d!u~8!uV/f!uV4!uQ5!}[GiQ1{fg!}[fffe!}[8e!}[MD!}[4h!}[DD!}[9h!}[[k!}[\!yY2f!yY4efdfcfbO5!yV/g!#@'$!sI&f!sK%O5S3E!yh,E!yh/g!yh%E!yh7g!yW+g!yh3g!yhDi!yhH!u-'h!u-0g!u0%O5S3F!u-,F!u-/h!u-%F!u-7h!tu+h!u-3h!u-Dj!u-D!{nGmQ1{fk!{nfjfi!{n8i!{nMG!{n4l!{nDG!{n9l!{n[o!{n]!y6$j!y60ifhfgffO5!y3+!s@'j!sB%O5S3H!yE/k!yE%H!yE7k!y4+k!yE3k!yEDm!yEF!tp0k!tr%O5S3I!tp/l!tp%I!tp7l!t_+l!tp3l!tpDn!tpB!{5GqQ1{fo!{5fnfm!{58m!{5MJ!{54p!{5DJ!{59p!{5[s!{5]!xx,mflfkfjO5!xu/o!#82/n!sK%!{O+!y+0o!xs+o!y+3o!y+Dq!y+D!t`'p!t`0o!tb%!t`9!tO,p!t`3p!t`Dr!t`@!zdGuQ1{fs!zdfrfq!zd8q!zdMK!zd4t!zdDK!zd9t!zd[w!zd]!xh$r!xh0qfpfofn!xh9s!xW+s!xh3s!xhDu!xhB!t;3t!t&+t!t;3t!t;Dv!t;>!y{GyQ1{fw!y{fvfu!y{8u!y{ML!y{4x!y{DL!y{9x!y{[{!y{]!xC0v!x2+w!xC3w!xCDy!xC@!sk$x!s|3x!s|Dz!s|<!y?G}Q1{f{!y?fzfy!y?8y!y?MM!y?4|!y?DM!y?9|!y?Zp+01@!yB]?fz!x/3{!x/D}!x/>!si$|!siD~!si:!xpFp+01BQ1{!up$!xvf~f}!xv8}!xvMN!xv3p+01A!xyDN!xy8!sb$!x|^D!x|_~!x$C!wD$!x':g00Zf!wHH!uZ%!wK&!{%%~f}f|O5S3Of{O<!v2$YQ1F!v+&~Q1gg00[mS3PQ3OO1!$B&,!ss&!#mW%jO2S3QQ1!#SQ+!sQ42ZQ1ag00]HS3R!st931Q1cg00^bS3S!sI&g00`>S3T!sn,!x8'!xy&Q1_Q1`!vY'g00aAS3U!$ZH$bSS3V!so%2O7!wK'!tD0B!u]%Q3P!v8/A!v=+O5S3W!tz4BQ!ud@B!ud%Q3RQ!sc91Q1cQ3S!sD'!uU+B!uUBQ!uP$Q3V!s`%!uK+!}xJG!}x&!$<,ep+01Dp+01!$<37!s?$!~%MX!~%7!$<9C3X!~%<F!~%^!$<<]!xP'D!yk8C!xP$p!yu+O5!y14E!ynAE!yn,!s~-D!t'2O5S3Y!t%7!z4+Y!z41E!z4MY!z41!t--F!u1AF!u18E!u62O5S3Z!sb6!u1,Z!u11F!u1MZ!u1,!|=JK!|=&I!|=iHp+01G!|=;!$=wL3[!|=7!$=zC3[!|=<J!|=^M!|=eH!yQAI!yQ8!vl&+0!{&&O5S3\!sb6!yQ,\!yQ1I!yQM\!yQ/!t+-J!th8I!tm2O5S3]!th4J!th-]!th1J!thM]!th'!{9JO!{9&M!{9iLp+01K!{9;!$?FL3^!{97!$?IC3^!{9<N!{9^Q!{9eL!y08K!xL$p!y:+!#8P5M!y,,!s_-L!sd2O5S3_!yK1M!yKM_!yK,!tH-N!tH8M!tM2O5S3`!tH1N!tHM`!tH%!zkJS!zk&Q!zkiPp+01O!zk;!$A'L3a!zk7!$A-C3a!zk<R!zk^U!zkeP!xh8O!xJ$!xr,!zk&!xe+Q!xeL!s{-P!t$2!s{$2O7p,5Hfr32g00d2!xA%3mem!#S,$!t5&!#L4%!$wb$[O7!vg$!$<+$[!s<$O2S3bQ1Q!sI%2tO2S3cO2S3d!v_$!$:R%\Q1[O3S3eQ1XQ3?!t7%!s=,f!sR$!$<=&1\O2!sx'p!$<9&3g!sG'w!sG0!#:_+!sL$hO2S3iO2S3jO2S3k!{\JX!{\&V!{\iUp+01T!{\;T!{\Ml!{\7W!{\Dl!{\<W!{\^Z!#Sv\dQ3k!xi$eQ3j!wZJ\!wZ&Z!wZiY!xV$!wZ;!$?ZMm!wZ7!$?]Dm!wZ<[!wZ^!$?c\!wQ&XQ3fQ3i!wZJ`!wZ&^!wZi]!xV$!wZ;!$?rMn!wZ7!$?uDn!wZ<_!wZ^!$?{\!wQ&XQ3gQ3h!wZJd!wZ&b!wZia!xV$!wZ;!$@2Mo!wZ7!$@5Do!wZ<c!wZ^!$@;\!wQ$g00eDS3p!%2i$1!tk$Q!uV$iO2S3qg00fJS3rQ1iQ!$Q3'1;O1S3sO2S3tO2S3uO2Q3p!t_&e!$}s&nQ1og00ffS3v!s7%O2dO3S3wO2S3x!t;0hQ1<Q3xO2S3yO2Q3rQ3yQ3tO2!t$/f!t$'sQ1oQ!s{&s!s{&zO2S3{!s{6{O2S3|!s{&|!s{&g00gIS3}g00gjS3~g00i2S40!#?t%fg00j8S41p+01hg00k<S42Q1DQ2MQ1D!#?/$M!s6$!xM'!s?%!zt$!sJ&3len!sL&1\!s/'i!s/'!$xX%p+01g!$x}%!sA9t!sA,g00kYS43!{{%!wU&[O2S44O2S45Q2PQ1DO1O3S46!%%r/3O3g00l9S47!s0$m@S48g00nCS49O4S4:O3S4;g00oGS4<g010OS4=Q!%9g9!s%UgO1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VQ30Q1cQ!uG>!sO%WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O4S4`Q2MQ3~Q4<Q4VQ1jQ1gQ4=Q!sk%aO4S4b!sH02}!sH'!t0$cO4S4!yC$3~g011Wg012_S4e!st'G!$}D/2VO1S4f!$X^'4gO3S4hQ4eg013eS4iQ4aQ4cO2S4jQ1RQ32O3S4kO2S4l!t4+4mQ2Qg0165!tW$!u\$mg016gS4nQ1RO1O4S4oQ2PQ3~!y_%pO3S4qO3S4rO3S4sg017oS4tg018IS4u!$IP$4vQ4v!#51&?Q4vO1S4wg018iS4x!|e&gQ28Q3!u4$yQ1cO4g019iS4zQ4vf0O2S4{O!$_2$Dg01:KS4|f0O1Q!{X%cQ!{M%}O3O2i242bspB0124g01;HS4~Q1c!|$$O2S50g01<ES51Q1VQ4wQ!tR+fQ!tJ&Q!tE$Q50!#6x$VQ1DQ4|Q50O1S52Q45O3fEg01<`S53!sC$!}-/g01=>S54Q1ng01=[S55Q1cO1S56!#6o$!~$$VQ1Df0Q4}O3i251z!t~$5g01>;S57!s{$5O2Q52g01>U!u6,O6O4O4Q1!vs$!vv+!u=/!vi$1Tg01?eS58Q!#4Y$iQ!#4TJe!#4TSh!#4T<h!#4T/Q4}!#47,59!#472Q47O3Q48Q49O4S5:Q4VO2S5;Q30O2O1!wc&{!w[-!xs$58Q5:Q4_O2O3!#:f%4O2eQ!#7[+Q4:Q4`O4eQ3}!},$;Q4bQ4rg01@iS5<!sN+!#aW0!s/+fMQ!xX%!#QA+!x2&!sI,0O3!x3+B3S5=!#7&'5>Q3rQ1RQ2DO2S5?!#9|&[!#9q$1R!z}%5@!#=A'000S5A!$f/&!s\$Bg01B[S5Cg01C7S5D!t,%f1!tE$000i262Ha!tQ$6S5EQ5BQ5C!si&!t-%F!#>I,6S5GQ1oi277__sat33pB2127i28!s7&4!s7$8S5H!sn$DQ2Pg01C[S5IO1Q4uQ5IO1g01DGS5JQ!#z8$S5Kg01DeS5L!xT$g01ECS5Mg01EgS5N!s;'FRS5Og01G1S5PQ5Pg01GQS5Qg01H1S5R!~E%H\S5S!w0$3O2S5Tg01I?S5UQ5TO4g01IfS5VO7g01JFQ!t'&Q5QO2S5Wg01Jhf0f2Q57Q2Kg01KZS5XO2S5YQ1V!s9%L:f0f2O2Q5XO3dg01Lf!t=$Rf1O3O4S5Zi294__ff!v&$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!wL$<S5[!~J-!y7%1!s>$\f0!#Ts+1i2=7__arith!sm$=i2>;liafast_de!t9%>Q43!zW-rQ2DQ54Q1nQ55!#<3$5]O2O2S5^O2g01MES5_!sW,5^Q!x7$p-0!s%%Q!%V$&!s%,2MQ5Ig01MhS5`g01NTS5a!wQ%O=S5b!sM$eO2S5cQ!s?$Q!s:&cO2S5d!s:1bO2S5e!s:1aO2S5f!s4'`O2S5gO3S5hO3S5iO3S5jO3g01OfS5kO2S5l!tb%Q5lQ2P!z/$O3O3S5m!z>-PRS5n!t3$!s+%!zJ$!yG$of6!s5&5O2S5pO4f1!sL0!{|$qf2!s5&6O2S5rO4O4S5sQ!{%,Q0S5t!yw,OQ!zr$Q!zm$QTS5u!sB7Q5M!s=9!{C&R8S5v!tY$!{I%HO2S5wg01R[S5x!s9$!%<I4!$oa$U!%:U35yO2S5zO3S5{g01S>S5|g01SeS5}!t2,2NO2S5~Q!t,&[O2S60O3S61O4Q5VO7!u&@Q5~Q5|Q5w!sS&S62O7S63Q3@Q5PO1Q!vB<THS64!sB;lS65!sB7f8O6S66!taFg01UPS67!s7$!uQ$2DO2S68Q10Q2\O1O3S69!u++:O7S6;!u+BQ!u#9!t\B!vv%RO2S6<!vJ$T!tD+=!saB!xy%T!x|'4O2S6>O3S6?Q5|Q!u5-@O7S6A!u5Z!w1:9O6S6B!tpB{!tW2CO7!xiEV3S6D!vhV!u|%!%OM%2S6EQ5UQ6<!tK&O6S6F!uyC!w6G!s+;!tM%7O2S6GQ!}D,!t[&HO3Q!s'3EO3!v>$>!v>+I!to`!yW%6G!su+J!zpw!t4&E!t4+K!y9;:O6S6L!xa-!yx;!{OCTg01VWS6MQ!}h%68Q1<O3S6N!tS+OO7S6PO8!s$1Q5WQ5Z!#<w$!#<k$!#<b$!#<Z$i2?4__x!#D+$?i2@4__x!#Bo$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__p!#=V$Di2E4__p!sz%Ei2F4__p!sz%F!#<6?z!%&5$f4Q5yO2S6QQ1Zf5!#6p%RO2Q1Qf5f!~B$SO2S6TQ1Xf7Q1Qf6Q!%';%6U!#WU'f2!sX$Q1Tf2f5O2!#n0$6VO2Q1Xf:!sA&7!t:&W!sE&XO2!#?`%5Q1RO3g01W>S6Y!#E4%6Z!%+%%!s%-f7!#^$K6[f6O2f8O2S6\!tu&!s3$]Q1XQ6]f?O2S6^!s3%Q3rf8!#YU%!#Fa-!s+J12<!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q3r!#L0%4!w-$_Q2oQ3b!#po'!#rC%+01f!#LX&!#I?&6fBfyf}p+01`p!#aT&bp,4HlenOA!#C%$!#Br$O3O6O8!#NLEQ5;Q1j!#L3$g!#L3>a!#L3Ab!#L30dQ4qQ!#L-,2~Q1gp+01d!s'$fQ!#K~$!s3$!z\$V!#OL&!#Kv+!#DG$Q5[Q5\f0!sn$O1!u\/!#R>%dQ5^O2Q5_!s3'!#E$-!{m7!#CA$`!#D2/4>O2S6!s:11fO2S6a!s:'!#E3'!#E$'eQ5gO3O3S6bO3S6cO3O3Q5kO2S6d!t53!t&3gO2S6!#E^1dO2S6fQ!st%gO3S6h!sw+i!sw&!s/,d!u@:AO2S6j!s:1!{]$k!tY,!tz%!t'&!t$3!u&,!sl2@O2S6lQ6h!sa3!sX56l!t;-b!t;0!#GW+!#Sj0!#G`$Q!#Fa+!#:?;u!#<G[wQ6GO3S6mQ5|Q!#E6+!#Da$n!#;`C!tG\6>Q5zO3S6o!tG1!#FWE!#=Q'O7S6p!#<\C;!u;w!u,%!#H1'!sSBm!u,4q!#>c|!#In,r!tfH9!tf-s!#@K}!#BP+t!v{G!tf0u!tfD!#E=~5TQ!#Dz5S6v!#D}+!#D-+w!tyD=!#J3ZKQ6B!#C`-!#BY3!#B]D!#BU$!#BM$!#BE$!#B=$!#B5$!#B,$!#A}$!#AlEf2O2Q6RO2Q!#AU$x!sB&!#A~$6!#A~%y!#A~$6f4!#Ag$zQ1Xf8Q1Qf7!#A9%{O2!s|,6!#AV%|f7!#B,'7f5O2f6!sf%}!#@;%!sA%8f6!#BH%O2S6~!sB1!sq%70!sF'71!#BI%7Q1RO3Q!#BD'7!t8&Q6[f8O2f9O2S73!sp$!#Cc&:O2S74!%pu$XQ74Q3rf:!#Ac\!#Ao[f0Q6_!#AX&!$4z,!#Aa',3lenp+01ff5f6fBfu!#A\=B!#A\[2}!#A\Ec!#A\Ad!#A\0lQ4p!#f?%!#|f,p+01dO2S75!z=/p,1SQ4gO2S76!#}O$!#GM&!s^/eO2Q32O2Q3QO!#|2&5!#AF'Q!#ACD!#@s&6f!#@|,!#@s$77O3S78!#?v$79!sa<5e!#@^&!$:m$O2O3S7:!#@X&7;!s`&!s/,9!s/4;!#??3!#Aa&!#Bn4!ty0e!#?8,!t=%<!sq?77!#@#M!#`\+g01W[S7=Q1DO1f2Q!#`R0qf3Q5rO4S7>O4S7?!#@^}!#Ug$!&&3%2S7@Q5wO3S7A!#?MS7@!#9v'!#A=|5T!#A=$7B!tnT!#]J+7C!tqy!tc%!u~+!sSBA!tc0!t`E!#\]V6>!#\M27D!#>6}6E!#>66Q6>!#>3$!#BH+7E!udDK!#>3ZtQ66O7S7!#@o,!z,`xQ1D!#66%GO3S7H!uA$!sE$7@Q6EO3S7I!zFI!s[%I!sz&32O2S7J!v:&!t>11jO2S7KO3S7L!y8+!#@Fs!#@=@1f4O2S7MQ!#Zx+1!#{9$!sH+!#>n%NQ!#@C+!sI22!sI$f3!#@%'3f6O2S7Of!#~q%VQ1Df6!#?E2P!#Zc56!#ZcJf7!#Z`%7Q!#?r%7O2S7R!#@&+9O2S7Sf<O2S7T!t{,7!xV$!#A\$!sI$U!#;m'7U!#;]$!#\;$j!$%#$!#@Cvf0Q6_!#Zl%!#@,1!#@K/f5f6fu!#@49>!#X4/1TQ75Q1RO2g01X9S7VQ75O1O6!up+Q58Q4!$#|%7W!u|'!s<'!zJ$X!sg$!v-,X!v-'Q7W!v/+!#@>3l!#@>0!$04'p!$Df$!$v]$D!t7'mO2!s1'!$0h%2O3O1!s|4oO4eg01XZ!s~%O2O6!s$'g01Y;S7Y!sV/!$3X%`Q4sO3S7ZO4eQ!sH/!$:Q$Q!$:L~3wO!$:L:3z!sA$!$9t4!$+c/Q7ZO4g01ZB!uB$!v-'gQ5:!&=x$3~!v}$!s/%!$4l%Q!$6'&Q!$6V+`!$4W+!s$'S7[f0O4!v2,gQ5:Q7[!vF0g!$0>~!$0>'!vF<h!vF'!$0'A!u,$Q!$4r$1=!sc&jQ1tO2S7\!&0-9!sJ&pO2S7]!&CN07^!sO52EO2S7_!%np$7`!sG66O2S7aQ2_O3S7b!sG6>O2S7cQ2[O3S7dQ5CO2S7eO2S7fO2S7gO2p+01SQ51Q7^Q7gp+01O!s4$`Q7fp+01B!s4$bQ7ep+01C!s4$dQ5Cp!$fv$oO4!s$'!tM,!uw$Q!$5Q'j!x9Lf!x9Ti!$5Q<i!$5Q1!#eZ%44!#Gi$1!$5[$7h!xV@S7iQ4V!$J=2!x+$Q58Q7iQ4!$Sk37_!sD-=Q4ZO1S7j!sL4a!sL-nQ2^O1S7k!sL4c!sL-iQ4V!sR$Y!#Gk$!$Yi&5CO!$Jl'S7meQ7meg01[PS7nQ7i!xz&Mg01\XS7o!#J6$]8S7!zH$qg01^@S7rQ1DQ7pQ1sQ4VO4Q2MQ7qQ!s=,nQ4m!s=52DQ7j!s=65Q7k!s=6=Q7lO4Q2PQ7q!~z1sO3eQ7n!yJ~!yJ,!~]<i!~]'!y,B!tq%7sO3!~b$XQ2oQ3r!tv$!$,L2!s%~!s%g;!$/22!s$GS7t!sKE!s$?S7uO1S7vO2S7w!#ZX$1XQ2vQ3r!xQ,!sE%xO2S7y!sH&1QQ1Rp+01gO2S7zQ3r!s3$!sQ&{O2S7|!sQ0!#6`$2S7}!#u#+1GQ7tO1S7~O2S80O2S81!s[/Q1\O2S8!$>Z$\!t&%83O2S8!#5:$XQ3q!sB$!%\~$2Q7u!uJ$85O2S86O2S87!sv1!yx$7]O2S88O2S89Q3rQ88Q!sX%:O2S8;!sX7!tV$<O2S8=!sX$<!sX&>O2S8?!sX0!#55$e!#wT$8@O2S8A!sZ$@Q!u^%BO2S8C!#8Q$8DO2S8EO2S8FO2S8GO2S8HO2S8IO2S8JO2Q51Q2oQ7w!#tR5!#V~%!#Vn1!#Vc&1!$7s%2O2S8KO4S8L!#VVB!$%A<!$&'94O6S8MO7S8N!#hOd!#fT=!tL95O6S8OO7S8P!#fr+=!#MDQ!#fL%S8Q!#fO0!#JY&!zU$R!vd%S!#L,%2!#L,18T!sV$Sf!y'$UQ1S!#J0E!#c5%S8V!#c8$1!#`C'5y!$%R&8W!#J,%,1Sp!%46&c!#Il&7!#Il/!y6E!xo\8M!#XWF!$5i+8XO7S8Y!y%e!xG-!#Sp@TQ6M!#SQ%!#3,$Z!tZ+[!y#Y!x|2f!#R-&0!we/!~v$]Q8TQ8UQ3rf3!tL$!xkM!xh%2o!xTL!#Fj$7yQ8J!~x$vQ7x!$%,%8QQ!ya'2x!$+92|!yOI!#o:;!$E?+!#|]E!$AACQ!$?][6BQ6@O7S8^!sg[LQ6CO7S8_!#4_e!$:xC!$:K[!#5K<;O6S8`!#au,!{G'O!#u8tB012Fi2G4__p!$9'$G!y>B6TQ6UQ1Xf9Q6VO2S8aQ1Xf;Q6XO2S8bQ6ZQ6\Q!$5s'@O2!$5j$!|E<!#YZg!|{%!s+$F!s+$G!}/'Q2v!$5c8i!|P39fE!|T%!}T&!$3a&e!#s08!}^%|Q8I!s/$zQ7{!s^$!#piM!$/8+k!#nG25cQ5i!#G7'!$/~7!#oe-jO3S8c!#oG&8!$1~&8!$3:4!$0\3!#pC/iO3S8e!tD?!sf+!tV-!sX7!tIA8cO!$2NMe!v&+!$2Nj!$1OD!$/~E!$+7V0Q5|Q5~!#:Z'fQ6:O7S8g!t<D!$/WD!$-9D!$+se!$'dE!#5G<6!#5+?!#ix|6xQ6z!#Cx&[f7O2S8hQ6{O2S8iQ6}Q6~Q71Q72Q73Q1XQ7Sf>!#4g$9!#4gZ!#4mO!#gI+!$$]?if8f9fEfx!#4V4!#4Q%@!#4Q481Q8HQ51Q7}Q80!#4L/!#J}3K!#J^s3O6S8j!$1%-=!xUH!x7+XQ8Rf1!#ht%!s0$!v{4!v]'!#B@$!v#%3!#A77!ukp8j!#F1F!$Oa+0Q1:O1O3S8k!#xq5!#F{K~O2!se'!vgQf1Q3rf0Q44O2!{C%1!st$!vn87}!vn>!yo&4Q8G!s/$2Q83!#Kd~!#6QF!#|e&Q!#Qd$l!#5@d!#KaJ!$>s%}!wp'0O3S8m!wj+O!#Kad!#4e%0O2!#Q\$n!#KV%!#Wh%Zf3!$8w$8o!#KaT3c!xW'2spfE!#Q5~!#Q5\5T!$@^28p!xO~!xO28mQ6MQ!#Q#'O!#P|kf!$<E'8q!#Pq'Q8o!#PrW3b!x7J!}t&7Q8FQ51Q3qQ86!#Pp43!%~}%Q1if7!y+~!y+A6O!$/mE!#Vcw85!#6f,!x_WS8r!xb53rf0!%79&!#VR,85!x^OS8s!wj&q!wjH!x_&;Q8E!s/$9Q8:!x_6r!#kf/l!#l%%S8t!u#$!t8'!sI0!#rp$S8uf6!y9CQ8rQ!u-'!#4f$8!s|,!sgA!u6&?Q8D!s/$=Q8>!u6Gz!tk%v!u6>!}4&wf5!u6Vv!u6,!sg@!u6&CQ5C!s/$AQ8Bg01^`Q!#g_'!#gr$xg01_;p!#h+%Q1oQ5C!|]4!#f|%!|b,!#::A6MQ!#?W'!{&;Q5@f0!u%%i2H7!$}#%!s7$HO3S8yO3g01_b!u2$xQ8yO3O4!#z1/!#z9/!#e0%g01`=S8z!#so%k!#soKg!#soG88!s/'<!s/'@!#ye,8{!#P-4!#ye-8|Q4UO2S8}!%,r$8}Q7v!}O$!#l[-8zQ8|Q4WO2S8~!sO&~!sO>XO2S90!sO%90!sO>YO2S91!sO&!#Bg$!sO9ZO2S9!#C7$Q92!sx>[O2S93!sO&!#3Z$!sO9\O2S94!sO&4!sO>]O2S95!sO&5!sO>^O2S96!sO&6!uC'!#{s-!s$'S97eQ97eg01aAS98Q8|Q2MQ7og01bJS99Q1DO2S9:Q7rQ!s4$Q4UQ7vO4S9;Q2MQ!s@0W!s@&<!s@4X!s@&=!s@4YQ7~O4S9>!s@4Z!sZ&?!s@4[Q85O4S9@!s@4\!s@&A!s@4]!s@&B!s@4^!tP&!~:$9:O1S9D!zj3O3S9EO2eQ98!|Mz!#5`-j!#}><j!#}>&!|^BQ9EO2!#4a$eQ5Ceg01biS9F!u4&l!u4Lh!u4Tk!$,p<k!$,p6f!$,p29G!uQBD!wP$!uB~!uB-!wP<k!wP'!t}GQ51g01d2S9H!$7U%k!u4&m!u4Li!u4H8u!s/'w!s/&!w+%g!w+4I!u,@S9JQ7rg01e:S9KQ2KQ4hQ2QO4S9LO4S9MQ1XQ!uD-!sU$Q!sP&k!sP&NO4S9O!sP?eQ4VQ2Y!$+k&1Q!'H,'9PO3S9QQ5XO4S9RO4S9S!spD30!$,]/!%Jz,9TO3S9U!su&VO4S9W!suD9TQ4gO3S9X!s^&YO4S9Z!uGE!&<T$}O1S9[O3S9\!sf&]O4S9^!sfBjQ1R!$GS'3S9_!sc&`O4S9a!scE!s`%Q2DO3S9b!sc&cO4S9d!scD!%X[%!'WM'9eO3S9f!sk&gO4S9h!skD9e!%Nh$9i!s^&jO4S9k!$&a$9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9s!$&f$!#:s$3Q!#\]$76Q3tO2S9t!#LTg!$%xf!#W:P!$P8+!#Qid8S!#Vs0Tf3!$I[%!#Q_R!$%%2Cp!#ps-7S9u!#HL4!wAc!$$8~!$$81!$Ue$!%1Z+9v!wDg]!wD-Tf3!$NO$!z\%w!wGS!$#t2!wG4x!#L+1!#Cu'!$Oh$9J!$O~$9y!xp&!td%Q9y!te/zO2eg01f@S9{!sY$hO2eQ2Kp-0g01gES9|!}z&9LO3g01gbS9}!~C-g01hfS9~!sL-S:0O4Q!sv%:0O2n010!s#$20101eQ9MeQ51Q9OQ9s!$i|8iO2S:!%QJ$XQ8R!u0&!sK2jO2S:!$il&!$n]%!$il$!#3%&:1O2S:3!se&:1!sR,S:4!$&NG!$ia5!%&x':5!sE&!s/Y!#vI+k!#wS3!$ia'!%,H-fO3O3S:!$P~%!#vb?S:7!$i46Q5o!$i&56Q!%JB%:8!$i#v!%Cw%!$fq'7CO7S:9!~ID!$-;D!#\~9f!$b#$::!sgC!$b>W{!$hb0:;!utG!$dp'O7S:<!uOZ6=Q6BO7S:!$|F[rQ6LO7S:>!sgD!$i&VG!$i&2:?!wHD!w1@!$i&?7@!%$'$:!s-'A!s-&B!s-&CQ6GO!%FB1:!$jd`!#=F%!$m?&S:E!wP[JQ8`O7S:F!#>gN!$h:'7@O3S:!%&i':HO!#}:3!$3Dr!s+$GS:I!#6/B!$ej&0f3!%%k&1Qf5f0O2S:JO2S:K!sK,5!$<s$!$hT+5O2O2S:LQ1XQ8hf8O2S:M!%&L&W!$h]&7Of7!sO%N!#;<'f4O2S:Of;O2S:PQ!#~]$=O2S:Q!$Ct%8!$Ct1:!#9N,!$h{'8!$h{K9O2f:O2S:SQ7S!tU,!tN$TfBO2S:!#Be,:!s?%VO2S:W!#>I7!s+M!$$=I!#?3$!s+$!$6+%S:X!#Cc&Q2xQ3c!$6/2!#?W$+01!'$B+f:f;fGfzf~!#?k,+01fp+01g!#?u&DS:Y!#?u-S:Z!#<NP8e!#<C%[!#;n&[!#:{-S:\!#:o'!#:ED!$@Gf!$@$D!$?aD!#5WD!#4?D!#3%J!~{%:GQ7JO3S:]!#F]0:^!~{~!~{&!xYB!$?9$8aQ8bQ7PQ7QQ6^!}7+f7!~J%_!#C%+!{y~!{y-!$?#@!{v7;fG!{r5!{m&AS:`!#Hd2TQ:1!%_&$:aQ7VQ:1O1S:bO6!#I#6jO2S:c!sU&dO2S:e!#F<&c!#F<-fO2e!#H0%4k!#I$'Q!#H{+NO3Q!#Hv/Q!#Hq+NO3S:g!#Hq+g!#Hq5O!#Hq$SQ9rQ5!&,@,2Z!#Jg&p,1SQ9P!#HK'!sJ&2Y!s;$S:hQ!%nT&iCS:i!tY+2[Q1aO4Q5XO3S:jO2!$B%2!#z8k6=Q8XO7S:k!~mD!$W{]8MO7S:!$-H+!$/DW<!%#252YO2S:mO3S:n!}~+o!#AjG!si'!wP%p!#A=%!~l'!#VhU!$-e-8RQ8\O2S:qQ!$Y#'4O2S:r!{8/f3!u7&sO2S:t!#>/%3!yH/!~$F!$8C0!#Rg66S:!#W011Q:hQ:j!#w?f:mQ5|Q:p!#w?B:h!#w?&!s+$Hg01jCS:v!{[,ZQ1a!#]6~!#]6Z:oO!#XFWS:w!#\g8:t!xEG!#7/$S:xQ!#\6~!#\6~!#\6%!#<e%nQ68O3S:y!|w1!vyZz!#\D=Q:sQ2D!#;j>!w1:{Q!#[x0!|-%g01kRS:|g01l=S:}!%BZ&Q1a!#87%!#g]+2S:~g01lWS;0!#u|%:}Q55Q1Qg01m<S;!&W0'!s]+!&1q$!#G\'S;2Q1aQ2D!s?&!s|$;3O<!$%wa!#`\$8!}^D~!}^'S;4O!&+?$HQ1=!#:Z&Z!#r%$f0O2S;!#|A%;5Q1TQ2Z!u_$aO1S;6O2S;7O2O2faf1g01m^S;8!sj3!ud$9O2S;:!sm$9Q;7O2S;;!#;q$!s<+!t'%2D!#|h%;<g01nES;=Q;:Q;;!sO31Df0!y>$3Q2DO1S;>O2S;?O2g01nnS;@Q;:O1Q;!yT'3r!sY/!s4$Q1DQ;@Q3rf1f0O2O1i2I1y!sH$I!sN%S;A!u#$9!wm&!u>%BQ;7Q;?g01oLS;CQ!#Cj41T!t;/!s1:T!sS&!t%$g020!&8O$!s1$UQ1T!td&4O2i2J1m!s]$Ji2K1n!s1$KS;D!vP$Z!yZ'ZO2Q;6Q;>g0219S;E!z[&!t5&5!x$$!tZ89!uW'55f0O!&Ij&3S;F!zd&;3O<OBO<O6f0O4Q;<Q!&4u$2sO2S;GQ!&4j'2sO!&4j&2!}O2S;H!&4&%!&4R$2s!&4R+!t>$6S;I!&4L/!sh0!sF$JQ5>Q5AQ5EQ5G!tR&3!tR$K!tR,3!tR,!~{3S;L!tR03!tR6M!tR03!tR4Ng021^p+02!$J|$S;O!sR%!s9$O2Q5F!sb&43p+022!$KJ%!tV1P!#J</!$Ne3!#c32!~e&O4f!~q+O4S;Q!$K&v:nQ!%I>M@Q6MQ:y!#B2'!#Osd!#[s=OO7S;R!#E:_!$H+$!#]S+;S!uWG7B!#Dc/S;T!#PKS!$ZL1!#DQ$Tf0!#DN$;Uf!$5v$f1Q1TQ;U!#5a'!#ZU%3!#ZU1;VQ1XQ:Of5O2S;W!sw%f3f!$5A$f4!#E=$5yO!%C13S;X!#;k9@!#EC3!#7k%:O2S;Yp,1Sf8p+01!$S0'7S;!ux%=i2L9__sat594!%sl$Li2M!s9+2!s9$Mi2N!s9+!$Sl$Ni2O!s9+!#:%$Oi2P!s9+5!s9$Pi2Q!s9+6!s9$Qi2R!s9+!$?i$Ri2S3Hx!#:z$SO2i2T2Hx!wD$T!#5%$O8!$=N2Q!#rj$!wK%[!#r}-!#O;1!#O0&Q!#O'-8Q;[O1g022OS;\Q1ZQ9P!sr$O1!#OB%O2O2e!#Q:2QO4!#Qb4R!#Qb=RO3S;]!#Qb';]!#Qb5S!#Qb$WQ9q!#Qb/31!#Qb0TO2S;^!#Qe030!s>&_!u[5!&Ll&5XO3S;`!#Q`f!#QAf!#Pzv30O2S;aO3S;b!#3#'c!#PzP!ve$dO3S;e!#P}k!#Pr$!#Ph3!t}%fO2S;gQ!#Ph'!tO$h!#PkMQ!#PI4;_Q;`!#PIf;aQ5|Q;d!#EiB;_!#PI0Q!#PD,!&xl$!#PD~!#PDY;c!#LIY;i!#PD8;g!wvG!#L9%;j!#PD~!#PD~!#PD0;b!#f'$;k!#PDf;l!#PD>;f!#e0A!w1:m!#PD7Q:|Q!#P:-c!#P:032O2S;nQ!#P53Q!#P05;2Q1cQ32!#HX%!sb%o!#Oxh7J!}5Dn!}5'!#Ou&S;p!#Ox+31Q!#On031Q56O2S;q!#Of&Q!#Oa'31!#M?%r!#OW&qO2S;s!#OW%r!#O-+3!vB%!#OW$tQ;=Q;rQ;s!sJ3!#Nw-2O1S;uO2S;vO2Q;@Q;r!#OM?!#O$';BQ;qQ;vQ!#Np^;D!u&$!#T~&31O2Q56Q;uQ!#N+M;F!xX&;oO<S;w!#Mo-tQ;GQ;HQ;IQ!#L[1;KQ;LQ;MQ;NQ;OQ!#J_A!#J8x;b!#J8S;!$r]5!#Gcn!#;I$x!#Gc0x!ym+Q!#FjBQ!#F>&!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!#S'%!#E-B!tn%y!#E-/TO2S;z!#B_,!#BT628Q;yO1Q!#E+%T!&cr%!#E+>U!#E+6V!#E+=VO3S;{!#E++{!#E+5W!#E+$ZQ9p!#E+/;^O2Q9t!#Dp'!$IC$2S;|!uB9^O1S;}!#Dx-~!#Dx~!#Dx~!#Dx7;e!#D_&<0Q9v!#Ctp;hO2S<1Q9w!#CX\|Q;~!#CXgd!~c$G!#9IC|!#CX<;^!#CX~!#CX]<0!#?]Y<2!#CX8<1!#?MM<3!#CX~!#CX~!#CX1e!#CX$<4!#CXf<5!#CX?h!#CXW<6!#CX2!#@~-;^!#@~1;^!#@~$<7!#@~4;^!#@~$<8!#@D%<7O2S<9!#5q$!s<+!sl%!#@~'<:Q;=Q<8Q<9!sJ3;uO2S<;!#@n$<8!#@nK<7Q<;!#@nb;^!uc$!#if$^!#@n+!#@5-<:!#@5~!#@5de!#@5S<4!#@5~!#YS%<<!#@5/<<!#@5~!#@5J;zO2Q9z!#?o%!#=S9z!#?o'4g!uB$!#?o@X!#?o6Y!#?o=YO3S<=!#?o'<=!#?o5Z!#?o$^Q9o!$0Y0~!#]u0[!$0Y3}!s;$S<>!uS82~O1S<?!&?@$5XO3S<@!#]z~!#]z~!#]zF2}O2S<AO3S<!#iK&S<C!#]zP!vm$D!$/vm!#]w9!tz%EO2S<!#pc$Tf3!xP/!#ABY<>Q<@!#ABf<AQ5|Q<D!#ABB<>!#AB<!'py$!#AB~!#ABZC!#=GZG!#AB9F!#=7NH!#AB~!#AB~!#AB0<B!&:2&nO2S<IO3S<J!#AMgK!#AM><E!t?$!#AMSL!#^#Gg!#^#0!uQ%M!#^#LgQ1n!$/:&!sb$N!#^#h<I!}@DM!#^#2!$-v,~!#C|12~Q5]O2S<O!#C|42~!#C|%P!#C|&OO2S<Q!#C|%P!#CX+!+t8$!#C|%RQ;=Q<PQ<Q!sJ4!#Bh,nO1S<SO2S<T!#D4%P!#D4LOQ<T!#D4b2~!us$!$,/$~O2Q5]Q<S!#]|R!xU$<N!$+j/<R!#Dj~!#Djc<B!#DjTJ!#Dj~0!#;K%!#~^0<U!yj+!#]y~!#]yG!tn%V!#]y/!#Bc0!#BX9<V!#]v+[!&[#%!#E,>\!#E,6]!#E,=]O3S<W!#E,+W!#E,5^!#E,$aQ9n!$pS%!$p@'!$pC-:!&{+-<X!#E80!%#7,2S<Y!uc3lQ28f0!ub+!#64'RO2O1S<Z!uj-!w1$!$q1$XQ!$q%-!t--[!vx/Y!vx8:1!'o4+!#FT'\!#FT4!s%/!$p]2aQ6b!$qZ&<]!sE4e!$qy,<^!sE&!s/+!sN,`Q6g!sN+_!sN'_!sW3!s/,!t94!&uS%BO2S<!$rK,!&u+$!%j4-!ss6_!ss3!sh,j!tg$!sh:!sV8!uH+!$sC/S<a!sd'a!#4S&!$sO2!s$3S<b!#4v'!$_nD!$rDf!%jRD!$p_E!'8m[r!%y\$<c!tSD!$`yf!$me]66O7S<d!sg+!sP::H!#D%F:G!$pR$<!$+70S<f!&W32!#D1Q!%l?Q:KQ:LQ8iQ!$lV$:!$?V$Tf4f7O!&o2'<gQ1XQ7S!sB&9!&'^+O2S<hQ:RQ!$ki':Tf?O2S<i!s3$W!#4T&V!#4T-j!#Na>!s+M!#:p6!&UMA!$kMdAS<k!#;y,!#PB$YQ<\!%Pti5|Q6H!#F$CY!#PB<:!#G}+!$m8I!$lg~!$lg~!$lgn<f!|~tB!$x%3<l!wPB!$l/=:_!|P/m!#N{<!|<b!s+$!$u%0<nQ!$k:0!#O_8!&sX&!#Od/!u%,o!#OiL!s94!$Wci!|fEo!#Oh2S<!#li,:2!#Ok1:2!u?$!up&1S<q!#HF$f]!#Ou-!%5k1kO2S<r!#P0%s!#ON+<rQ<qO2S<tO2S<u!#CK%!sG1!vn-v!#6|$wQ;=Q<sQ<u!sR4!#N:,!s]&1S<xO2S<y!#PH%s!#PHLtQ<y!#PHb<rQ<r!#PH%<rO2Q<qQ<x!#PHR!y46S<z!#PU-w!#PUY!s%/!#FR4!#Fq,{!#FI5!#Fq,|!#C{&!s/+{!s/4!sJ~!#E@L}!|]+!$Ul/!']E,7O2f7!$Uy,!%::'7>O4S<~!#Snv!#gx+wO3S=0!#S|S!sg%=0!#BA$=1!#T24!t|:!&t}_6EO3S=2Q!%zb+!&~@$8O2S=3!%zm$=4!u=H=!&tg$T!u/~!u/+~!&~5$=5Q5|Q!tnQ~!tn~DQ!t`%!&#v+!sSA2!t`R!&}D~Q5w!&}D?!'XK'!#B%Cr!#KuZt!'<N1!sM9!$]7H=!%wf'!#Ka1S=6!#A``i2U4__x7!s4$U!s+$D!#78;!#^5+f4O2S=7!#^4/=!'VG,S=8O2O!&|<-!%:5$Zf7!&'f$=9O2Q1Qf7!&|B/6WQ1Zf8!sI$!sF%8!%:c$!sF&70!&|[/5!&{Q$O2Q!'<a'!%:E-9!t^,!s0Af8!&|F$Q74Q1XQ74f>!#\+&!&{s$!&;E$1Tf8f:O2!#MOPS=:!#D0QU!#D6$!#ML1+024!$~b&3PBLQ;Y!#MO+8fCfDp!+c5&np+01op+020!#MK&@S=;!#Do,!#bFb:aQ!%1T'XQ!%16-!xq-<!#^IEdO1Q!#_J/!#b63_!#b66`!#b6=`O3S=!$$=+=!$$=6a!#b6$dQ9m!$$=/<!$aZ+:!$x]%=>!$a]-~!#dZ8[!#``4=?!#``@!#\S~!#\S~!#\SA!#\4~!#\4N!#[mD!#U^E<!$C}'=@!#\BJ8O3S=AQ!$&Z6!#R?s!#\?C<gQ!#[d-!#[Z$!{Q&jO2S=B!#[e+!{T%C!#[`~!#[`3Q!#Zi4:~Q=?!#R>%;!#xT&!#YT,<[!#KG'!#YQG7!|u~!|u7!%YID!|uE!%WdD!%WED!|u~!|u-!#Z_,=@!{LzB!#Ze3=D!xdC!{j$:MQ:NQ:PQ:Q!{j,:UQ=B!{D~!{D-!s+$!#Zh0=EQ!%Ok0!#aV~!#aV~!#aV~!#aV7!#6}E<e!#I\$!$164!zL~GS=F!#b3\<!,SV-!#b0~!#b01=G!#b02!#_M-<X!#_M1<XQ!#_@8<v!#_,$=H!#^8,v!#_,$=IO2S=J!#Ap$!sG2!uk+O2O2S=KQ;=Q=HQ=J!sO3<xO2S=L!#^m$=H!#^mK=IQ=L!#^mcvQ<v!#^m&v!#^m'!#^&/=K!#^&e!#[N,!#Zpx=1!#ZbZ1!|b$!#U+4!#Q0b!s+$!#Q$H=8!#Pw08!yU1Q!#MxZQ!#M&o!$0J-=<!#Jf+c!#B8%M!#JfD=<!$,^'2!%D?,!$0G@b!#M76c!#M7=cO3S=N!#M7+N!#M75d!#M7$hQ9l!#M7/=>!#M7-9eO2S=O!$NP1D!s>&P!uZ9>!#MB5Q!#MB~!#MB~!#MB~!#MB~!#MBt=A!#MB'R!#MBI!$P~%!yC$SO3S=T!#MM~!#MMh=CO2S=!%Pv'V!u5&V!#MM~!#MMF=PQ=Q!$%8g8!x<$S!#8x'!#wP9=P!$%8<=>!#Nb~!#Nb~!#Nb~!#Nb~!#NbJR!|azB!#G<4W!#Nb`U!|Y~!|Y-!s+$!#GB1X!#Nb~!#Nb~!#Nb~!#Nbi=A!#Nb~!#Nb<Y!#Nb\!$1r$!#CK$Z!#Nm~!#Nm=[!#Nm>!$/-$!to%\!#Nx1=\Q!$/:;<r!s[&]!#O'%^!#N9+=]!#O'%_O2S=`!#O'%!sG1!#O'1aQ;=Q=^Q=`!sO3!#O'$b!#O'%^!#O'L_Q=b!#O'b=]Q=]!#O'%=]!#O'9a!#O'~!#O'j!$&4+8O3S=c!#O9Zc!#O9~!#O9H!#x~$!z<%d!#OD0d!#OD~!#ODhM!#OD-!#D/$e!#Ls,!#Lh:M!$X`+e!%Z`$!#O??f!#O?6g!#O?=gO3S=f!#O?+f!#O?5h!#O?$k!&q8%!uJ,OO2Q:4!#O+'!&VF$2S=g!uB9O!#O+5h!#O+~!#O+~!#O+~!#O+~!#O+u!&HC'=iQ:^!#NA~!#NA\VO2S=j!#NA+!&QT/1!#DWR!#=8U!#N>6gQ=h!#N>f=SQ!%NSG=g!#N>=O!#N>~!#N>~!#N>~!#N>~!#N>Ji!|^zB!#Fp4k!#N>`j!|Y~!|Y-!s+$!#Fk1l!#N>~!#N>~!#N>~!#N>jT!#N>~!#N><m!#N>b!#BE$n!#N>~!#N>=o!#N>D!to%p!#N>2p!#N>?!s[%q!#N>%!%]p,=q!#N>%sO2S=!%SP%!sG2!#N>1uQ;=Q=rQ=t!sO3!#N>$!%^R%=!%^RL=sQ=!%^Rc=qQ=q!#N>&q!#N>9u!#N>~!#N>s!#h|$w!#N>Zw!#N>~!#N>N!z<%!%^^0=x!#N>~!#N>heO2Q:f!{z&!#Kg9e!#N''3!}R%!#N'@i!#N'6j!#N'=jO3S=y!#N'+y!#N'5ke!'=p7O4g022oS=z!t%/2MQ7o!t+%O2S={Q9LQ2MQ={Q9N!s/'R!s/'V!s/'Y!s/']!s/'`!s/'c!s/'g!s/'jQ2PQ={!$\G8S=|O4eQ!tc-!'/Lyt!s/'vQ!'//AQ=|!vJ$48p,2fxQ1Fg025DS=!$i'$!s%y4^O1S=~O1!s$[S>0Q2MQ2KQ2QQ2PQ2KO1O3S>!vH%?Q7pO1Q4zQ7pQ4_!'4N%!s<1a!s<8c!'2b%!s<%!x3'S>2Q7sQ9EQ=|p+01n!woFj!woH!'60-m!'6K<m!'6K&!sA%!'4a$h!'4a1!s$3S>3Q47!xV%Q1z!,e0%lQ1|g026WQ4nQ1~O1S>!+<<$pQ4=!#L>$!s4&nQ2A!s4+7j!sK-b!sK,=Q1c!s40d!s40e!s40f!s4,m!s/'V!s/'iQ4jQ4n!%sh$>5!uc%!s_%4@!s_6a!s_-cQ>5O2S>6!s:04nQ2DO1O2S>7!ss-E!tb/4F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40TO1Q2P!zq%3!s$aS>8Q2Mg027`S>9g028fS>:!'4d%1!#RO$g029lS>;g02;4Q4mQ7kO2S><!%;X$!yd$>9Q>:!,^@+>6!s=0!'6F$!#SD%><!sY8!x1+9eO1!s}2!'7k+!sk+;Q4m!tN>7!sf3R!sa+!+ES&!tN;!#=@&1S>=!t,49TQ1cQ4ig02<<Q9e!s]$_Q4ng02=DS>>!sb&!}s$!sf6!,c'%!,_n&!tV1YQ1a!sB/PQ>9!xP;S>?Q=~Q!'I3$!'KB'!'K1'!'Jx'!'Jg'!'JV'!'JE'!'J4'!'I{'9CQ!'J+11`Q85!tv%!s=0!vj&!sB8a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=84>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=%!'R/6!s$c!t:$!'J4$!s/%k!s/&9Q!s/'U!s/'X!s/'\!s/'_!s/'b!s/'f!s/'iQ2PQ9K!'5C5>@!tG'!#Fc$9KO2S>A!uf$K!t[&4kO!#3P$AO1O3Q>@!sU&!s%&pQ1DO2S>BQ99O2S>CQ7pO2S>DQ7rQ!s4$!s/$BQ99Q7r!sV%!#62$O4!+~Y%c!w-%!sYD1j!sY+a!sYJ30O4!,gR%_!u=&!#A0+9S>EQ7[Q57Q7og02=bS>FQ4u!+ac$2S>G!s{$!s9+Q!sU$O4S>HO2Q1VQ>Gg02>kQ1FQ=}Q>0Q5XQ>1Q>2g02?lQ1z!#D2$g02A8S>IQ1DQ>3O2Q=|O5Q!+bs&8Q>HO3dQ5Yg02AXS>JQ16f0O1Q16f1O!#rl$VQ16f2O1f1f0!,&#'1hf3!,J0$h!/z>$O3S>K!#O~$!sI,2!+#D$hf2f!,o++6f3O1!sA$!,~S%S>LQ>K!sB&4O1!t$$!sB&g02B6!05W%3f0n20!#Mi&12!s-%0i2V2b!#P0$Vi2W2b!,MN$W!s+$KS>MQ!uM4>LpB112V!s+$W!s+$KS>Nf0Q1<Q1{Q28Q1zO1S>O!%\e&z!w<%!#Fh+{!uO$Q1<Q>OO2O3dO4i2X1HpB212Xf4!07]'L!-+{,Xg02BZS>P!#M`%o!#M`KkQ!#HoRn!#Ho<n!#Ho6i!#HoA!'VO0>Qg02C_Q>EO1S>R!y0%XQ2J!#T&%!0&R$2Dcg02EkQ7sg02G3O2Q>!+o>$2QO3S>!+O9$=Q1l!yA%S>T!tq%21f!-+d3!v]%H6S>U!#QG%mQ>QQ>EO4!-0i4o!#J_%m!-0i$!-qP&0!+a~%!u5$I:!u5&VO2O1g02J<S>WQ>Q!s_$g02KC!sG&XO3!sn$!/T$&!yq$!{d$!xI,Q!xD'20!xDLl!xDTo!'_v<o!'_v6j!xDQYQ!x:0!wg+!w^+2!w^8Q!wY+nQ>Y!wY920!wY&n!wY:YQ!wO%Q>WQ>Y!ss&!w@9!-6^H22!t@%2!09/%>Z!-6aco!te$!wv%O!-6a3n!$~T@!$zi,>!-]'621!-6aB>!-]';21!-6a\24!}2%\!-6dW!{c22!{cLn!{cS21!{c<21!{c7l!{cQ]!{c=!v:3!{Z/20Q>]!{Z/>Z!{C5]!{C/]!s\&!{C3!vg03!vgLo!vgT2!vg=2!vg7m!vgQ^Q>Rf1!vg5!z/+5!#3L@21Q>^!#3L93!~2&1!#3L01!w/'^!w//^!ss&!w/1!#3DI6!t8&4!#3D%_!#3Db2!&qW$!#3D922!#3DL`!#3D65!#3DC`!#3D;5!#3D]8!#3D$a!#3DW!{U+5!{UK21!{UT4!{U=4!{U7o!{UOQ>Rf3!{R51l!,6]$Q!v73!{O04!ut&6!utL2!utT5!ut=5!ut6!&y^%!~KLb!#5Q/_!}H+4!}H'b!}H/b!ul%!}H4!v[4!%=a$!tu%9!#35A5!vd&7!vdL3!vdT6!vd=6!vd71!vdQc!#5E97!#43%5!#5E05!v{'c!v{/c!sP%!v{0!#5CI:!t6&8!#5C%d!#5Cc7!v9$!#5C:!,>]KS>e!#5C69!#5CCe!#5C;9!#5C]<!zI5!#5@I!{F29!{F-;!{FB!+,}%2:!{FL6!{FT9!{F=9!{F74!{FQf!#3+/d!{/+8!{/'f!{//f!ul%!{/2!v0-9!v0&;!v0L7!v0T:!v0=:!v075!v0Qg!~P:;!}@&9!~P19!vG'g!vG/g!sP%!vG-!~NJ>!t4&<!~N&h!~Nd;!v7$!~N;:!~NMi!~N7=!~NDi!~N<=!~N^!/EN\!zj+;!zj&=!zjL9!zjT<!zj=<!zj77!#@pP!}q-h!zP+<Q!,@,,2>!uTL:!uTT=!uT==!uT78!}@Qj!|`/j!vR%!|`0!|K3?!|K&=!|K&k!v2+=!zU$~O1S>lg02LFS>mQ!s%@!z_&[Q4~Q1a!'\2$>nO3Q4y!s9$!'\E%>oO3Q;}!s9'TQ4!|q$!uf%9!'=p$>pQ!#wi&2!-H%%9eO2S>q!|o/!{p$<?!sp$g!}T&;!sE2!|j%!%nc02;O2S>r!&3N%!se$!#vF$!~Q&2S>s!t$7!'8g%!s{'>!%np,!sm0g02MHS>t!y-'!-a3$!s~$uO2S>vO2S>w!t079e!t03!$^I$!t'2!/xd%Q2^O2S>xO2S>y!su7!&Xt%!su-!$8;$!su-Q>tQ>xQ!tg%zO2S>{!yE+S>|!$@>+!|B%!y62!|B+?!|BL;!|BT>!|B=>!|B1>p!|8L}Q>4!|8+}!zy%>?!|8>@!|8&>!|8&~!v$+>Q>lQ!|'G>Q2[Q!{x'!{m@:!~U%!{j,!{_E<!sE1S?0!{b9<O2S?!'g7%?!uw$!{R6<!{R&S?3!yT+?!%{7,O1S?4Q!{&7<!{&&S?5!s`/!{,%S?6Q!zh7!&`^&S?7!s[/!zk%S?8Q!zS-!#:^$ef0O1Q>|g02NCQ1DQ?!'O'$!w|3A!w|&?!#?i0?!wyK?!wyL;!wyU=!#4Z3!uL%!wW6=!#4'2!xD2=O2S?9!#4>/!wd7=!#3h2?9!#3h&!w^7=!#3H2?9!#3H&!wX00125f0Q?1Q7VQ?1O1O6!#37&!|5G!zi%?1!ur-!z6$!yy-!yd$!yT-!y?$!y/1Q>MQ!#uO&20Q>l!#uG&~O!#uG020O!#uG'lO!#uG$!#uB$!#LB&!0~9$~!-ti&<!sj$dO3Q>lO3Q53Q1=Q>l!sQ$!z/3C!z/&A!z/1Af0Q!z-GA!z-L=!z-U?!#;b7!y]/?O2S?:!zB:?!zB3?:!z/D?!z/4:!z/??!z/4:!z/6i2Y1b!z4$Yf1Q20f0!z-+!wP-!/bT%2@!wP1@!y3$!wQF@!wQL<!wQU>!wQD>O2S?;!wQ:>!wQ4;!wQD>!wQ4;!wQ?>!wQ4;!~Z7!#9p$!#N#Hp!{~%!/=k'2@!xb$!t<$p+02=O5O;g02N_!suI,3HLb!xY&!s{,A!t$2O5S?<!,MX$>!txK!xq&B!xq'g02OjS?=Q?<!xh$R!#C[&j!#:U$>O2!u0$QE!u0N!t3&C!t3'S??Q?=!uA/B!uF2O5Q?!y-$@!uFUQ??!{/'g02RRS?AQ!sn$!u1&So!u1Q!u4&D!|43S?BQ?A!u?2C!uD2!u?&!#?l%C!|_3@!|_AS?Dp,3Hbuf0O?!uyPB!}z,?D!{B$?C!ut$U;S?E!uwT!uz&E!#30KA!#30DS?F!v^5D!vc2!v^1G!}i&!/dg,S?H!y6TF!~a,?HO2!y>$VGS?IQ?G!s8%;!&XUG6b!&88$?J!s:&!s/P5!+Jc4!,D%,!+J\1!sa+!&7z8S?K!$y_+!-4<w!&0h$!+J;1?L!$pPC!$prC!t[:!+H}B!&2H%!+H},?M!t9C!&2Kg:C!&1w4S?N!$xpd!-/v,!&}`]}Q!%Ru%TO3S?O!$hfG?OQ6M!uD,!$rju!|V9!+EX+2!+EX&:JO2S?PQ:L!&1D&|!-bc/4!-G\'?QQ!--C7!1@>'!#c<Bf7!sr%S?!&f@$R!s3%SQ7!+0:$!&f3$ZQ:_f7O2S?T!$r0$?Tf9O2!$s{x!&WJ3!&0w'p+02!/l8+fUfVp+01V!#;x'A!#61$!&0w%!-,t1!uC-!#BZ1DO2!s6+O2S?U!uZ&U!tD%O2O2g02WcS?V!#9&V!#9,%G!#9,KC!#E7TE!#8Z-W!#9O$XQ?I!#9R4F!sU$!#9\+!#9R-Q?WO2S?Y!v?3EO2S?ZQ1ZQ?Z!vH0[!wd%f!%0'%!{9'!%1k1!&Gj$8K!'vR/?\!%1{H:GQ5U!&?1&TQ?O!$s5'!}HG!|v'!#Ov$Tf0f!u-$]!&s8$1ZQ?]f0O2S?^O!#jK$!zb+f0!w{&!ue+!ye/f0OB!#<\OXQ28Q?Z!#IW%g02XjS?_Q?Yg02ZJS?`Q!/^B$?YO1Q?[g02[\S?a!#c%%1O4O2O;Q!#@CX!zB,H!zBLD!zBUF!zB/b!#LV9FO2S?c!u}&S?dQ?_!ze8G!zj2!ze1bO2S?eQ!vT,eO1!x<$!0cD+O2Q!v]1S?f!tw+2DO2S?g!#AjSd!#Aj,g!#E#$IQ?f!s3%!#Ae?!#@%O!#?8f!#>Gf!#=g~!#=gU<e!#=g%h!#=gHh!#=g~!#=g;!#=N$!#=/$?RQ!#<94<m!#<9$i!#9]%i!#<9~!#<9>!/zx+fXfYp!/bO%!#K?$D!}1%!#<9F!~@2G!#?O/!#8|-j!ug&j!#<F+Q!#<A[!#5'+J!#5'KF!#5'TH!#5'-k!#5'9HO2S?l!#Z[9H!#3t%m!#=+$nQ?I!#5K:I!sV$p!#5U'!#5K0kO2S?o!#5K,o!#5K%l!#5K<Q?mO2S?pQ1TQ?l!uB/q!sa$!1+7-S?rQ>v!#=bA!#=MJ<e!#=M0h!#=M^Q?!%^`,S?s!#=T+s!#=T$t!#=T8J!#=TjnQ28Q?q!#_Q&?_Q?p!wO-pO1Q?rQ?aQ>vO1S?u!#=Ee!{F,K!{FLG!{FUI!vw/v!{F:IO2S?w!{F:I!{F&x!#as-w!s}/y!vV&S?z!{`'!{f9J!{k2!{f1vO2S?{!w=-{!{f&w!{f?xO2S?|!s\-|!s\&y!s\0!wy$S?}!uK+9eO2S?~!#>aSz!#>a,~!#>a'}!s3%!#>a~!#>a~!#>a~!#>ao=A!#>a$@0!#>aG@0!#>a~!#>a\=Zf7O2S@1!#;x$@1!#>a~!#>a>L!#>a+[f\p+01\p!#Hg&G!}_%!#>aUJO!%pr$!#9s-@2!ub&2!#>\l!#6B+M!#6BKI!#6BT!09v,S@3!#6B9KO2S@4!#6B9K!#6B$@5!sc-@!2$S,S@6!#rE9K!#4W$@7O2O3S@8!#6\,!#6b8!xE$Kp!#6l'!#6b/@3O2S@9!#6++@9!#6+$@4!#6b=@5O2S@:!s\-:!s\&6!#6b4Q@!{@$;!uY&!un%<!sT$<!x~0=Q>x!#?si=A!#?s/@0!#?sb!u+%>!#?n'@>f0O2S@?!#?n8M!#?ni@8Q28Q@<!#wj&?_Q@;!w=-;O1Q@=Q?aQ>xO1S@@!#?nk!|X,N!|XLJ!|XUL!{Y/A!|X:LO2S@B!|X:L!wb&C!|X/B!s}/D!|X:L!|X&E!s`1!su%F!w9&S@G!|m1!|s9M!|x2!|s1AO2S@H!w~-H!|=&B!|s?CO2S@I!s\-I!s\&D!|s7EO2S@J!sT-J!sT&F!sT/!y8%S@K!uz+32O2S@L!#A,R@G!vm,@L!#A,&@K!s3%!#A,~!#A,~!#A,~!#A,pT!#A,%M!#A,HM!#A,~!#A,]n!#A,$N!#>I%N!#A,~!#A,>O!#A,+^f_p+01_p!#Ka&J!~5%!#A,UMO!%Y5$!#;,/O!ub&O!#A,r!#7Y+P!#7YKL!#7YTN!#6Z-P!#7Y9NO2S@Q!#7Y9N!#6b%R!#6w-Q!s}/S!#7Y9N!#7Y%T!s`1!su%U!$4X9N!#5:%V!#Ah$W!#7s3!#7y8O!sb$p!#8''!#7y0PO2S@X!#6m,X!#6m%Q!#7y>RO2S@Y!s\-Y!s\&S!#7y6TO2S@Z!sT-Z!sT&U!#7y4Q@VO2S@[!v0&!vE%\!sT$\!z=0]Q>z!#BDjT!#BD0M!#BDb!u+%^!#BD+^!#BD$_!#BD8P!#BDjWQ28Q@\!$:Y&?_Q@[!w=-[O1Q@]Q?aQ>zO1S@`!#BD%4t!$b^FU!$?N%S!$?N$!$b[bRp+02Q!ym&!$b[3!|T-!s0AS@!0Vk62T!$b[B@!0Vk;2T!$b[]W!$b[VfQ!wI$!w@<T!w@&R!$Ch0RQ!2GH'!wQaQ!zC$!wQ;P!w3/b!s3/!'0x-@!&<a,S@!$r_7S!wZ1!1u$$!25_&!wa/!$rf4j!v}&S!wa-!sl/>O!2%;=RQ!2F4$B!s>5!1sx+!s>01!21a=RQ1!2&Q3!xy/1lfT!$s/,V!y#O!#;X@!#;[%Q!$A~'@f!$?s'@g!#;a;M!$bI$@h!$?N<@iO2S@jO3S@k!#9l2!0a,,S@lO2S@mO3S@n!#;s5OO2S@o!#{i&@p!sq5!#;#$qO2S@rO3S@s!#;B&o!t4/t!#eM&@u!si5!#6Z$vO2S@!sI$x!si,!t+%y!#L`'z!sd5!#<0${O2S@|O3S@}!sd,!t#%~!#6;%SA0Q51!}B5!0eI%2Q!}B1QQ20QA!}CV!s[$!}D0P!tx$!}D5@!#ol-A!'YL-A!x:/A!2Q^'SA4O;SA5!}8,RQA0O2SA6!{80Q!}<8A3!}<4k!{:&R!}<7Q!}<BQ!}<:Q!}<:Q!}<@Q!}<ES!}<-!0g&CSA7O2SA8O2f@Q51QA5QA8g02\l!x4L!#Bi5!#Bo8!xO&!#Bt'O5SA9!#Br-lO2SA!#]+,A!#]+&o!#A8-A;!#Bu3qO2SA<!s_-<!s_&t!s_0=!#Bx'vO2SA>!sW->!sW&!#mz-SA?!#B{'{O2SA@!sW-@!sW&~!sW0AQ@`O4SABO2SACQA4f0g02^2!{N%AB!sg&!s+4!v=,Q?ag02_;SADg02_YSAE!ub'Q1GQ2]O1SAFO2O1SAGO4SAHQ@l!s[%`jSAIQAEQ!sY,O!+3I$O1SAJO4SAKQA1Q?aQADQAEg02aJ!sP,SALQ!t$'MO4SANQA2!sS$!s{%L!ss-OO4SAPQ@{QA3Q?>!}0%Q1RQ53Q1C!uD$Q1C!zR$C!uj;!#DQ$!#6I1PO2SA!#HQ;!sW&A!#K2-AR!#HI2!sL,2DO2SAS!#H<2!sG,9eO2SAT!sG0`O4!wm?!#>s$QAGO4Q@bQAJO4Q@cQAMO4Q@dQAOO4O3i2Z1!0C`$Zg02ahSAUQ1D!v'>!s{&!{A1SAVQ!zs&SAWQ!zM&SAXQAAO3!se&!wm$O3Q@`QAOQ!t6&DQ1C!~S%!sL'XO2!sW+O2QAAQA2QAUg02bESAY!#JA$!sa1!s+%SA!#L0%O1!s-+AXQANQ57Q!s_'AZ!t</!vf$!tX%!sG'!tI&WQA?!u0,KQA1O3Q@@QAM!u0,!sY&!tL'!#I?&AW!u8,KO2QA?QA1QAUQ!u3-A[!s\'\!u&5WQAK!u&0\!u&3SA]!u,9VQA=!u,,HQ@lO3Q?uQAJ!sV'!tt+V!tt,HO2QA=Q@l!tt/!th7VQAHQ!tJ9!y-'!tL'!#3/+O3!yB-QAG!tX2!|[+^QA^QA;!#3c$57QA\QA^!&Vk&Q!#PO`?OQ5U!&7m-!#PDQ?^!%dI%!#P#1!~_/SA_!#P&-O8g02c!0te&1!#^<$!uAghQ5UQ:!uA]tQ1Tf!#@+/`!uQ1Q!u?6dk!u?t@0!u?$A!u?[@?Q1TQA!0jb,SAa!u@EfB!u@uM!u@$B!u@\_!u@$a!u@/b!u@EgY!u@,Q3VQA9O1g02i0!#@W=O6!#;2%ABQAPO3e!uw,!$M23K!utI!#Z5'!/_p$UQ6v!v#H!uv,!+wm$2O2Q!$V#-0Q!#VL5!s07!vH'!}I&!03h1!w%&{QA3!ue$!$w1$RO2SAc!{y'>Q1RO3eQ!s8+!#Ho$3eO=Q1Vg02jDQACQA4O3eO>Q51QA6QA7Q51!1,Y$QA0!2k46!s=$!2e</p!#U{$!-[M$AdO5SAe!sR-q!sR6t!sR%fO5SAgO2g02kdSAhQ1FQ@}!tD+Q@~Q>{Q!s>&z!s>,2~Q@|!s>'x!sV-yQ>y!s>'u!sV1w!s>'s!sV-tQ>!s>+p!sV1r!s>'n!sV-oQ>s!s>'k!sV1m!s>'g!s>,;^Q@j!s>'f!s>,31Q>o!s>%!#6o$!sp,ZQ>np+02E!&V9-!~%:!+UnE!-oi~!-oi8!|G$8m!+Ut&]O2O3SAi!#pJ&!#p@P!&T?&!u|/!-o`2TQ8o!t6$SAjO!+UkM!-ah%!-oa/!$>?$!,I<+A!&d\/SAl!w\i!-nv~!-nv1!wV%AiQ<IO3SAmQ!+ZAd!wT1q!+Z>/Aj!%<9$An!&X3<!wT?b!wT@o!#5[0!$e]$^!+Ws$Ap!t@$eSAq!#8M%:wQ:x!-EE8i!t$3r!xV1sQ53Q99Q1a!s+$!t7$2Z!,[N'SA!-j-%B012K!t='zQ:{!-B;8!t=4u!u?3;7!u4%Q>IQ1@Q>!vb$vg02m2SAw!%C7'AxO6SAy!tl0!$i%$ApQ2ZO2SA!s4%tQ1^!#`p'K!$#65!zt3!+VuD!'}~\7@Q5z!$n|$!-{Z'Q;SO7SA{!#~VC!&bFC!,XG,!tqW!{y%!tw+:mO3SA|!#~VG!|j&|!'$d$A}Q5|Q!#5@+7!#~\W!#~J0!'xK%NQ1Zf0!'y6$A!+rv$!$e1%B0O2SB1Q;VQ;W!xy'nQ1Tf4!,Tj$B!$o/'QB!'08%B3QA!-NsJ!#~O$!,vf3!}U$a!{<2B4!{<02zQ!zK%;7!zK&eQAvQAxO6O=QAlQ!}_+;iQ;jQ!}:2B5!{L'c!}:,31!}:,B6!}:5;lQ;mQ!|m6q!|m1oO2SB7QAwQ!%Lf&B8O6SB9!tB0!|h+3!t>$:Q1QQB6!|hu!{l~!{lZ;aO3SB;!{lNB;!,/B$B<!{lu!{F:3!{b$=!{F,!%AG$SB>!{FTQ!zz5!x]%;q!zz+B7QB8!zz4<2Q<3!zz4?!zz6;^!zz-@!zz5<5Q<6!zz6<!#8i0@jO2SBA!zz&@iO2SBBO6SBC!zz9;^O2SBD!zz$@!zz~!zz~!zzRdO3SBE!zzOE!zz&F!zz~!zz19TO2SBG!zz,G!zz&H!zzhD!yO&!zz+AQBB!zz5GQ<H!zz4I!y^'g!#A2,~!zz-J!zz-SB!z}+KQ<L!z}7!'^c$eSBL!{$'mO2SBM!{$$g!#n6$BNO6SBO!tH0!#@f+~O2SBP!{$$J!{$0SBQ!{'~!{'~!{'D<AO3SBR!{'OR!#IY$BS!{'~!{'12}O2SBT!{',T!#Is$BU!{'hP!yU&!{'&SBVQBMQBN!{-4:IQ!-KAJ!#cc,f`fafmp!05<&e!#Hw,!$Jl&M!-KG+BW!|41X!zj'!%`7%!|9+AQ!|9-Y!#855lQ<n!-DFH!t{/!ty&!tt4!+`i'BZ!}03!$#G$<qO2SB[!#A60sO2SB\!}8$!%e21B]O6SB^!uT5!}E+A!-p$%BY!#9DB!}H,!%>z1eQ!0N6+B!+o2&!s/5!%?S-78O!/[19eQ77!ss+`!sj'!s/'!0M~'B`!%?n;Ba!$M%M!0I9WA!#Lj5Bb!#3YB!+K@\!t9,!#3@@TQ!+K@0SBc!tc}!0L1P!tc/d!tcC!$PPD!0J:f!0Isa!#81$!0ILR6HO3SBe!#7{7O!$PP~!#Q5+MQA~O2Q!#Pz$f!%@r'Q1Zf1!+K8,1!%@s%BgQ:N!'4y%7RQ!0G1,Q1TQ=9!#`;$Bh!#8{%iQ!0G70!#mF+BjQBhO!$QH~!#6s@!#RE$`fa!#8s&!#8i6>SBk!#:Y2!#6#$@o!#6#%[!#Bf+\QB]!#:^,!#BK-BKQ!#AY+rO2SBl!#AY&qO2SBmO6SBn!sV-QQBVQBlQBm!#;X3=DQ=EQ!#:R2o!#:R;R!#:R,p!#:R4=FQ=GQ!#9X8t!#9X%!#Sh1wO2SBr!#9X,Q>vO2SBsO6SBt!#9U>!-fR$QBp!#9UK!#7fO!#6uD!#5ZD!#4?~!#4?~!#4?7Be!#E<N!+8w$SBu!#4?~!#4?;BfQ!#3d:BiQBj!#Ea+j!#3N-v!#3N}Q!~]<t!{/&!#VA,rQBs!~]G!|L$w!~]'!|G$xO6SBy!~]4wQB!#_74=WQ=X!~]4z!~]<S!~]-{!~]6YQ=[!~]:y!~]&|!~]1yO2SB}!~]0xO2SB~O6SC0!~]?S!vT&{!~]~!~]~!~]~!~]y!#?O+8O3SC1!~kNC!+;$$SC2!~k~!~k[!#?3$2DO2SC!+d%'QC!+yG+2SC4!~v~!~v=!,{<%B|!~v,}QB~!~vG|O2SC5!~v'{O2SC6O6SC7!~v3C5QC6!~v5kQ=l!~v3C8!~v<T!~v,C9!~v6mQ=o!~v:~!~v%C:!~v1!u%$;!~v0zO2SC<O6SC=!~v?!#Ve%C9!~v~!~v~!~v~!~v~Q7I!'OY$C>!~vO>!~v&?!~v~!~va9eO2SC@!~v,@!~v/A!~v~!~v=!,kw%C:!~v+C;QC<!}|$51QAeQAgQ!$5;+kQ1gQAd!$5;3!s>'!$5;2!sV+!$5;1!sV/!$5;-!sV+!$5;1!sV/!$5;-!sV+!$5;1!sV/!$5;-!s>'!$5;2!s>'!$5;4!sp+!$5;&A!~]+!xx,!$5;~!$5;s7KO3SC!-XS'!{}Q!$53LjO2SCCO!$0]MQ!$4h1CD!w1i!$4h~!$4h7CB!#j5$CEQ!$4h~TQCC!#Wv$CF!#;o%!w1M!$4E7k!$4E$CG!#pM%CHQAsQ!$1r7CG!$1r$CIQ!$1r%kO!#x4~!#x4~!#x4;!x/%!$0hI!$0Z$C!-b<0!#okpCFQ!$0&&B3QCCO!#oVb!x+%;7!x+&!$/S-CDQCHQB5Q!$,w7CG!$,w$CJQ!$,w%!xm~!xm~!xmF!$,iI!$,[$!xm~!xm%!$,Q%B>!xmh!x+$;q!xm+!$,F+!xm&?Q!$'j7CG!$'j$CKQ!$'j%!xm~!xm~!xmG!$'\H!$'N$!xm~!xm%!$'D%BH!xmh!x+$<!~\,!$'9+!xm&IQ!$%W7CG!$%W$CLQ!$%W%!xm-SCM!xp~!xp~!xp<!$%IH!$%;$!xp~!xp%!#QJ%BU!xph!x/$<O!xp'SCN!$$~,!xs&XQ!#}2<CG!#}2/k!#S+~!#S+~!#S+~!#S+l!zN%!#wtI!#wf$!zN4O!#Rh~!#Rh@!#w3+jO2SCO!#F;%P!#w3'BjQCO!#Rc~!#Rc4CG!#v2/!#5_&!#v2'!#5_+!#u],CMQCN!#u],!sK&oQ!#sl<CG!#sl/!|7~!|7~!|7~!|7w!#slI!#s^$!|7~!|7TCP!#s^'Bv!{y~!{y=!#sN,!{y'!#sN'!{y,y!{y4!#ry'!sK&zQ!#q0<CG!#q0/!{y~!{y~!{y~!{yw!#pzI!#pl$!{y~!{yW!#pa&C4!{y~!{y=!#pQ,!{y'!#pQ'!{y+!#o|-!{y%!#o|+!sK%C8Q!#n3<CG!#n3/!{y~!{y~!{y~!{yx!#m}H!#mo$!{y~!{yX!#md%CA!{y~!{y=!#mT,!{y&!#mT+!#mK+qQ1gQAf!#mK3!s>'!#mK2!sV+!#mK1!sV/!#mK-!sV+!#mK1!sV/!#mK-!sV+!#mK1!sV/!#mK-!s>'!#mK2!s>'!#mK4!sp+!#mK&@!#mK~!#mK~!#mK&!#iF$Q!{c'!{YQ!#mKLnO2SCRO!#mK^S!#mK~!#mK~Q!w'&!,5m1!w1f!#mK1R!w-&U!#mKhq!#mK%V!#mK&W!#mK<V!#mK%XQ!#mK%qO!#am~!#am~!#am<!x/$!#mKPQ!#[{~U!#mK/R!#[{d!x+$;7!x+&!#mK/SQCW!#mK<V!#mK%YQ!#mK%!xm~!xm~!xmF!#mKP!xm~!xm$!#mK,!xmf!x+$;q!xm+!#mK,!xm%!#mK:V!#mK%ZQ!#mK%!xm~!xm~!xmG!#mKO!xm~!xm$!#mK,!xmf!x+$<!~\,!#mK,!xm%!#mK:V!#mK%[Q!#mK%!xm-SC\!xp~!xp~!xp<!#mKO!xp~!xp$!#mK,!xpf!x/$<O!xp'SC]!#mK-!xs%!#mK?V!#mK/q!#RD~!#RD~!#RD~!#RDm!/i\$!#mKOQ!#RD~!#RDP!#mK+nO2SC^!s-&_!#mK/^!#RZ~!#RZ5V!#mK/!#5_&!#mK+!#5_'!#mK-\QC]!#mK-!sK%!#mK?V!#mK/!|7~!|7~!|7~!|7w!#mKP!|7~!|7SC_!#mK/!{y~!{y;!#mK,!{y'!#mK+!{y+y!{y4!#mK+!sK%!#mK?V!#mK/!{y~!{y~!{y~!{yw!#mKP!{y~!{yV!#mK-!{y~!{y;!#mK,!{y'!#mK+!{y'!#mK/!{y$!#mK,!sK$!#mK@V!#mK/!{y~!{y~!{y~!{yx!#mKO!{y~!{yW!#mK,!{y~!{y;!#mK,!{y&!#mK'O4O4QA6eg02nBSC`!&3I+mQ15Q25!3Yq+25!'d-$2JeSCaO2SCbQ!'r]-S!'r]KOQ!'r]FA!2F&%QA!274%Q@hQ!'r9Hg02n`SCcQ>8QCaO2O2O1!&:k+3!s6$SCdfMQCaO!/mf$=QCdO2!%rB%=QCbQCdO3Q!v0+R!v0'=!v0-=!v0-eO2SCf!v00T!v0LP!v0H!%oE-S!'ug<S!+#'6N!+#'NQ!vY&e!vY+!%v,&fNQCe!vQ+!&9Y,2SCg!v\,f!&9t0!vd+S!5df3!3`f&!$e,&!vn+hO2SCi!vn0U!vnLQ!vnTT!vn=T!vn7O!vnWh!vn'BfOQCh!vf,B!z9/i!&>G$!vS+T!z9'D!z9-D!vI-jO2SCk!vI0V!vILR!vITU!vI=U!vI7P!vIWj!vI'FfPQCj!vI,F!vI/k!&AR$!vI+UQ3z!v2%lO2SCm!v20W!v2LS!v2TV!v2=V!v27Q!v2Wl!}E-1SO1fQQCl!}C01SO1!v>/m!&DR-!vD+VQ3w!vD%nO2SCo!vD0X!vDLT!vDTW!vD=W!vD7R!vDWn!#4c4RQCnO1Q!#4P-o!#4P0!2S{,fW!2Rb$Cp!&Im2!&US1U!&&DK2SCq!&Hu3!4$P$SCr!ux&X!&JX%SCs!sN3!&J[2SCt!sI3!&J^&SCuQ1XQ2n!sG2!&JO1SCv!sG3!5re3Cw!&Zf0m!tw&[!&JO4SCxO2SCyO2SCzO2SC{O2SC|O2SC}O2Q!'{t$!vl%!&CS1UO!14l$SC~O1!t[$VQ1=f0!wBBV!wBMO!0P3$12Y!&>~&!tY$28QC~QC!,MP&1=!uF%Q28!&;?i:]!&dh/:C!&dhb!&1]%f0Q1TQAb!uZ0!&;g5W!&;g,!#DG-O8QCpf5O6Q51QCsQC}!wf&!xL%Y!zU%D0!wS/D!3?>&Yp+026QCrfOQ2;Q57!,Be$!tR$!sw%tQC|f4!s1$uQC{f!|j$2nQCzf2!s<$vQCyf1!s1$wQCxf0fO!,I30i2[2A8!t{$[i2\2A!vC%\i2]2A!uA%]i2^3A1!%b2$^i2_3A1!s@%_i2`3A1!,f9$`!s{/a4HBR!&4O$a!s+$Xi2b3HB!,M+$b!s?/!s8X!s20i2c3Hms!s3$c!sW-ci2d4__r!s:%d!vr$ci2e4Hinv!s4$e!0\%$n211100001012!s/$0!+<5$Xi2f3Hfr!s3$f!sSEg2H!5zF$g!sRC!s+$2!sL'0!sL-123000i2h1e!u-$hi2i4Hso!#K7$ii2j3Hf!uv%ji2k3Hv!s3%ki2l5Hpin!v#%li2m4Hsc!wc%mi2n3Hs!v$%ni2o2U!xW%oi2p2U!xo%pi2q2U!w|%qi2r3HfP!tv$ri2s3HfS!s3$s!u'+0!u};t3Hmf!s3$t!sSEu3HF!sS%u!v,7!sS1v3Hsp!s3$v!sS?!z/%w3Cp!+-5$wi2x5C594!so%x!tdEy2_H!s2$y!tcEz3C1!3R]$z!sSE{3C!tT&{!u8BZi2|3_H!2Av$|i2}2M!wU%}!t4E~2M!wt%~!sRD303_H3pB0130!sSE13_H2!sS$1!sSE23_H1!sS$2!sSE33_H!s3$33!sSCp!w_01!v]:!sL%i342HD!s~$4!tSE53HPB!sS$5!sSE63HS'!sS$6!sS=i373HL'pB2137i382P!v]%8i393P1!uh%9!uB+!zO;3:3P1!vj%:!thE;3P1!t5%;!vD?!sS%<2P8!sR$<!t#E=2P9!sR$=!sRE>3C8!~7$3>i3?4C16!s4%?!taE@3C2!{^$3@!sSEA3Hl!ve%Ai3B3HP!vE%Bi3C3HP!s@%Ci3D3HB!s@%Di3E1Y!s1$Ei3F1!yf$3Fi3G2!sb&Gi3H2A!s2%Hi3I2m!s2%Ii3J5regs!s|%Ji3K4regs!s4$Ko").
Qed.

(* [comment removed for export] *)
Lemma copy_blk : forall regs m2 A2 P2 (off : Z),
  BR6p F mem0 S p PBL m2 (upd4 ds A2 P2 0 0) ->
  0 <= P2 -> P2 + len <= PBL -> 0 < len ->
  buf = Some off -> bufp = W + off -> 0 <= off -> off + len <= WL ->
  cells DPImg.psegs mem W 1 1 WL (arr_get (ds_window ds)) ->
  (forall j, off <= j < off + len -> 0 <= arr_get (ds_window ds) j < 256) ->
  0 <= W -> W + WL <= 2 ^ 63 -> disj_franges F W WL ->
  getr regs 10 = zw (PB + P2) -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 1 = zw (addr! (AddrP.f__tr_stored_block + 0x1b8)) ->
  exists R m3,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m2 s6p_rom) (mkst R ((waddr! (AddrP.f__tr_stored_block + 0x1b8)) : word) m3 s6p_rom)
    /\ BR6p F mem0 S p PBL m3 (upd4 ds (arr_blit A2 P2 (ds_window ds) off len) P2 0 0)
    /\ (forall a w v, cell DPImg.psegs m2 a w v -> 0 <= a -> a + Z.of_nat w <= PB \/ PB + PBL <= a -> a + Z.of_nat w <= 2 ^ 64 ->
          cell DPImg.psegs m3 a w v)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HBR0 HLb Hlen MEMCPY.
  intros regs m2 A2 P2 off HB2 HP0 HP1 Hl0 Hbuf Hbufp Hoff0 Hoff1 HWc HWb HW0 HW1 HWF A10 A11 A12 A1r.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _ & _ & _ & HFPB). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB2) as (_ & _ & _ & _ & Hag2 & MS & MP & _).
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & Hag0 & _ & _ & _).
  (* [comment removed for export] *)
  assert (HWc2 : cells DPImg.psegs m2 W 1 1 WL (arr_get (ds_window ds))).
  { apply (cells_agree_out DPImg.psegs F mem m2); try lia; [| | exact HWc].
    - exact (agree_out_via F mem0 mem m2 Hag0 Hag2).
    - replace (1 * WL) with WL by lia. exact HWF. }
  set (n := Z.to_nat len).
  set (bs := fbytes (arr_get (ds_window ds)) off n).
  assert (Hrd : rdn DPImg.psegs m2 (zw (W + off)) n = Some bs).
  { subst bs. apply (cells_rdn DPImg.psegs m2 W WL); try lia. exact HWc2. }
  assert (Hapart : PB + PBL <= W \/ W + WL <= PB).
  { apply (franges_apart F); [exact HFPB | exact HWF | lia | lia]. }
  rewrite Hbufp in A11.
  destruct (MEMCPY m2 regs (PB + P2) (W + off) n bs (zw (addr! (AddrP.f__tr_stored_block + 0x1b8))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MP | lia | lia])
              ltac:(apply ret_ok_zw'; [lia | reflexivity])
              A1r A10 A11 ltac:(replace (Z.of_nat n) with len by lia; exact A12))
    as (R & Hms & B10 & Hfr).
  symex_pc_lit_in Hms.
  exists R, (wbytes m2 (zw (PB + P2)) bs). split; [exact Hms|].
  assert (Hbsl : length bs = n) by (subst bs; apply fbytes_length).
  split.
  { replace len with (Z.of_nat n) by lia.
    change (upd4 ds (arr_blit A2 P2 (ds_window ds) off (Z.of_nat n)) P2 0 0)
      with (set_pending_buf (upd4 ds A2 P2 0 0)
              (arr_blit (ds_pending_buf (upd4 ds A2 P2 0 0)) P2 (ds_window (upd4 ds A2 P2 0 0)) off (Z.of_nat n))).
    apply (BR_memcpy_pb _ _ _ _ F mem0 S p PBL HLb m2 _ P2 off n bs HB2); [reflexivity | | lia | lia].
    intros j Hj. apply HWb. lia. }
  split.
  { intros a w v Hc Ha Hd Hw. apply cell_write_other; rewrite ?Hbsl; try lia. exact Hc. }
  exact Hfr.
Qed.

(* [comment removed for export] *)
Lemma t2_blk : forall regs (regs0 : bvmap 5 word) m3 A3 P2,
  BR6p F mem0 S p PBL m3 (upd4 ds A3 P2 0 0) ->
  0 <= P2 -> P2 + len <= PBL ->
  FRM regs0 m3 ->
  getr regs 2 = zw (sp - 32) -> getr regs 9 = zw S -> getr regs 8 = zw len ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_stored_block + 0x1b8)) : word) m3 s6p_rom) (mkst R ra m' s6p_rom)
    /\ BR6p F mem0 S p PBL m' (upd4 ds A3 (P2 + len) 0 0)
    /\ getr R 2 = zw sp /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10]%bv = false -> getr R r = getr regs r).
Proof using HLb Hfr32 Hlen Hret.
  intros regs regs0 m3 A3 P2 HB3 HP0 HP1 (C24 & C16f & C8f) P2r P9 P8.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB3) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB3) as (C40 & C16 & _ & _ & Cpb). cbn [upd4 ds_pending set_bi_valid set_bi_buf set_pending set_pending_buf] in C40.
  pose proof Hfr32 as (Hsp & HFf & Hmf & HfS & HfP). unfold dsl_SIZE in HfS. clear Hroom.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof Hret as Hret'. rewrite <- (zw_u ra) in Hret'. unfold ret_ok in Hret'.
  (* [comment removed for export] *)
  trun Hms HR Hfr tVB tC [RVal (EVar 34); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] tPINS2 NoDirs
       [S; 0; P2; len; sp - 32; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9)].
  lazymatch goal with
  | Hm : msteps _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwd2 HB3 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hm|]; clear Hm;
          split; [eapply BR_eqst; [exact HB|]; clear HB | ]
      end
  end.
  { st_eq; [reflexivity | lia | reflexivity | reflexivity]. }
  symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9. symex_reg HR (1%bv : reg) as A1r.
  split; [rewrite A2; f_equal; lia|]. split; [exact A8|]. split; [exact A9|]. split; [exact A1r|]. exact Hfr.
Qed.

(* [comment removed for export] *)
Lemma tail_run : forall regs (regs0 : bvmap 5 word) m1 A1 P1 X Y,
  BR6p F mem0 S p PBL m1 (upd4 ds A1 P1 X Y) ->
  0 <= P1 -> P1 + 1 + 1 + 1 + 1 + len <= PBL ->
  FRM regs0 m1 -> TREGS regs0 regs -> getr regs0 11 = zw bufp ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_stored_block + 0x118)) : word) m1 s6p_rom) (mkst R ra m' s6p_rom)
    /\ BR6p F mem0 S p PBL m' (tsb_tail ds A1 P1 buf len)
    /\ getr R 2 = zw sp /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r (1 :: 2 :: 8 :: 9 :: CLOB)%bv = false -> getr R r = getr regs r).
Proof using HBR0 HLb Hbu Hfr32 Hlen Hret Hsrc MEMCPY.   (* 1.4 (unit-d): through tail0_run / t1_blk *)
  intros regs regs0 m1 A1 P1 X Y HB1 HP0 HP1 HF HT Q11.
  destruct (Z.eq_dec len 0) as [Hl0|Hl0].
  - exact (tail0_run regs regs0 m1 A1 P1 X Y HB1 HP0 HP1 Hl0 HF HT).
  - pose proof HT as (P9 & P8 & P12 & P11 & P10 & P2).
    destruct (Hsrc Hl0) as (off & Hbuf & Hbufp & Hoff0 & Hoff1 & HWc & HWb & HW0 & HW1 & HWF).
    destruct (t1_blk regs regs0 m1 A1 P1 X Y HB1 HP0 HP1 Hl0 HF HT)
      as (R1 & m2 & Hms1 & HB2 & HF2 & A10 & A11 & A12 & A1r & A2 & A9 & A8 & Hfr1).
    pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
    pose proof Hfr32 as (Hsp & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
    rewrite Q11 in A11.
    destruct (copy_blk R1 m2 (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1) off HB2 ltac:(lia) ltac:(lia) ltac:(lia)
                Hbuf Hbufp Hoff0 Hoff1 HWc HWb HW0 HW1 HWF A10 A11 A12 A1r)
      as (R2 & m3 & Hms2 & HB3 & Hcell & Hfr2).
    pose proof (u64_range ra) as U1.
    assert (B2 : getr R2 2 = zw (sp - 32)) by (rewrite (Hfr2 2%bv eq_refl); exact A2).
    assert (B9 : getr R2 9 = zw S) by (rewrite (Hfr2 9%bv eq_refl); exact A9).
    assert (B8 : getr R2 8 = zw len) by (rewrite (Hfr2 8%bv eq_refl); exact A8).
    destruct HF2 as (C24 & C16f & C8f).
    destruct (t2_blk R2 regs0 m3 _ (P1 + 1 + 1 + 1 + 1) HB3 ltac:(lia) ltac:(lia)
                (conj (ltac:(apply Hcell; [exact C24 | lia | lia | change (Z.of_nat 8) with 8; lia]))
                  (conj (ltac:(apply Hcell; [exact C16f | lia | lia | change (Z.of_nat 8) with 8; lia]))
                        (ltac:(apply Hcell; [exact C8f | lia | lia | change (Z.of_nat 8) with 8; lia]))))
                B2 B9 B8)
      as (R3 & m4 & Hms3 & HB4 & E2 & E8 & E9 & E1 & Hfr3).
    exists R3, m4. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split.
    { unfold tsb_tail. replace (negb (len =? 0)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact Hl0).
      rewrite Hbuf. exact HB4. }
    split; [exact E2|]. split; [exact E8|]. split; [exact E9|]. split; [exact E1|].
    intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem tr_stored_block_run : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_stored_block) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ BR6p F mem0 S p PBL m' (tr_stored_block ds buf len last)
    /\ (forall r : reg, reg_in r CLOB = false -> getr R r = getr regs r).
Proof.   (* 1.4 (unit-d): through tail_run; tr_stored_block_run6p_ok already passes Hbu *)
  intros regs P10 P11 P12 P13 P2 P1.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  destruct (head_run regs P10 P12 P13 P2 P1) as (R1 & m1 & X & Y & Hms1 & HB1 & HF1 & HT & Hfr1).
  pose proof HR1 as HRm. pose proof (tsb_hP_range ds) as HPr.
  destruct (tail_run R1 regs m1 (tsb_hA ds last) (tsb_hP ds) X Y HB1 ltac:(lia) HRm HF1 HT P11) as (R2 & m2 & Hms2 & HB2 & E2 & E8 & E9 & E1 & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [rewrite tr_stored_block_eq by assumption; exact HB2|].
  apply (frame_fix R2 regs 2%bv); [rewrite E2; symmetry; exact P2|].
  apply (frame_fix R2 regs 8%bv); [exact E8|].
  apply (frame_fix R2 regs 9%bv); [exact E9|].
  apply (frame_fix R2 regs 1%bv); [rewrite E1; symmetry; exact P1|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition A6P_TR_STORED_BLOCK : Z := AddrP.f__tr_stored_block.

Definition tr_stored_block_run6p : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word)
         (sp : Z) (buf : option Z) (bufp stored_len last : Z),
    memcpy_run6p ->
    BRH F S p PBL -> sub_franges F (S + 5944) 4 -> ret_ok ra -> BR6p F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_stored_block ds buf stored_len last) <= PBL ->
    0 <= last <= 1 -> 0 <= stored_len < 2 ^ 32 ->
    call_frame F mem S (p_pending_buf p) PBL sp 32 ->
    tsb_src F mem p ds buf bufp stored_len ->
    getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw stored_len ->
    getr regs 13 = zw last -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps DPImg.psegs (mkst regs (zw A6P_TR_STORED_BLOCK) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ BR6p F mem0 S p PBL m' (tr_stored_block ds buf stored_len last)
      /\ (forall r : reg, reg_in r SB_CLOB = false -> getr R r = getr regs r).

Theorem tr_stored_block_run6p_ok : tr_stored_block_run6p.
Proof.
  unfold tr_stored_block_run6p, A6P_TR_STORED_BLOCK.
  intros F mem0 mem S p PBL ds ra regs sp buf bufp stored_len last MC HL Hbu Hret HB HI HR Hlast Hlen Hfr Hsrc P10 P11 P12 P13 P2 P1.
  replace (zw AddrP.f__tr_stored_block) with ((waddr! AddrP.f__tr_stored_block) : word) by (apply bv_eq; reflexivity).
  exact (tr_stored_block_run F mem0 mem S p PBL ds ra sp buf bufp stored_len last MC Hret HL Hbu HB HI HR Hlast Hlen Hfr Hsrc
           regs P10 P11 P12 P13 P2 P1).
Qed.
End FXG.
