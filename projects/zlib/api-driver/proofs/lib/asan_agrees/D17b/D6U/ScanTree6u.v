                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u
  CompressBlk6u_1 TrSmall6u TrStored6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ScanTree6u () := KReplay.lz_vm "#%DPC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tLD!ua>1Z!uZ/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3addC:!v@UZlibSpec6zmodel9TreeModel4tof!u%Z7BitsLib3BRH!x>83and00!uB<2le!wO@1!teY8DSLayout8dsl_SIZE!vl=pow!t3b=p_pending_buf!{=9or00!t5Y6MemRel;sub_franges!|H:x!|b49Datatypes6option00I!|jU6CatSim6msteps00!z;V4D17b3D6U6Segs6u8s6u_segs!~I`mkst!t[f7s6u_rom!{ia2BR!}Lf<DeflateState7set_LenC<!uZ]:ScanTree6u3FXG4Walk3FRM!szs2SH!~$@3!v;s3LenC!{U;3fstI!t]?0!uvs6scnts0!t`=snd!}T<4bool!#3#Z9!#9,$Tac6reg_inK!t5<list02C;!uql9SC_CLOB6uK!uRA2!|ka6BR_out!#7Oa;dsl_scalars!sqb:dsl_arrays!#<zo9tree_len!toc9dsl_pendA!#9m_9!s7$!wB]!sm&6mappedC!#>a7notK!#:VB!yV[!vw$em9!wq%_dl!u=`5cells!t{<3nat!#Dj3!sE21!yEp5tsize!syf6ZIface7arr_get!#:hs!{=$!wD[!x43fcK!tnxid!#:Et!t$%fc!#@6^:TreesApi6u:call_frame!#FQ<sub!#>qsHtt!t?=mul!sC<6modulo!uv_7Tr!us$6ubt_S8!sqm1!#K_=t!t5g7ubt_pb1!srg8ubt_win!#M&cp_window!tcg9ubt_strm!tdc6p!sm$!tbp8!#M?7!#Tu$0I4!xi&9micromega:ZM!s1';!x~%!tP$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!#D&A1I!sFA!u`76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKi!#HW>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#@Q<!v>%!t[F3!t[I5!wo<8B!uq&!sH6!{d-CZ!sT$Checker_sound!#`K72eq!|+?bool01!t:A=!t:0C!{6<4find!xmF3!#5C^?CompressBlk6u_18pb_small!#@Oe;LmatchModel2pb!#I+78eq_ind_rC3!#d=$7tactics<f_equal_help!xtI!yfF4!#@_r<mod2_of_mod8!uX87and_in!#K{86or_indI!#E^z0!#F`{1!t$|2!#`[^9u64_range!#j~@;bv_unsigned!#Hzr;set_!#Kp&!t&e!#Mj-s!#Mjg!sx&6wrap16!#5>9x!#5>3!#kQ,!#Fp<8eqb_spec!#;c;7reflect!#l>=3eqb!#<K<prod00K!sFA!u3-5Lists7ListDef6Forall02I!#TqX!#^e$8sidecond!#kV[!sn'c_denot!#`Cb3mkE!#al<app!#aLcNoVals!#OxsscF!urdF0'K!x<i1K!#{q?5Instr;branch_!sX$2!tHY!#wL,4expr0;!snj!t^k1!vpj3!sn`6region!t\l5!v<j>!y>T!ypU3!tzj!snk9!snj8!snj=C!snc2e!#H/F6!#H/n9pb_read4m!#F+D5!#A@^3rdn!#j-C1!$28:?!s<26BvBase=bytes_le_to_Z!#HeC!#Vy%4!ua>3Pol!#Q&E!sp&5!sOK7!xFF7!wHE7!#[A75False!#@N=4lxor!#@l<lt!#L{85proj2!#d1<ltb_geK!#Pl?!#Zf/3!#A;B1!#@K_9scs!#@Lh=!t^%_of_rev!stc7pins_okI!#3nh!#||,!vd13nth!sB,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#kh<;le_preorder!#GU;:comparison!#G[=!sL/2!#6Vdv!x2d8vb_goals!uO<3nat!$2dW!#WN>8pb!#PM%!#O{q=ds_bl_!#q}&!w$c3vf1!w%df!w%&!|~drg!so$!#Mh_!#Cp&!#Mf`7flat_ok!sk`6sok_ok!#;bJ>Riscv!sE+8store!tR\!vu,>symex_!su+!#8F4;Zify!#3m+w_iff_rev!#:T2Peano2le!#iH7!sk/5mkre!#w'=of_na!#wh34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#ar8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!sK69SatDivModCZ_mod_nonneg!s,&!w9<>pow_pos!sNC:pow!sJC6to!x,$!vMBeq!wb$!#3db!~s&!#3dc;!{m&ound!$>mssC!#Pg_9sym_state01!#5T`sentry00K!slg!tZa!uK-!#73`3run!xld!uH$!t]%!#]v;6length!$BI=N00!#g7@5bv_eq!#9r`regs!#9rd_reg!#=%dchanged!sndsr_pi!$>EZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#L_^!v-+_log!#U3U7CatExec6wbytes!#TkRZ_to_le_!sc%!u8X!$G0&;BR_st_other!u?^D!}o%_!thn@!$WH,_mono!#9&r!uq&dl_a!$Ed`4cel!$D7`@cell_write!wQ&!ubrB!t/-same_at!#}];tra!#3-a6s!$C|$!#4ba:!$Q6$_su!#Y]86eq_sym!#Y^@lt!sb<!#}Gu=d!s3%!#<e'!$XesU!#qosSCL!tuuK!#Es'!w\&:!s,%_dec;Z_le_gt_d!#yT36Specif7sum!$Wj%!$B0;gt!#kOS4!$,VH6!#@-;7nat_i!#F=uSI!$Y<m3BND!#XEe5Trees>scan!#X=$loop!|[89False!v7$!$[RmBND_facts!s{n4cnts!$K?=ax!$1r8iff!#3q6!#S7,7inj_iff!sI>8inj_succ!#QU>@!#TI$_!#OI$_eq!sw>9i!#P]C8max_spec!#i<=eb!{W<4andb!ybl;!y]$coun!xCp6sc_upd!#8V=eb_le!}ktGS!~fuJ!sys8sc_latch!t#s5SNEXT!#of<!$]0gScanModel=scan_loop_outC!$s|[<!$s|$!#@s%!u317S!#9l$?!#9t%_of_bool!|+<9andb_prop!z:=eqb_eq!$?Ussc_head_con!#[N+4Bool!s'$>!th$f!#7=$!#4C4!tm+7eqb_n!tn~emit!t's:!~N%_ru!$tys4STGT!~4uG!#nDr>ds!$~c-!$?Dqlen!u#s?ds_dyn_l!$cF\!t-N!$BNg!t-8d!u6~!t-,!u6u!#te-!t+u;!t+%coun!$lZtds_heap!s~s8ds_depth!#?pm<!#4H%typ!$Jmg!}K&3arr!ttn>!tt'!x{&!t$m!#7@&!%,;u5sc_cz!s|s6sc_cnz!#Ecncntsnz!#<`@!#W\>8eqb!#ud$!tcm@cnts_!#HLx<!#Bx+S'".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition sc_upd (X : deflate_state) (mn c pl k1 : Z) : deflate_state :=
  if k1 <? mn then set_Freq X TB c (Freq X TB c + k1)
  else if negb (c =? 0) then
    set_Freq (if negb (c =? pl) then set_Freq X TB c (Freq X TB c + 1) else X) TB REP_3_6
             (Freq (if negb (c =? pl) then set_Freq X TB c (Freq X TB c + 1) else X) TB REP_3_6 + 1)
  else if k1 <=? 10 then set_Freq X TB REPZ_3_10 (Freq X TB REPZ_3_10 + 1)
  else set_Freq X TB REPZ_11_138 (Freq X TB REPZ_11_138 + 1).

Lemma scan_loop_S' : forall f X t mc n prevlen nextlen count mx mn,
  scan_tree_loop (Datatypes.S f) X t mc n prevlen nextlen count mx mn =
    if n <=? mc then
      let curlen := nextlen in
      let nextlen' := Len X t (n + 1) in
      let count' := count + 1 in
      if (count' <? mx) && (curlen =? nextlen') then
        scan_tree_loop f X t mc (n + 1) prevlen nextlen' count' mx mn
      else
        let '(mx', mn') := tree_counts curlen nextlen' in
        scan_tree_loop f (sc_upd X mn curlen prevlen count') t mc (n + 1) curlen nextlen' 0 mx' mn'
    else X.
Proof using . intros. reflexivity. Qed.

Lemma set_Freq_TB_Len : forall X c v t i, Len (set_Freq X TB c v) t i = Len X t i.
Proof using . intros X c v [| |] i; reflexivity. Qed.
Lemma set_Freq_TB_tree_dl : forall X c v t, tree_dl (set_Freq X TB c v) t = tree_dl X t.
Proof using . intros X c v [| |]; reflexivity. Qed.
Lemma set_Freq_TB_blfc : forall X c v, ds_bl_tree_fc (set_Freq X TB c v) = arr_set (ds_bl_tree_fc X) c (wrap16 v).
Proof using . intros; reflexivity. Qed.
Lemma blfc_typed_set : forall (b : arr) c v,
  (forall i, 0 <= i < 39 -> 0 <= arr_get b i < 65536) -> arr_len b = 39 ->
  forall i, 0 <= i < 39 -> 0 <= arr_get (arr_set b c (wrap16 v)) i < 65536.
Proof using .
  intros b c v Hb Hl i Hi. rewrite arr_get_set. destruct (_ && _); [|apply Hb; exact Hi].
  rewrite wrap16_mod'. pose proof (Z.mod_pos_bound v (2 ^ 16) ltac:(lia)). change (2 ^ 16) with 65536 in *. lia.
Qed.
Lemma sc_upd_Len : forall X mn c pl k1 t i, Len (sc_upd X mn c pl k1) t i = Len X t i.
Proof using .
  intros. unfold sc_upd. destruct (k1 <? mn); [apply set_Freq_TB_Len|].
  destruct (negb (c =? 0)); [destruct (negb (c =? pl)); rewrite !set_Freq_TB_Len; reflexivity|].
  destruct (k1 <=? 10); apply set_Freq_TB_Len.
Qed.
Lemma sc_upd_tree_dl : forall X mn c pl k1 t, tree_dl (sc_upd X mn c pl k1) t = tree_dl X t.
Proof using .
  intros. unfold sc_upd. destruct (k1 <? mn); [apply set_Freq_TB_tree_dl|].
  destruct (negb (c =? 0)); [destruct (negb (c =? pl)); rewrite !set_Freq_TB_tree_dl; reflexivity|].
  destruct (k1 <=? 10); apply set_Freq_TB_tree_dl.
Qed.
Lemma sc_upd_typed : forall X mn c pl k1,
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X) i < 65536) -> arr_len (ds_bl_tree_fc X) = 39 ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc (sc_upd X mn c pl k1)) i < 65536)
  /\ arr_len (ds_bl_tree_fc (sc_upd X mn c pl k1)) = 39.
Proof using .
  intros X mn c pl k1 Hb Hl. unfold sc_upd.
  destruct (k1 <? mn); [rewrite set_Freq_TB_blfc, arr_len_set; split; [apply blfc_typed_set; assumption | exact Hl]|].
  destruct (negb (c =? 0)).
  - destruct (negb (c =? pl)); rewrite !set_Freq_TB_blfc, !arr_len_set; split; try exact Hl.
    + apply blfc_typed_set; [apply blfc_typed_set; assumption | rewrite arr_len_set; exact Hl].
    + apply blfc_typed_set; assumption.
  - destruct (k1 <=? 10); rewrite set_Freq_TB_blfc, arr_len_set; split; try exact Hl; apply blfc_typed_set; assumption.
Qed.

(* [comment removed for export] *)
Definition cntsnz (c nl : Z) : Z * Z := if c =? nl then (6, 3) else (7, 4).
(* [comment removed for export] *)
Definition cnts (pl c : Z) : Z * Z := if c =? 0 then (138, 3) else if c =? pl then (6, 3) else (7, 4).
Definition BND (pl c k mx mn : Z) : Prop :=
  (pl = -1 \/ 0 <= pl <= 15) /\ 0 <= c <= 15 /\ 0 <= k < mx /\ (mx, mn) = cnts pl c.
Lemma BND_facts : forall pl c k mx mn, BND pl c k mx mn ->
  (mx = 138 \/ mx = 6 \/ mx = 7) /\ (mn = 3 \/ mn = 4) /\ (c = 0 -> mn = 3) /\ (c <> 0 -> c <> pl -> mn = 4) /\ (c <> 0 -> c = pl -> mn = 3).
Proof using .
  intros pl c k mx mn (_ & _ & _ & E). unfold cnts in E.
  destruct (Z.eqb_spec c 0); [injection E; intros; subst; lia|].
  destruct (Z.eqb_spec c pl); injection E; intros; subst; lia.
Qed.
Lemma cnts_tree_counts : forall c nl, tree_counts c nl = cnts c nl.
Proof using . intros c nl. unfold tree_counts, cnts. rewrite (Z.eqb_sym c nl). reflexivity. Qed.

Lemma lxor_ltb1 : forall a b, 0 <= a -> 0 <= b -> (Z.lxor a b <? 1) = (a =? b).
Proof using .
  intros a b Ha Hb. pose proof (Z.lxor_nonneg a b) as Hn.
  destruct (Z.eqb_spec a b) as [->|Hne].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition SC_CLOB6u : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition SC_FRAME6u : Z := 64.
Definition A6U_SCAN_TREE' : Z := AddrU.f_scan_tree.   (* [comment removed for export] *)

Definition scan_tree_run6u : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (X : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z) (t : tree_id) (mc : Z),
    BRH F S p PBL -> sub_franges F S dsl_SIZE -> ret_ok ra -> BR6u F mem0 S p PBL mem X ->
    (t = TL \/ t = TD) -> 0 <= mc /\ mc + 1 < tsize t ->
    (forall i, 0 <= i <= mc -> 0 <= Len X t i <= 15) ->
    (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X t) i < 65536) ->
    (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X) i < 65536) ->
    call_frame F mem S (p_pending_buf p) PBL sp SC_FRAME6u -> UBT S p ->
    getr regs 10 = zw S -> getr regs 11 = zw (S + toff t) -> getr regs 12 = zw mc ->
    getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_SCAN_TREE') mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ BR6u F mem0 S p PBL m' (scan_tree X t mc)
      /\ getr R 2 = getr regs 2
      /\ (forall r : reg, reg_in r SC_CLOB6u = false -> getr R r = getr regs r).

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (X : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation T := (S + toff t).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HLb : BRH F S p PBL.
Hypothesis HFS : sub_franges F S dsl_SIZE.
Hypothesis Hret : ret_ok ra.
Hypothesis HBR0 : BRm mem X.
Hypothesis Ht : t = TL \/ t = TD.
Hypothesis Hmc : 0 <= mc /\ mc + 1 < tsize t.
Hypothesis Hl15 : forall i, 0 <= i <= mc -> 0 <= Len X t i <= 15.
Hypothesis Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X t) i < 65536.
Hypothesis Hty : forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X) i < 65536.
Hypothesis Hcf : call_frame F mem S PB PBL sp 64.
Hypothesis HUB : UBT S p.

Lemma Htt : 212 <= toff t <= 2504 /\ toff t + 4 * tsize t <= 2748 /\ tsize t <= 573 /\ toff t mod 2 = 0.
Proof using Hdl Hl15 Hmc Ht. destruct Ht as [-> | ->]; cbn [toff tsize]; (split; [lia | split; [lia | split; [lia | reflexivity]]]). Qed.

(* [comment removed for export] *)
Definition GS : franges := [(S, dsl_SIZE)].

(* [comment removed for export] *)
Definition SI (m1 m : word -> option byte) (Y : deflate_state) : Prop := BRm m Y /\ agree_out GS m1 m.

(* [comment removed for export] *)
Definition FRM (regs : bvmap 5 word) (m : word -> option byte) : Prop :=
  cell s6u_segs m (SP + 56) 8 (bv_unsigned (getr regs 8)) /\ cell s6u_segs m (SP + 48) 8 (bv_unsigned (getr regs 9))
  /\ cell s6u_segs m (SP + 40) 8 (bv_unsigned (getr regs 18)) /\ cell s6u_segs m (SP + 32) 8 (bv_unsigned (getr regs 19))
  /\ cell s6u_segs m (SP + 24) 8 (bv_unsigned (getr regs 20)) /\ cell s6u_segs m (SP + 16) 8 (bv_unsigned (getr regs 21))
  /\ cell s6u_segs m (SP + 8) 8 (bv_unsigned (getr regs 22)).

Lemma FRM_agree : forall regs m1 m, FRM regs m1 -> agree_out GS m1 m -> FRM regs m.
Proof using Hcf.
  intros regs m1 m HF Hag. pose proof Hcf as (Hsp & _ & _ & HfS & _). unfold dsl_SIZE in HfS.
  assert (FC : forall a v, cell s6u_segs m1 a 8 v -> SP <= a -> a + 8 <= sp -> cell s6u_segs m a 8 v).
  { intros a v Hc Ha1 Ha2. apply (cell_agree_out s6u_segs GS m1 m a 8 v Hag); [| lia | change (Z.of_nat 8) with 8; lia | exact Hc].
    unfold GS. intros x Hx [Hin|[]]; cbn in Hin; unfold dsl_SIZE in Hin; change (Z.of_nat 8) with 8 in Hx; lia. }
  destruct HF as (C1 & C2 & C3 & C4 & C5 & C6 & C7). unfold FRM. repeat split; (apply FC; [assumption | lia | lia]).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition scF (Y : deflate_state) (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb (tree_dl Y t) x | _ => pb (ds_bl_tree_fc Y) x end.
Definition FBv : list (nat * Z) := [(0%nat, 65536); (1%nat, 65536)].
Definition VBS : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 65536); (37%nat, 2); (38%nat, 2 ^ 32);
   (39%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 600); (42%nat, 2 ^ 63); (43%nat, 19); (44%nat, 2 ^ 64);
   (45%nat, 600); (46%nat, 16); (47%nat, 65536); (48%nat, 200); (49%nat, 65536); (50%nat, 200); (51%nat, 10);
   (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64); (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64)].
Definition sC : cfg := CFG FBv [] [EVar 1%nat] [(addr! (AddrU.f_scan_tree + 0xc0)); (addr! (AddrU.f_scan_tree + 0xb4)); (addr! (AddrU.f_scan_tree + 0x100)); (addr! (AddrU.f_scan_tree + 0x19c)); (addr! (AddrU.f_scan_tree + 0x1cc)); (addr! (AddrU.f_scan_tree + 0x1d8))] [].
(* [comment removed for export] *)
Local Ltac PV n c nl k pl mx mn := constr:([S; 0; 0; 0; 0; 0; 0; 0; SP; mc; T; 0; 0; n; c; nl; k; pl; mx; mn]).

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac nf := cbn [scF].

Local Ltac fb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; fb_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; nf; apply pb_range.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac runs fuel dirs rds pins pv Y :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs sC fuel dirs rdv pinsv vbv NoRegions pv NoVals (scF Y) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runs_open fuel dirs rds pins pv Y :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs sC fuel dirs rdv pinsv vbv NoRegions pv NoVals (scF Y) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac runsv fuel dirs rds pins pv rv Y :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs sC fuel dirs rdv pinsv vbv NoRegions pv rv (scF Y) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runsv_open fuel dirs rds pins pv rv Y :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs sC fuel dirs rdv pinsv vbv NoRegions pv rv (scF Y) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBS in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs sC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in
  pose proof (arrays_dl s6u_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc;
  cbn [toff tsize tree_fc] in BLc;
  let Hsp' := fresh "Hsp'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (Hsp' & _ & _ & HfS & HfP); unfold dsl_SIZE in HfS, HfP;
  pose proof Htt as Htt'; open_ubt HUB.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.
(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition SK (R : bvmap 5 word) : Prop :=
  getr R 11 = zw T /\ getr R 12 = zw mc /\ getr R 10 = zw 0 /\ getr R 15 = zw (S + 2047)
  /\ getr R 16 = zw 39 /\ getr R 17 = zw 4 /\ getr R 5 = zw 9
  /\ getr R 6 = zw 18446744073709551547 /\ getr R 7 = zw 18446744073709551543 /\ getr R 28 = zw 18446744073709551551
  /\ getr R 29 = zw (S + 2748) /\ getr R 30 = zw (Z.lxor (S + 2748) (-1)) /\ getr R 31 = zw 38 /\ getr R 2 = zw SP
  /\ getr R 1 = ra.
Definition SKP : list (Z * expr) :=
  [(11, EVar 42); (12, EVar 41); (10, ELit 0); (15, EAdd (EVar 32) (ELit 2047)); (16, ELit 39); (17, ELit 4); (5, ELit 9);
   (6, ELit 18446744073709551547); (7, ELit 18446744073709551543); (28, ELit 18446744073709551551);
   (29, EAdd (EVar 32) (ELit 2748)); (30, EXor (EAdd (EVar 32) (ELit 2748)) (ELit (-1))); (31, ELit 38); (2, EVar 40)].
Local Ltac skd H := destruct H as (K11 & K12 & K10 & K15 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K2 & K1).
Local Ltac skregs HR Hfr := unfold SK; regs_of HR Hfr.

(* [comment removed for export] *)
Definition SH (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  SK R /\ getr R 14 = zw n /\ getr R 13 = zw c /\ getr R 20 = zw k /\ getr R 9 = zw mx /\ getr R 18 = zw mn /\ getr R 19 = zw pl.
Local Ltac shd H := destruct H as (HSK & Pn & Pc & Pk & Pmx & Pmn & Ppl).
Definition SHP (plp : list (Z * expr)) : list (Z * expr) :=
  SKP ++ [(14, EVar 45); (13, EVar 46); (20, EVar 48); (9, EVar 50); (18, EVar 51)] ++ plp.

(* [comment removed for export] *)
Definition SU (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  SK R /\ getr R 14 = zw (n + 1) /\ getr R 8 = zw c /\ getr R 13 = zw nl /\ getr R 21 = zw (k + 1)
  /\ getr R 20 = zw k /\ getr R 9 = zw mx /\ getr R 18 = zw mn /\ getr R 19 = zw pl.
Local Ltac sud H := destruct H as (HSK & Pn & Pc & Pnl & Pk1 & Pk & Pmx & Pmn & Ppl).
Definition SUP (plp : list (Z * expr)) : list (Z * expr) :=
  SKP ++ [(14, EAdd (EVar 45) (ELit 1)); (8, EVar 46); (13, EVar 47); (21, EAdd (EVar 48) (ELit 1)); (20, EVar 48);
          (9, EVar 50); (18, EVar 51)] ++ plp.

(* [comment removed for export] *)
Definition SG (R : bvmap 5 word) (n pl c nl : Z) : Prop :=
  SK R /\ getr R 14 = zw (n + 1) /\ getr R 8 = zw c /\ getr R 13 = zw nl /\ getr R 21 = zw 0 /\ getr R 19 = zw pl.
Local Ltac sgd H := destruct H as (HSK & Pn & Pc & Pnl & Pk1 & Ppl).
Definition SGP (plp : list (Z * expr)) : list (Z * expr) :=
  SKP ++ [(14, EAdd (EVar 45) (ELit 1)); (8, EVar 46); (13, EVar 47); (21, ELit 0)] ++ plp.

(* [comment removed for export] *)
Definition SJ (R : bvmap 5 word) (n pl' nl k' mx' mn' : Z) : Prop :=
  SK R /\ getr R 14 = zw (n + 1) /\ getr R 8 = zw pl' /\ getr R 13 = zw nl /\ getr R 21 = zw k'
  /\ getr R 9 = zw mx' /\ getr R 18 = zw mn'.
Local Ltac sjd H := destruct H as (HSK & Pn & P8 & Pnl & Pk1 & Pmx & Pmn).
Definition SJP (plp : list (Z * expr)) : list (Z * expr) :=
  SKP ++ [(14, EAdd (EVar 45) (ELit 1)); (13, EVar 47); (21, EVar 48); (9, EVar 50); (18, EVar 51)] ++ plp.

Definition STGT (nl : Z) : word := if nl =? 0 then ((waddr! (AddrU.f_scan_tree + 0x1cc)) : word) else ((waddr! (AddrU.f_scan_tree + 0x19c)) : word).
Definition SNEXT (n : Z) : word := if n + 1 =? mc + 1 then ((waddr! (AddrU.f_scan_tree + 0x1d8)) : word) else ((waddr! (AddrU.f_scan_tree + 0xc0)) : word).

(* [comment removed for export] *)
Definition SCL : list reg := [8; 9; 13; 14; 18; 19; 20; 21; 22]%bv.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition scnts0 : Z * Z := if Len X t 0 =? 0 then (138, 3) else (7, 4).

Lemma cell_write_same_at : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof using . intros M a b w v -> Ha Hw. apply cell_write_same; assumption. Qed.

Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Lemma mod2_of_mod8 : forall a b, a mod 8 = 0 -> b mod 2 = 0 -> (a + b) mod 2 = 0.
Proof using .
  intros a b Ha Hb.
  pose proof (Z.div_mod a 8 ltac:(lia)) as Ea. pose proof (Z.div_mod b 2 ltac:(lia)) as Eb.
  rewrite Ha, Z.add_0_r in Ea. rewrite Hb, Z.add_0_r in Eb.
  rewrite Ea, Eb. replace (8 * (a / 8) + 2 * (b / 2)) with ((4 * (a / 8) + b / 2) * 2) by lia.
  apply Z_mod_mult.
Qed.

(* [comment removed for export] *)
Lemma BR_st_dl_at : forall m Y i v a,
  BRm m Y -> 0 <= i < tsize t -> a = S + toff t + 4 * i + 2 ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_dl Y t (arr_set (tree_dl Y t) i (wrap16 v))).
Proof using HFS HLb. intros m Y i v a HB Hi ->. apply (BR_st_dl _ _ _ _ F mem0 S p PBL HLb HFS); assumption. Qed.
(* [comment removed for export] *)
Lemma BR_st_blfc : forall m Y i v a,
  BRm m Y -> 0 <= i < 39 -> a = S + 2748 + 4 * i ->
  BRm (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc Y TB (arr_set (tree_fc Y TB) i (wrap16 v))).
Proof using HFS HLb.
  intros m Y i v a HB Hi ->. change (S + 2748) with (S + toff TB).
  apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb HFS); [exact HB | cbn; lia].
Qed.

(* [comment removed for export] *)
Ltac pre_fwd HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      pre_fwd HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          first
            [ pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                ltac:(lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia)
                ltac:(rewrite length_Z_to_le_bytes; cbn; lia)
                ltac:(rewrite length_Z_to_le_bytes;
                      solve [eapply sub_franges_mono; [eassumption | cbn; lia | cbn; lia]])) as H2
            | pose proof (BR_st_dl_at M1 s1 (mc + 1) v a H1 ltac:(lia) ltac:(lia)) as H2 ];
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Lemma sc_pre : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_scan_tree) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0xc0)) : word) m1 s6u_rom)
    /\ BRm m1 (set_Len X t (mc + 1) 65535)
    /\ FRM regs m1
    /\ SH R 0 (-1) (Len X t 0) 0 (fst scnts0) (snd scnts0)
    /\ (forall r : reg, reg_in r (2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: SC_CLOB6u)%bv = false -> getr R r = getr regs r).
Proof using HBR0 HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  ltac2:(KReplay.run1z (kr_t_ScanTree6u ()) [] "#6Fip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004gS1AQ!t8$5JS1B!s~$!tK$CO1S1Dg005hS1Eg006DS1FQ15Q1DO2dO3S1GO2g006gS1Hp,1SO1O3Q!t1$Q1@f1Q!t#$Q1BQ11!sz&IO1S1JQ1EQ!sp&J!sp$O2Q1Hg007kS1Kp,1Sg008HS1Lp,1tO1O2S1MO1S1N!t-/2!t--!v,%1!v0+OO1S1PO1S1Q!t;-Q!t;,p,2mc!t~13!sv1!sp&R!sf-R!um&S!si'sp!si14!si-3O1!sa-!s7%!tN&p,2raO3p,3HLbg009Zp,1Fp,1Sp,1pp,3PBLO4g00:\S1TQ1Tg00;7S1Ug00;SS1V!w3$2S1WQ1UQ!vP+<1S1XO2S1Yg00=9S1ZQ1R!wE'!s%/!uQ&[O1S1\O1S1]O1S1^O1S1_O2S1`O2O2S1aQ!tK$!t2$Vg00=VS1bp,1p!wX%c!tK%Q!s:'!u-&2S1dQ1`O2S1eO2S1f!u6%>cS1g!sX$Y!sX+O2!s7$d!uE'hO2S1i!sV%?=S1jp,1F!uV&!xU-!zW$k!u:%lO2!s@$!{d$mO3!t~$!s^:!y;+1!s2-I!sn%nO1!s$%S1o!s1'O2Q1R!syA1Q!sU1BQ!}C%pO3!sZ+!v=13O2!v|%qO2S1rO2S1sg00@FS1tQ1>!s%$t!}[%@`S1uQ!~[&8!tk%vO1S1wpB1000S1xQ1x!vM%ABS1yg00BES1zg00CQS1{p,2fxf9!zS$<!v#7!s251!s+'!w'$|!tC%}!v9'~!ub+!s$+S20Q1EO3S21p,3memg00DRS22O5Q!tP'1!tP@!wW%!t%83!t%&4f0Q22O5S25!wV$g00E]S26Q1z!uM@!uV8OO1S27O1S28!t<19O1S2:!tR3;!yX9!sO5!uV=29!sR1O1S2=!~Q%4mem0!~X1f0g00F^p,1Xp,1t!z3$2mc!#3J+S2>!~47!s%2^!t</?!s3/@O1O4S2AO;S2B!vl%H6S2Cf9f0O2!s7%IJS2Df1!~W%J]S2E!tK$g00K;!th,VO3S2F!sK%LOS2Gg00LlS2HQ2Hg00MJS2IO3S2Jg00NaS2KQ!sA$Q!s<%LO7S2M!{G$5O1S2NQ1?g00O>S2Og00O^S2P!v'$PeS2QQ2N!#6\&R!y,&RQ!s=0m!s=&S!s=1!vH%!x_$TO1S2U!sM&V!sM42Q!sH%WO1S2X!sM&Y!st6!sM%ZO1S2[!sM&\!sM4kO1S2]!sE&^!sE4|O1S2_!sE&`g00QES2aO3!s$/S2bO2g00RZS2cO3S2d!#:M,f!xy$eQ1@f;f1O2O3!~u%i201rpB1120!#3r$O2i212m1pB0121O2i221R!s3$2O2f0Q1aQ1sQ1TQ1fQ1rQ!#46/!#3h%Q1y!|z$!~/&=Q!~L'!}M$Q!}M&Q!ye$Q2Cf=!y`&Q2MQ2NQ!u-+!t}%?!t}/!tx1!tr'!tm/!td%TQ1iQ1q!tmGA!tmCA!tm@C!tmQiQ1qg00S:Q1zQ2;Q2<Q!~<>!tf%!|Q%4HBR0O<!}$%T?!sf1!sM&!sa&1XO8S2!#<:%UJQ1z!sH0XO4S2g!sD%VTS2h!s:$1!s7%Wk!sU/p!sU'!#<W%Y4!tz03memO3S2j!sD%Z;S2k!t9,Q1XO3S2l!vZ$!s>&!#;$3S2m!#:_$[?S2n!vy$w!t-&f0O1g00[XS2oQ1vO1S2pO3O1Q!sN,3memf1O1Q!s@%!{:'31x!wQ$3S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2w!xH&fQ2w!yCGF!yCCF!yC@H!yCP!td&TQ2gQ2v!tmGJ!tmCJ!tm@L!tmQ!td%TQ!yW+2u!tsGN!tsCN!ts@P!tsQ!tj/TQ2iQ2t!tsGR!tsCR!ts@T!tsQ!td%TQ2jQ2s!tmGV!tmCV!tm@X!tmQ!td%TQ2lQ2!#8AGZ!tmCZ!tm@\!tmQ!td%TQ2mQ2!#8AG^!tmC^!tm@`!tmQmQ2qg00\:!#7-3p,1tfEO6g00]BS2x!sG+Q1KQ1MQ1RO2S2yQ1pg00^ES2zQ2zg00^dS2{!#B}$|g00_CS2}!#R[$g00`VS2~!#B1$ah!t4'O2S30O2O7g00c@!tW4g00dHS31fFO6Q!tV1!#7o$LQ31!#K{$pQ2|Q2}!s6$Q!t7'ebp,1XQ31!u|$7p,3Hcfg00g:!#8}$!#8`+!#8L/p,2spQ1BQ1;O1S32O7S3!#MX$TQ1UQ32!#S<$2S34Q1U!sT&`O2S35O2S36Q!#N''g00hLS37!sJ%32O2S38Q32O3S39!x7$!#9v&!s=+:!sd$!#Pt&38O2!t2'!#Pp%3;O2S3<!sJ'd!sJ$S3=!tY,!#R>+3>O2S3?O2S3@O2S3AO2S3B!zJGe!zJCe!zJ@g!zJP36Q3!s~$39Q3A!tmGi!tmCi!tm@k!tmQ!td%TQ3:Q3@!tmGm!tmCm!tm@o!tmQ!td%TQ3<Q3?!tmGq!tmCq!tm@s!tmQ<Q3?g00hiQ!|Q+!#V{-!#Qx+S3CQ!#^m,3D!sQ$!s7&!#QO0!#Rj,2ZO1S3EO!#QR03FO2S3GO2S3H!tC'K!ss+g00j=S3IQ1pQ!#4R&O2O2!tg0!s%&}!s~1JO2S3K!sy&!sb'!#N_&2!#Qu08O1S3L!sf1MO2S3NQ1?!#4Q$jZS3O!u[-RO2S3P!#QL$3QO2S3!s8$SO2g00k:!#HV,HUBO3!sn%Q3O!#4u$mO2S3T!sd$g00lE!sU3g00mPS3UQ!#_e&g00ml!s{4!sG$!#3N,g00o8!sL9g010E!sN,11M!sN<2[S3V!sQ-3a!uD<Q!sO'!uI&W!uI$!#7f$Q!#72$!#3:%!{SE}!{SC}!{S?p+01@!#4{~fxp+01B!tsB!sJ$!tvCD!#5+~!tv%F!tvFF!tvCH!#55~!tv%J!tvFJ!tvCL!#5>Tp,3Hdl!|L$Eg014oS3X!#[v&Qg015KS3Yg0167S3Zg016cS3[!~h$17LS3\!sO$|O2S3]Q!s?$Q!s:&zQ2{!#5l$^!s9'{O2S3_O3S3`O3g0185S3a!|h$8aS3bQ3YO1O3S3cg019AS3d!s8$g019aS3e!tC%:?S3fQ2Hf2O2S3gf1g01:]S3hQ2HO1O4S3ig01;;S3j!s8$g01;YS3kg01<=S3l!s;'<hS3mg01=GS3nQ3ng01=gS3og01>GS3pQ!sQ&Q3mQ!sG$Q!sB%kS3q!sB:?OS3r!tt%@:S3sQ2HQ1VO2S3tg01@]S3ug01ADS3v!sA$!#oU%2S3wO4g01AgS3xO7S3yQ!t29Q!t,'BGS3z!w2$wQ!t6&!#c,'3{O3S3|g01BjS3}Q!t;&3O2S3~O4Q3xO7O7Q2oQ3nO1Q!u`9!tO@Q3tQ3uQ3t!st&S40!sVE}Q!tL+S41O7O8S42g01CQ!s_,oO2S43g01D3f0f2g01DeS44Q2Og01E?S45O2S46Q1?!s9&_f0f2O2Q45O3dg01FK!w:%f1O3O4S47i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#`B$7i284__x!|A%8!{{&!#=0%Vf1O2S48Q3UQ1Kf1!wG-49f!}+$!sQ+!xs%4:!#9N$!s_%;O2!}\-7!s+$8f0!#hB$!#=;&p,3HmcO3i297__arith!tv$9i2:;liafast_de!uB%:S4<!tC/2~!wA$0!#=0$4=O2S4>Q3UQ4=!#jQ3!s%5;!#@+0!#>J%4?O1S4@O2S4AO2p,4Hl15!#3B$Q3Xp-0!tA$!~#%Q!}u&Q!}e%!ul$BQ!}L&Q3k!yF9!zL]!yt,Cg01FjS4D!s[7f3O6S4EO7S4F!{kC40Q4CO7O8Q43Q47!y[%!yO%!yF%!y>';4__p!yL%;!u|&!y>+0O2S4G!uv%!s=$4:Q48!xm6;f0Q3UQ2>!#Cg,S4I!y%$!xx'S4J!xp%!xa%!x^0FO2S4KQ1UQ2F!xP$\O1S4LO2S4MO2g01GN!x}%f!#|+%2Hg01Hc!y:&2S4NQ2FO3S4OeQ4Og01J5S4PQ1=!#|e+!s3$?Q1=f0Q1HQ1K!#Om%2S4QO1S4RO3i2<1b!v%$<g01JSS4S!v-$=!sW$!so%Q4QQ44!s=%!u~%Q1HO2S4T!y`%!y]7!yS/!x}@~g01K0S4UQ3z!uZ%KWS4V!sB%!#6,%!u%%WO3S4XQ!s-%Y!yV&!xZA!u&$?Q2Hf0!ut$7f0!ss&Z!s-&[O3!xC%!~+$spO1!wx08!#=A%NQ2RO2p+01JO6!#=^%!s@'1SO2Q4RO3g01L:!#V7%!y%%fJg01MWS4\!xe%!$&0$2S4]Q4IQ3QQ!s/%4\Q!$$5-!~O4!#Ip'n!~B5^O2S4_!#Uv$4`Q3QQ1WQ4`!sz$cQ1e!s8$!s/$4\Q34Q35Q3Q!s/&4\Q3HQ3S!s8$!s/$4\Q4>Q4A!tj$!s/$4\Q4KQ4M!s8$!s/$4\Q3DQ3G!s\$!s/$4\Q3KQ3R!s8$!s/$4\Q3N!s5$Q!s/%g01N4S4aQ1?g01NPS4bp,1tg01OjO3S4cQ1?Q!s:+QDO3S4d!tB$cQ4aQ1UQ4_!#Vx-4eQ1h!sF$e!sF,38O2S4fQ3;!s@$fQ4aQ3=Q3>!tU$=f4i2=3H19!y3$=Q3>f4!s1%fcO6S4gi2>3H18!s:$>Q3;Q4g!s2%!sF%hi2?3H17!s:$?Q1hQ4h!s2%p+01SO6S4ii2@3H15!s=$@Q4dQ4i!s2%p,2HtO6i2A3H1!z]%Ai2B2H!t=%Bf0O!s\&i2C2H!t3%Cf6O5i2D3H1!tx%Di2E3H13!s3$Ef5O5i2F3H1!#;<$Fi2G3H1!#51$Gf>O5i2H3H10!s7$Hi2I2H!us%If=!t=&B!t7&SO5i2J2H!ti%Ji2K2H!sH%Kf_O5i2L2H!tR%Li2M2H!tQ%Mp+01FO5i2N2H!tS%Ni2O2H!tR%Op+01HO5i2P2H!tT%Pi2Q1H!s1$Q!#5~%5O4!#NX+!#a6&4jQ1VO3f0!sA1!$0}'!#=T%kO2S4l!#QH%1R^S4m!}O&Q!#{9-!$3%&m!$3d$4nO2S4oO1!#77'g01SdS4pQ1<Q4oO2S4qO2Q3UQ4q!tC&!#36$rO2O2Q!t3+R!t3&2U!t3,2U!t3&sO2S4t!t3-Q!t-&tO2S4u!t-&uQ!s{3S!s{'X!s{-X!s{&vO2S4w!s{6wO2S4x!s{&x!s{4T!s{'[!s{-[!s{&yO2S4z!s{6zO2S4{!s{&{!s{4U!s{']!s{-]!s{&|O2S4}!s{6}O2S4~!s{&~!s{4V!s{'_!s{-_!s{%50O2S51!s{551O2S52!s{%52!s{4W!$$Q/!$4@%53!t0,53!$9/%S54!t,64O2S55!t,&5!t,'1>Q1xQ2O!#P/4[!#P/0S56!#V/'2Q24f1!s=&7O3Q!$0r$!#{\Cf2g01TN!#iR&g01Uj!#Dc%2>g01W<Q!$,X%O1O4O3S58O;S59!#QE%]f!uS$:Q2Df5Q1V!sS'Q2F!s4$JQ2LO7S5;!#Qc/1@f8f!vz$<!vh&a!#Ql$S5=!#Qo-g01XMS5>!#SCFb!#SCEbf!xX$?Q!#SF=d!tX'@!#SI>i2R2R'!s4$Rf7Q5>!th>a!th2!wy'8Q!$5u'!ty5a!#U>'Df8!vw<!vt3:f1O2!u?&c!#U_Bf6g01XgS5A!u&5`!z$3B!u,+7Q24f6!u,/!z$J6Q2AO;S5C!u\,`f6O2S5D!u_&7!yX>E!ub39!yX%F!ue&b!s5%G!uh1S5HO2S5IO2S5JO2f4Q5AQ5CQ5Jf3Q5Ce!s5$DQ5If2!s1$EQ5Hf1f0O4!s$,i2S3Hfr!vS$Si2T3HS!#9a$Ti2U2HF!s2$Ui2V2H!#;>$Vi2W3Hms!s3$W!s+$<i2X1M!s1$X!s+$!~EA!$<d$20!#3P&<Q20O2dO3Q1=eS5K!ye72!s\'3!s\-!#4-$S5L!s_%M!#3%%O3Q59Q5:Q!}O%1?Q2OQ2Pf0!$5C&!$70&4n!s/'s!s/'v!s/'y!s/'|!s/&50Q!$5^2O2Q2cO3S5NQ!~91!#^QIbQ!uc91Q5M!|J6!~9/5NQ!}zA!}t%!#ND,!s+;12<!s+$X!s+$2g01YB!z]%O!s3$dS5O!#?7%!s<%3S5Pg01ZG!sL'S5QO2Q5QQ2OQ5OQ5P!xl35BQ57O3S5RQ!#6Z'b!#6Z$S!#6Z:GQ!#`2%Og01ZdS5T!s7%O2S5Uf7g01[DS5V!sL&!#:B%1Q12Q!#lM$S5W!s,%X!#lx&!$J}$5YO4S5ZQ!sa0[O1S5[Q1pO4S5\n010!s#$20000S5]O3Q!$>b'5]O3!#4I1!#86'f!#4C4S5^!x{Jg!#815S5_!#692g!#84$`!#3[%1!vY@Q5Uf;Q5ZQ!uK5a!uK0a!uK4!#9%'i!uK7b!z,k!v;?5B!u{&c!u{3`!u{%d!u{L4!u{9e!u{0e!u{7!#6r4fO!#h@9i2Y3FIN!sN$Yf1!{o0!{a%!{UE5ZO3S5g!td-!s7$hO7Q!y`;!y:/!y-?5gQ5hO7S5iQ!x-mg01[dS5jg01\ES5kg01]MS5l!$+G'g01^SS5mp+01^g01_W!uO$QQ2Hp,!#70%H!t{$!s/^38!sx'2mc!sC'M!t&i!s//3bQ2HO1!#8T1!s$<S5ng01`4S5oO3S5pg01a;S5q!$8w$g01bOS5rO4S5sO3S5tg01cSS5uQ2cg01d[g01eMS5v!#N|&g01fUS5wQ2z!s%~!s%?|O1S5xO1S5yO1S5zO1S5{O1S5!s?$}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO2S6Rg01g]S6SQ1VO1O4S6TQ2QQ!{0$heg01imS6UQ6QQ1RQ1pO3S6VQ6UQ5wQ!sv%WQ1m!$2G$6XO2S6Y!se+k3!s]&2|g01l;Q2{Q!t6'2S6ZO4S6[!sT%Q5uQ45g01mCS6\Q6ZQ!t_-]!sJ,!y/$n5S6^g01ngS6_!tW$!uJ$`!sZ$!#U>%1S6aO2S6bQ6`O4S6c!sj/Q6\Q6_Q6_g01ooQ6`Q1RO2Q!v/%d!sm$pO1S6eO2S6f!tY/g!sm2g0217S6hQ6hg022?S6iQ6f!sp$Q6iQ6b!ug,O2Q!ta%j!sw/k!sw1^Q!u=&!sE&lQ3bQ5kO1O3S6mO3S6nO3S6oO3S6!wR$qO3S6rO3S6sf=!#fr&23GS6tQ5sQ6!uN$!s1%!w@,uO3eQ!#4R,!sE$TO4eS6vQ5j!t^$tQ6YQ6r!#lg/!s%&QQ3YQ3Z!#x\/5xO2S6w!s:']Q3^O3O3Q3!ui$x!s[:yO2S6y!s[-_!s[-z!#gH&!s:%!#n'&e!sR$gf!#n6&3O2S6{O4S6|!#n;Z!#nRV!#h4$CO2S6}Q3uQ3w!#n]&6~!saBw!sV$!sg%FO2!s^'70O7S71Q!#o=95O6S72!#x#-!u[8g024KS73!uIV!#yg$!#j`&4^O2S74O3S75Q3uQ!#k#%!#yc$!#D}%2S76!#j|$77!#j|&!t2@76!#r%078!uG-!u'^!u1+wO3S79!#{z&pO2S7:O3S7;!tF$!sM$77!sE'mO2S7<O3S7=!u4H!sf+4WO3!sw-!t>+RO2S7>O3S7?!#|w'O8S7@!#shB!s+$8i2Z4__x!#dV$Z!s+$;!}101!$C7'C!#Ub$Uf1!yZ$S7AO2f3O2!$Az&Kf1!x0&BQ37f3!#bj$7C!s[%3f!$8j%!sS&Q1Kf!se$S7D!vT$!#oa%4!s]&E!vJ$!sb$Q1KQ7E!s>$!s1$D!ul&F!#B+$!#Ab1!#{>%!s+$Z!s+$;f0Q3S!$C]%!#oZ%p,1Sf\f^O6!#pX-!tl,!#4o%QO2S7G!tn+!s<&WO2S7H!to2H!to,G!to$O!u>$I!#5M4YO4S7Je!#5M,[Q6qg024oS7K!sR,2y!$;a+30Q1VQ2yfmQ4<!#u#+2!#{a5i!#u&H7?Q!#t}&Q7?g026ES7L!s4$:Q3tO3O3!#tlG!y^%!yD'?!s+$!xL$0f!}d$!#jH%7N!v9$NQ!$>n$1V!v?$3!wy/f0!we0O2!wa/S7OO:Q1tQ3d!$[u$7PQ7P!zZ$?Q1uQ7PO1S7Qg026hS7R!$LT,HQ2yO1Q2|O4g027hS7SQ7Pf0O2S7T!#zT+28JS7Uf0O1Q!#D]$Q2{!#T&$7VO3O2i2[2b!#Yy$[O2S7WeQ1tQ!tT/7QQ!tG2!yI&mp+01_Q5p!t$&O1Q5rO4S7X!#=M$!yD$!tp%Q!ta,Q!t\&6tQ7XQ6ZO2O3!#JT%!tO$Y!yp5[O4S7Z!yp/]Q6p!yE0!#;\0g029GS7!s1&:!~V%E!#6h'\Q3]O3S7!$6E&!sO$Q7\Q3^O3Q3_O3S7^!#<+%Q3c!#;z4!$5X$f!s632!s65g!#^Z$S7_!#<AC!#6-?!#8{$\O2S7`!{G$!$2p'7a!#:fA!#~BBQ4UQ7`!su+b!su,!s^E!tU-cO8!#7BH!|b/f1!zJ&d!s6'f2O3S7e!s5&2!sE&f!#5f:f0Q2FQ4Nf3fBO4!#5K0!z+%V!si&g!sz&!#5D&ZO2Q6uO3S7h!z05]O4!z,/cQ6o!$&Mf!#;0+3~Q3{O3S7i!$&&LUf0Q1Kf0!#w%,7jO2!v,%!$5#%!$%y0Q1U!ue'`O2S7k!s4'bO2O2!um5cO4eS7l!up-gQ6n!#F8'!s%+Q!#FA+!#FD3!#E\'!#FB&g02:QS7m!s1%;:Q!#?6'n!}#/oO3S7p!}++!$@1'7q!#F07!|w03!#F@%4O2S7rO4S7sO4S7t!}&a!$<9$!#Ed'7u!|wD!#G<l!#G1$76!tK+v!#FL:6O6S7wO7!sF;7O6S7!si$y!u6[!tw?4W!{;$!#4N$[O2S7z!u&+{!tb;8O6S7|O7S7}!tbZ4C!t&;9O6S7~O7S80!t&'g02;cS81!xrV!#G;,!#?+$3~g02<GS82!s:$>!%9o&!#xH$3S83O3!s]'wQ76O3S84O3S85Q7:O3!#63/O6S86O8!s$%!#69F!#FM$i2\4__x!$+?$\!#F[$i2]4__p!#<6$]i2^4__p!#F}$^i2_4__p!sV%_!}~<4;!#G</3O2S87f5O2S88f6O2S89!sD'2f5O2f8O2S8!$bq$UQ1V!sX%;f:O2S8<!#Aj-Q3If4!$+m&RO2S8=O2Q1Kf5!s~%>O2S8?!#Ee%VO3g02<jS8@!#ayE!#G=4\!#GC$!s+$]!s+$^!s+$_f0Q4IQ35Q3SQ3G!#G^4p,2mcfZf\fj!$/B%<!#6J/!$wh$!#97+f!#97%O1S8A!#6J4gO4S8B!#9<-kQ6mQ4PQ2OQ2c!s+$n!#C+'=GS8CQ8C!s=$H!#82+Q1V!#h918D!sJ%g02=eS8EQ2>!#pJ$8F!s[>GO2!#9,+!w'$O!$2D$<S8H!tc8Q!t^%1VQ8D!sc<!#;[%!#H{3!#7>$!#6}'!}1X{!|:2!|/;!z$'!ur+O3Q!yR'f0!x1%i2`7!$I<%!s7$`!u]61V!u]6eQ8Fg02>BS8I!sW$OQ8F!#wR$8J!$,|%2!z~$K!t@%Q8KQ8J!s2%g02>]S8L!wi'Q!$I2>!$I$D!$Gl-!#:WBuQ!#?@'S8M!#3dG!#S#&4H!$0L&9O2S8N!||4;Q!$GA14O6!yM7!z27eS8OQ8E!~v+!#k-$!~n%MO2S8P!#>Z$8Q!s6&RQ!w?,R!w?&S!to$MQ8QO2S8T!to%S8UQ8TQ8S!s5'VQ8LQ!sn+W!#_f:g02?=Q3_!#_9,_Q3]!#?o%!#?q/8X!wt+!#^a\!x$F!#>4'8YQ!#]?0!#RX?9!#E5,!#:P,76Q83O3S8ZQ79O3Q7:!#Ra'S8[!#9oN!y=02!#Y>'UQ1Vf2!#Y+&!#Y%$f2O2S8\!#8N+3!xS%8\O2!xP$O2!#X'C!$NO%!#7K1!$?\$!z>C2O!s2$R!#5i;!z]9S8]e!#873j!#87,^!#874kO4S8_!#87-!#h:'!~Om4C!}zIS8`!}},48!}r5S8a!}u2S8bQ1UQ6uQ7k!#J36lO4eg02?i!uU%O2O6S8cO6!s$/g02@JS8d!s`0!#kV$6TQ6sO3O4S8eeQ8eg02AQS8f!st$!t9-7XO3S8!#m,&6l!s/'!#lF&!#mH'!#n@'!#o5'!#ob'!#pA&Q6T!#l]+O!{c$h!#vK,8if0O4Q!t}/7XQ8iO4S8jeQ8jQ5AQ!$P6-`!$?g&D!%?u$8kO2S8lQ!%U+-T!sX9J!sX&mO2S8nQ1NO3S8o!sU<Q!sU&pO2S8q!%T6-S8r!s\52RO2S8sQ4RO3S8tQ3XO2S8uO2S8v!$RQ$_Q5AQ8oQ8vp+01^!s4$rQ8up+01]!s4$tQ3XfAQ1E!$7/&!t5,!uY$!#[2+`!#[248wQ5wQ6FO1S8xO2!v%18n!se&8wQ6Q!sD4q!sD-`!sD4s!sD-_Q6WQ6SQ32O1O2S8y!sT&3X!$#d&S8zeQ8zeg02B_Q8w!v=&QQ5T!#Ab$CgS8{O2S8|!$1#%8{Q1DQ8xO4Q2QQ!s=0JQ6Q!s=6QQ6`!s=6RQ8yO4Q3bQ8|!#}h+S8}O3S8~eS90Q8~!yh$TQ1WQ3U!$U}7!s%~!s%H4?O1!s$AS9!sGB!s$CS92O1S93O2S94O2S95!#K7%!$f-&Q!sB%6O2S97Q1TQ!s+%!sH/1BQ3LO1S98O2S99O2S9:!sJ34@O2S9;O2S9<!sf4RO2S9=O2S9>!t&69!tu$?O2S9!sk$A!sJ612Q92!uF%BO2S9CO2S9D!sO&!#Ap$3!tl$EQ3UQ38!uL&FO2S9G!sv']!xv$!%Ql&!wN+!%S@$W!vT1HO2S9IO2S9J!t401MO2S9K!th$M!t4&LO2S9M!u+32[O2S9NO2S9OQ1TQ!t}+!w@,!t3$PO2S9Q!uj79O1S9!vZ$SO2S9!sG$!v|6!uB2P!u=/UO2S9VO2S9W!sd,!s2%!sj0DO2S9XO2S9Y!ue/g02DoS9ZQ2HQ2{Q5oQ1VO4S9!uQ$\Q3UQ9[Q!wX%]O2S9^!sc/Q!s^&!$v$$!sc,_O2S9`!sc$_!sc&aO2S9b!sc7|!s^,cO2S9d!s^$c!s^&eO2S9f!s^65x!s^,gO2S9h!s^$g!s^&iO2S9j!s^7y!s^,kO2S9l!s^$k!s^&mO2S9n!s^7z!s^,oO2S9p!s^$o!s^&qO2S9r!s^7!vs-sO2S9t!s^$s!s^&uO2S9v!#9X$9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AQ5AQ1WQ94!#Q5%8`Q8af0Q4`p,1Sp+01ZO3!#@q-!#Bfa!#\r:E!#H_A5Q3uQ!#[o/^O1O3S:B!#HN&:C!#ITJ3~Q3}!#{d%!~I$:D!#Rx&!#OCN1Tf1!#Hr%0!#zu$:EQ!%iF$Q3Uf1!t&$!#Dd4f0Q1W!v{:O4S:FQ5AQ97Q:@Q5AQ4:Q96g02EKS:G!tD$Ug02F9!s1,nO3S:H!z'%:IQ44g02GSg02H!xs$JO4S:K!sz'?Q!s2&:Q:>!t-'9Q:IQ!sO%L!sC$<Q:=!sC';!sC,M!sC$>Q:<!sC'=!sC,N!sC$AQ:;!sC'@!sC,O!sC$DQ::!sC'C!sC,P!sC$GQ:9!s/$EQ9F!y{y!#eSF!$+3':QQ4EO7S:R!#V$N4X!y`YQ!#aA$!~B$Sf!~D$!#;G'7f1!$%$$:U!yf:35p,2spfm!}a~!}aL!#qQ$!}N-VO7S:W!vdI4XQ3}Q!}F`f0!$rc$:XO2S:YQ3UQ:U!}B=34!vZ8O4S:Z!zN$JQ:8!zt$]Q9IQ8b!#qy;3c!$&@7!v{Q!#kO84O6S:[!s[;72!#XpX!$7Y-M!$7Y+:\Q7wO7!%0>0!u<P7x!#7tAi!#rm0:]!#7aWH!u&-^!#lfO;!s+$]!s+$^!s+$!#l:61Tf2Q1Tf!#Ma$Uf1!vE$f4!#M=$Q1Tf6Q3UQ49f!}T$_!#8F$2!tg$!#j|?!#jp9]!$y-&H!%/r,2mcf_!#ZI%8!z`1!z]$MQ:7!s/$KQ9L!zZ/!zTW41!#w>p6~Q:[O7Q72O7S:`!#eJO9!xJ+a!xJX!u{0U!%-R&:!#Ee,3C!#_Q&f4O2S:!&#K$VQ7D!x-If0!#of$!$8A0]f_!$8A2!#~2=!#~/1wQ3`!#}N4:d!#}NF6{O4S:eO4S:f!$Dcp72Q70O7!~u$S:g!~t{z!#9/1hO7S:i!t<[|Q:CO7S:j!#fqL!#9p,S:k!#yBR!#3`M!#>2%Tf3Q7A!z='l!#3X$1Uf3!#Du%S:mQ1Tf8!#E<%2Q4^O2!sB+n!{=$Kf3!se%o!#;&0!#x&B!#4281WQ34!{<$D!$@\5_fm!#F3$:!#475OQ:6!#Cd&N!#Cd&!#C~&5Q!#Cm%QQ:4!sL'P!sL0TQ:3!s@'S!s@0<Q:2Q!#ET%WQ:1!sL'V!#Dr+p!sO'0!sO,9~Q!s>&YQ9}!s['X!t%0^Q9|!s/$\Q9]Q!#H0&Q:HQ9[O4!sN,bQ9{!s/$`Q9a!sN1_!sN/fQ9z!s/$dQ9e!sN1c!sN/jQ9y!s/$hQ9i!sN1g!sN/nQ9x!s/$lQ9m!sN1k!sN/rQ9w!s/$pQ9q!sN1o!sN/vQ3X!s/$tQ9u!sN1s!sN'!#cD+!s$;S:q!s?9!#Ri-g02H_S:r!#cw%a!#cw4:sQ6FO2S:t!%#6$:t!{%$O2!#SX/:rQ:sQ6GO2S:!%+Z%:u!sO>HO2S:v!sO&v!sO>IO2S:w!sO&wQ98!sO;JO2S:!%,$%:xQ4@!sO;KO2S:y!sO&y!$Hq%!sO7LO2S:z!sO&zQ9?!sO;MO2S:!%,N%:{Q9B!sO;NO2S:|!sO&|!ul>OO2S:}!sO&}!#A{$!sO8PO2S:!%,t%:~!sx=2zQ6PO1S;0O2S;1!sW%;1Q2[!sW=;0O1S;2O2S;3!sW&3!uS=2zQ;2O1S;4O2S;!%,S%;5!u2=2zQ;4O1S;6O2S;7!sW&7Q9R!sW>6O1S;8O2S;9!sW&9!xY=2zQ;8O1S;:O2S;;!sW&;Q9U!sW>:O1S;<O2S;=!sW&=!t0A<O1S;>O2S;?!sW&?!t0A>O1S;@O2S;A!sW&AQ1D!sW>@O1S;BO2S;C!sW&C!wNABO1S;DO2S;E!sW&E!sWADO1S;FO2S;G!sW&G!sWAFO1S;HO2S;I!sW&I!sWAHO1S;JO2S;K!sW&K!sWAJO1S;LO2S;M!sW&M!sWALO1S;NO2S;O!sW&O!sW'!#pE+!s$QS;PeQ;Peg02Ic!t6$QQ5Tg02JlS;QQ2!uw$RQ5VQ!s4$Q6FQ93O4S;SQ2QQ!s@0G!s@&T!s@4H!s@&U!s@4IQ98O4S;V!s@4JQ4@O4S;W!s@4KQ1RO4S;X!s@4LQ9?O4S;Y!s@4!vw$4S;Z!s@4N!tj&[!s@4OQ9HO4S;\!s@4P!sZ&]!s@3;0Q2[O4S;^!s@42!tP&_!s@44!t6&`!s@46Q9!u`$a!s@48!v<&b!s@4:Q9UO4S;c!s@4<!sZ&d!s@4>!sZ&e!s@4@Q1DO4S;f!s@4B!uF&g!s@4D!s@&h!s@4F!s@&i!s@4H!s@&j!s@4J!s@&k!s@4L!s@&l!s@4N!s@&mQ3bQ;RO1S;nO3!s$WS;oO2S;peQ;pQ5AQ!$/E,!$Y2+f0O3S;!%E6%;q!#6J%S;!&?7$!%02$!s^6!#nw$!sc%s!sc&s!sc+t!sc%S;u!~:$!#{8$KKS;vQ30f0O2Q;repB0123Q5AQ!sM$!us$vg02Lc!#@n$!sN%t!sN'!#B0$!t^2g02NAS;w!#AV%c!#AV4;x!u[+!#?;%;y!tv&!uX9;wQ;x!uW1!#?K%;z!s_1!#4e$S;{eQ;{eg02OF!tV&b!tV4!xU32{!{7$!s=4!#ro%!sB$!xf&2S;|eS;}Q;|Q5Ag02POS;~!$+Y+;xQ5Vg02QWS<0Q2OQ6XQ2cO4S<1O4S<2Q1TQ!sV4Q!sQ&V!sQ&3O4S<4!sQ@UQ6dQ1B!&Mf$<5Q1mO3S<6!sg&7O4S<8!sgCW!#w90[O1S<9O1S<:O1O1S<;!$x~$<<Q45O4S<=O4S<>!s|OPO1S<?!st%@Q<;O3S<A!st&BO4S<C!stFlQ<@O3S<D!s_&EO4S<F!tUI:O1S<GQ1lO3S<H!sg&IO4S<J!sgH<?O1S<KQ<GO3S<L!sg&MO4S<N!sgE9RQ<KO3S<O!s_&PO4S<Q!tHFmQ9RO3S<R!s_&SO4S<T!s_?<6!sQ&UO4S<V!#w1$<WO2S<!s0$YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`Q5A!}-&!%aG$1mO2S<aO2S<bQ1UQ4QQ4rO2S<c!#kOa!#nAP!$?V$4XQ7<O3S<d!#Ww&<e!$:UI<f!tx&!#nA'1KQ:U!uV&gO2S<h!$:k5<i!#nH,oO3S<j!#U|-S<k!u}c!#mZJY!#xz0!u}$l!u}+m!#mkO:Y!uz$!uw$32O2S<n!xD&o!#me?!uw$p!#Xu11!vo-6tQ;x!$rG$<q!vz&!s~$s!t?&<q!$rM$!t<%tO2eg02R]S<u!s_$XO2eQ2O!tu$K!{<'1O3g02SbS<v!{^02G!sH-S<wO4Q!sm%<wO2!$Bk,101eQ<2eS<xQ5AQ<4Q<_!{M,2yO2S<y!tn&1M!$U|$!tn%z!#hI~!#hI$!#gfQ!$zK&S<{!#gfc:bQ!#gD+F!#gD^_fa!#gDL!#fv,!#fQD!#enD!#dzD!#d[K;Q3uQ!|c-|!#d[~HQ:lQ:mQ:n!}B'o!z9,!#cw~fafop+01\!#cw3!~$6QO2S<}!#[;'!}z%}!tw,O2S<~e!}-&6VO2S=0!}x53O3Q!}s<3O3S=1!}s+=1!}s3S=2eQ<4e!}s$8Q<^!#:B/8PQ<5O2S=3O2S=4!tr&8PQ1m!}~'=5!$mxA!$lq,!$lBD!$kmD!$j#D!$heD!$h'+!#;eL85!#y;%!v/%6O3S=!%1c&S=8!$g/T!s+$\!{<;S=9!vp<4;Q89Q8:Q8<!wq-?!th&:!%HL?!{N7!$eK;S=;!$eNH_!{^$!$eN5S=<!y55!uF32!$t5<3]Q7oO3!#u74==!#u72!s+$7rf2Q!&4R+=>!$st;!vJ$?O4S=@O4S=A!#uVY7x!$&$X!$[%$6Q!%-\+!$q;$7O2S=BO3S=C!%5r%!$&L$JO2S=!#sq'=EQ7|O7S=FO7S=G!#uGZ~Q:hO7S=H!sgZ!$,R9:O6S=I!uwG3wQ74O3S=J!#wo0=KO7S=L!teq;O6S=M!$,>F=!tW,NO7S=O!#35I!#3/&7<!x&%!#;5+=P!#3#Zi2a4__x!%x_$a!#35:i2b4__p!sL%b!|{B1Tf5!#:-&Kf2!%4l$f!#kt$3JO2f6O2O2S=Q!#yA&f5!$57$=RO2S=SQ1Tf:!sd&3!$?n$=T!#y[&=UQ1Tf<Q!#y`%!$`3+S=Vf6O2S=WO2S=X!#9B&?!#9B+!#4eWa!#4k:!s+$b!$/L$!#=J%RQ3!&/~%!&N]+!#4z3!#=X&!#4}%>S=Y!#=aDdO2S=Z!#7$%[!#=d'=Z!uT,O2S=\!#=d&<!v$$]!#=d47!#=d>7O3S=^!#=d+^!#=d4_eQ<8!#=d$>Q<]Q!$W`%!#Q',<;O2S=`O2Q<cO2S=!'/-$UQ!#W5$2S=b!$kx$g02TfS=c!tZ,1HQ=`O1S=dQ5}O4Q45O3S=eO2S=f!$IC%2!$>5m:QQ:VO7S=!#E},!#6iV!#RB0!#=[%!u{$hO3S=!$px'=jQ<m!$>@D!|P%Q:SQ:XO2S=k!w#0:U!t&&lO2S=mQ<o!$>D0!&4[%foO2S=n!#;q0oQ5AQ=bQ=e!vl&!$w@B!un@=hQ3uQ4W!uU&!uK;Q=b!$vf&!s+$`S=pg02UfS=q!xi,=`Q5}!#W;l=j!#VXI=r!#VX+=m!#VB5=sQ!#V41=t!#V4~!#V4,!yi%=i!#Y,$=u!#8@/!uVKv!#V42=l!#5g5!uf-wQ!#U{0S=x!uf%g02W5S=yg02W`S=z!#e5'5}!#4>%!$p[&mO2S={g02X:S=|!#ec%=zg02X_S=}!$OL$Y?S=~!sj+!sb'!&?3%!#7z'>0!y-$m!s?'mO2S>1O<!zya3{Q3uQ7<!zyD{!zy'!%><%`S>2Q1=!}H&=`!&+r$f0O2S>!#~u%>3!w+$`Q=}Q5}O1S>4O2S>5O2O2S>6fOf1g02YaS>7!sm3!ug$8O2S>9!sp$8Q>5O2S>!&DM%!s<+!t-%!%M`$O2S>;g02ZHS><Q>9Q>:!sO32Hf!&6_$3Q1mO1S>=O2S>>O2g02[1S>?Q>9O1Q=|Q!#=U$3U!sY/!s4$Q2HQ>?Q3Uf1!uc%@O1i2c1y!sK$c!sQ%S>A!u&$8!ws&!uA%BQ>5Q>>g02[OS>CQ!#Hg2HQ1K!t>/!s191!%m~&!t%$g02\5!s7%g02\X!$yK$0O2O4O2i2d1m!s]$di2e1n!s1$eS>D!w[$`!tk&=`O2Q>4Q>=g02]<S>E!#mK&!s%$=}Q=}!tZ:;!&Fr&=}f0O!%nS&3S>F!zj&>1O<S>GOBO<O6f0O4S>HQ!wl$]aS>Ip!&d_'>J!&Cd&V!s7&K!s4&3T!#@=0S>Lg02^RS>MQ1RQ1_O2S>NQ9=!sd'!$Hy$!s1$`!sa3O!sK'RO2S>P!~&%_:S>!%gS$_f1O3pB0000i2f2H!#D3$fS>RQ!sS$!sd'!s~/!sF$SQ>IQ1MQ4kO2S>TQ9!u4'!s7%U!s4'l!t_3V!s_$!&hH/>!u~+!&kM'Q>P!v+'P!sh3XQ!v#%3!{g$Y!v#,32!v#+!#Cy2S>Z!uG&!uo%32!uo,!ui'[!ui0!#5z1fS>\!tF&!#4P,]!wL-!$~o'3!u~+!tP1^!tP0!sV&!tU5_!sM'U!tM1`!w8&!vQ%aQ9K!vC,4j!t;3bQ>I!&iF1>!#aj&!&j-+Q!z3,W!sh3d!{u&!#6l3i!$]Gv=iQ!%ex-!#7jAwQ3}Q=u!#;V&7S>e!#CN_4X!tLT!&Pz'O7S>f!#N:H!#5K&!#M5%Q4Z!#CW$>gf!yO%f1Q1KQ>g!ww&h!#82$!&tq$UQ:Uf!{H%f2Q<n!sB%j!y;-!#L5%f0!#9J%>O2S>k!#DB$<O3S>l!#:o$i2g7__sat2!$[k$gi2h!s7&!u1%hi2i!s7&!u<%ii2j!s7&!#gU$ji2k!s7&!uj%ki2l!s7&!$U-$li2m!s7&!#?4$mi2n!s7%3!#<G$ni2o!s7&!%Pj$oi2p!s7&!%]a$pi2q!s7&!tx%qi2r3Hx!sf%rO2i2s2Hx!v{$!%\X$3O8!$C@2Q!#n|$!w/%mO2Q<t!#<B$!#KS&Q!#KN1>mO1g02_^S>nQ37Q32!sc$O1!#K]%!w?%oe!#Mb2<<O4S>p!#N64=!#N6>=O3S>q!#N6'>q!#N63>reQ<>!#N6$CQ<\!#N66@O2S>s!#Bj$=`!#Oz&>t!#N>&@!uv&u!ui:sO1S>v!#N9,>wO2S>x!#N9^!#Mrw!u_$yO3S>!%Ot'>{!#3aF!#Gd+!#NDG!#N95!tI$|O2S>}!w,$l!w,&!}8/Q!#N61>~Q5AQ>uQ>w!#N6f>yQ3uQ=h!#F;B>u!#N61?0Q!#N1->s!#N1o>{!#KYI?1!#N1+>}!#4i3;S?2!#N12?3!#N1~!#N13>z!#N1$?4!#N1V?5!#N12>|!#N1??6!#N12?7Q!#K-->sQ!#J|0>sQ>4O2S?8!~A$?9fOf1Q!#Jo'>s!#HJ$?:!#I~%?!s4$;!#5I$!s<+!so%!#Je'?<Q><Q?:Q?;!sJ3>=O2S?=O2Q>?Q?:!#JK?!#I{'>BQ?8Q?=Q!#Ik^>D!tN$s!#Jq&s!#I+&Q!#H-/?>Q?<Q>JQ>LQ>NQ>OQ>RQ>SQ>TQ>VQ>WQ>XQ>YQ>ZQ>[Q>\Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ!#@|~!#@|5>z!#?VS?4!#?V+??!}1,!#?a]@O2S?@!#?a/?@!#?a$?A!y-%BQ!#?H6Q!#?0&!s+$g!s+$!&u+$i!s+$!}x%k!s+$!sP%m!s+$!#5r$o!s+$!{\%q!s+$r!#M^%!#=ZC!u$$!%{g$Q>m!&Yf'TQ!#:w:?CO1Q!#=]$<;!sf$!#=]0?D!#=]4AO4S?E!#=]4B!#=]>BO3S?F!#=]'?F!#=]3?GeQ<!&Qg$<FQ<[!#=]51lO2S?H!uV&s!#=]&?I!sO'l!uy&J!ud:HO1S?K!#=],?LO2S?M!#=]~!#=]V!u_%NO3S?O!#=]&?P!|BG!#=]c!tI%QO2S?R!w,$|!#=]E?SQ5AQ?JQ?L!#=]f?NQ3uQ>y!#=]B?J!#=]2T!#=]/?H!#=]o?P!#;,JU!#=]+?R!#:u6V!#=]3W!#=]~!#=]3?O!#=]%X!#=]WY!#=]2?Q!#=]@Z!#=]3[!#=]/?H!#=]1?H!#=]%\!~A%]!#=]0?!#_%%?^!#=]&\O2S?_!#=]%^!#=9+?H!#=],`Q><Q?^Q?_!sJ3!#=]$a!#=]%^!#=]L\Q?a!#=]b?HQ?!#`M%Q?H!#=]9bQ?`!#=]~!#=]u?O!#=]TX!#=],c!#=]f!#5#$d!#=]0d!#=]%e!y-%f!#=]~!#=]S!u$%g!#;,$?C!#=],!#:w;g!#=]+@!sf$!#=]1h!#=]4DO4S?i!#=]4E!#=]>EO3S?j!#=]+j!#=]4keQ<F!#=]$JQ<Z!#T<6GO2S?l!uV&H!#=]'m!sO&!$QK$2S?n!ud:lO1S?o!#=]-pO2S?q!#T<~!#T<W!u_$rO3S?s!#=]'t!|BG!#T<d!tI$uO2S?v!w,$Q!#=]FwQ5AQ?nQ?p!#=]grQ3uQ?N!#=]Cn!#=]2x!#=]0l!#=]pt!#;,Jy!#=],v!#:u6z!#=]3{!#=]~!#=]4s!#=]%|!#=]W}!#=]3u!#=]@~!#=]2@0!#=]0l!#=]2l!#=]$@1!~A$@2!#=]1l!#=]$@!#<F$8Q@1O2S@4!#5D$!s<+!so%!#=]'@5Q><Q@3Q@4!sJ3>=O2S@6!#=]$@3!#=]K@1Q@6!#=]clQ?l!#=]&l!#=]8@7Q@5!#=]~!#=]vs!#=]T|!#=]+@8!#T<gGO2S@9!#=]/@9!#=]$@:!y-%;!#T<~!#T<T!u$$<!#;,%g!#=]-!#:w9@<!#=]'1l!sf$!#=]0@=!#=]4HO4S@>!#=]4I!#=]>IO3S@?!#=]'@?!#=]3@@eQ<J!#=]$NQ<Y!#=]6KO2S@A!uV&!#fl&S@B!#=]&K!uy&C!ud:AO1S@D!#=],@EO2S@F!#=]~!#=]W!u_$GO3S@H!#=]&@I!|BG!#=]d!tI$JO2S@K!w,$u!#=]E@LQ5AQ@CQ@E!#=]f@GQ3uQ?r!#=]B@C!#=]1@M!#=]/@A!#=]o@I!#;,I@N!#=]+@K!#:u5@O!#=]2@P!#=]~!#=]3@H!#=]$@Q!#=]V@R!#=]2@J!#=]?@S!#=]3T!#=]/@A!#=]1@A!#=]%U!~A%V!#=]0@A!#=]%W!#=]&UO2S@X!#=]%W!#=9+@A!#=],YQ><Q@WQ@X!sJ3!#=]$Z!#=]%W!#=]LUQ@Z!#=]b@AQ@A!#=]%@A!#=]9[Q@Y!#=]~!#=]u@H!#=]S@Q!#=],\!#=]gKO2S@]!#=]0]!#=]%^!y-%_!#=]~!#=]T!u$$`!#;,$@<!#=],!#:w;`!#T<+G!sf$!#=]1a!#=]4LO4S@b!#=]4M!#=]>MO3S@c!#=]+c!#=]4deQ<N!#=]$QQ<X!#=]59RO2S@e!uV&A!#=]'!%vP$U!$}?%2S@g!ud:eO1S@h!#=]-iO2S@j!#=]~!#=]V!u_%kO3S@!$Zz'@m!|BG!#=]c!tI%nO2S@o!w,$J!#=]FpQ5AQ@gQ@i!#=]gkQ3uQ@G!#=]Cg!#=]2q!#=]0e!#=]p!$}8IS@!$P],@!$|}5S@!$P]3@!$P]~!$P]4@l!#=]%!$P]W@!$P]3@n!#=]@!$P]3@x!#=]0e!#=]2e!#=]%y!~A%z!#=]1e!#=]%{!#=]&yO2S@|!#5D%{!#=9,e!#=],}Q><Q@{Q@|!sJ3!#=]$~!#=]%{!#=]LyQ@~!#=]ceQ@e!#=]&e!#=]8A0Q@}!#=]~!#=]vl!#=]T!$CP,A1!#=]f9RO2SA2!#=]/A2!#=]$A!#;+$A4!#=]~!#=]S!u$%5!#;,%`!#=]-!#:w9A5!#=]+K!%Ud$!#=]/A6!#=]4OO4SA7!#=]4P!#=]>PO3SA8!#=]'A8!#=]3A9eQ<Q!#=]$TQ<W!#=]%!%90$@e!#=J&A!&`b'm!uf&;!uQ9<aO1SA<!#=J,A=O2SA>!#=J~oQ<e!{AG!#<\W<h!v%$n!#<FEA?Q5AQA;QA=!#<Ff7<Q3uQ@k!#<FBA;!#<F1A@!#<F/<aQ5}Q!%;>~!%;>/!#:Q$<d!#:Q$AA!#:QVAB!#:Q2<g!#:Q?AC!#:Q2AD!#:Q/<a!#:Q1<a!#:Q$AE!{H%F!#:Q0<a!#:Q$AG!#9o%AEO2SAH!~8%!s<+!so%!#:Q'AIQ><QAGQAH!sJ3>!{n$J!#:Q$AG!#:QKAEQAJ!#:Qb<aQ<a!#:Q%<a!#:Q9KQAI!#:Q~!#:Qu<d!#:QSAA!#:Q,L!#~FgmO2SAM!#:Q0M!s=&N!y-%O!#:Q~!#:QG!%CW$A!'oR+TQ!#7k;r!#:>'9R!{C%!#:>0P!#:>4RO4SAQ!#:>4S!#:>>SO3SAR!#:>+R!#:>4SeQ<T!#:>$VQ3!#Pu&=4Q=5O2SA!#<|&!%SS$2SAU!uI9=3O1SAV!'3@$!#:6$WO2SAX!#5k'!%3IG!'GA%|O2Q!'$#'SAY!sM:}O2SA!s:2{O2SA[!s:1zO2SA\!'3@&m!s+$n!&h?%_O3SA]O3SA!'I&,A_!t@:~O2SA`!s:&AZQA]!s[-a!s[&AY!}T'O3SAb!%^$$!}_+!%4cD!'%+r7vQ7xO7Q=F!&7PD!'E]V!%2f$!'GI$7zQ4W!'=F+!#<n@!$Ib0O7SAc!upZ7{!%5k$Ad!sg[~Q=K!&:g[4CQ=N!+DeD=8Q=PO7O8SAeO!%?c`!%3Z6!|r;!'#L'87f6!#4H$1U!%2F$!%3K$4O!%3K&SAff7!#4m$gQ1UQ=TQ37f6!$mh$A!$4G$f6f!%xr+UQ32f7O2SAhQ1Uf7!%3y$Ai!sE$f;!t7&5!%3v$Aj!sE&k!tT,Vf5O2SAlQ!%4%$!,9M,f8O2SAmO2SAnQ!#J2-!&oD$6!&tq%Kf7f!$UH$Ao!%2%$ApO2SAq!#97%Ao!#@g+SA!%4_@!s+/!#9;'!s+$!%4kA!%K$%R!%BL'!%4Y=_fafc!%4]1!#:D,:Q5AQAUQAW!#Fbf=6Q!$}kGAU!#Fb2s!#Fb/=3Q2|Q!%DFI!%Cm,!#5DD!%A?D!%@xD!%?[D!%>LP=7Q7>!%>L2At!}htB012_!s+$bSAu!vtCQQ=SQ=UQ!%<u'=:!$uJ$Av!#I,0!{3b!s+$!%<x%SAwQ!%<90!zT&=yQ!%-l,2|O!%-l0!te$xQ!%-g,Q=!$gC$!%-]4>0Q2|Q1R!%-M&!sb$y!%-Mi>!{`Dxf!%-M2Az!%-M,3!#LF1=3Q=}!'j'$A{O2SA|!#4'$}fz!#LN-=3!#LN%~!#LN&|O2SB!+-y%!s<+!sw%!'TS'B1Q><QA~QB0!sJ3!#K:-RO1SB!sV$3O2g02`>QA~QA~Q44p-0QA~O2Q1?!s1%QA~O3eO3!#L}J|QB3!#L}b=3Q=3!%+>&3!t[$!s1%Q=3O3eQA{QB2Q!%,4M>F!y9&AyO<!#Mj,B4QB1!#Mj6M!':W'B5Q9=Q>PQ!%#d$8=!|71SB6!%#d0R!%#_3B7!%%6/!sh0!sF$8!#O&R!#G5<!#G83A`QA!'R7'!sB3!%T$,7oO3SB9!%Sz3O!'Rh3!s+-=?f4!%S`%6O2SB:O4!%T8/B;f1Q6{O4!#Pjv!%P[%!%N=$Z!s5'~!%SZ&8O2SB<!u7$=6O3SB=!#QAS!sy%B=Q7>!#Ei'O7SB>!#CmC!t&@!'K'$!tt%P!&VZ+B?!s}C!&S=r!tu@!'KU$B!#>8&SB@Q7|O7!wq^B<Q!%X-&!%W{+BAQ7~O7!#Ga_I!sd\8Y!u/G76Q3{O3!%U{/!+fcb~!zLT75!tI+O8SBB!#Ixbi2t4__x!sL%t!s+$!#J-H!#YU-!#Gr$2!#Gr'0!#J'%<5O2SBC!#Yj/BC!#:G,D!#6N$f6!#;b$!'9E$SBEQ!#l/'3Cf7O2f9!#K8-7!#K8%6O2SBF!#K;%f:!#Jm,1Vf4O2SBGf!+f--f7O2SB!&Z?$Kf7!%8x,BIf!&H_+Uf6f!&CM$f7Q1Kf6Q4^!u#%!#Ikit!#Ad4f0Q4`!#Iq$!%8e,!%<u&!&`//!%3D%@O2SBJp,1Sf>fkfnfpp+01k!#J&%?!#BK,!#]H_i2u!%2A%!yk%ui2v!s7&!yv%v!s+$!#]j;=\Q1TQ!#[7;[!$F0+m!yE$!#]Z0BK!#]Z46O4SBL!#]Z4U!#]Z>UO3SBM!#]Z'BM!#]Z3BNeQ<Ve!&QG;g02`d!t+1QQ5T!t/%O2SBOQ<1Q2QQBOQ<3!s/'7!s/'=!s/'B!s/'E!s/'I!s/'M!s/'P!s/'S!s/'UQ3bQBOO!+2W9SBPO4SBQeQBQg02amSBRp,2fxQ1zg02c9SBSQ!+0O$;NO1O1SBTQ2QQ!'Oc%!s/$45!s83!s/83bQ2!tV-SBU!s,%VQ2QQ1uQ8{O1Q7SQ8{!'eA$3b!s<'O1O3SBWQ8}Q;oQBPp+01dQ5nQ5o!&8R-Q20!+?n-g02dLSBXQ6SQ23O1SBYQ2QQ8{Q5w!#JU%!s4+!+{V%1SBZ!s<&6W!sE,5xO1SB[!s7-yO1SB\!sQ'SQ2UO1SB]!s7-EQ5WO1SB^O1SB_!s?0!+Cq$!'1j&SB`O1SBa!t+-}O1SBb!sZ,5X!t{,vQ5YQ8x!#Bl$8{Q6Q!s/'`!s/'!u9+!+,L$!s4'_Q8x!+0u%2?O1SBcO1!sm,!s>$3EO1SBd!sZ,e!sc,6i!sw+!'j$$SQ5Y!sh1!+W6'SBe!tR85wQ6;O1SBf!s7-<O1SBg!s7-=!sV0>!s40?!s40@!s40A!u-,!w-+!&;<$Bh!u}53J!#7g$i!s?'hQBiQBe!v1212Q2Z!sk%jO1Q3b!zP%3!s$MSBk!s=9lQ2Qg02eUSBmg02f[SBnQ6dQ<5Q2|QBe!&@K$BmQBn!&96%5}QBg!s=29R!s=$f!s=2<KQ5}!v5$:O1!sB3G!sB'9!sB41l!sB'8!s^5@!sB&5~!sB5;!tU$bO4Q3bQBm!vB5SBoQ;BQ!&Bn$!&P/'!&Ov'!&Oe'!&OT'!&OC'!&O2'!&Ny'!&Nh'!&NW'!&NF'!&N5'!&M|'!&Mk'!&MZ'!&MI'!&M8'!&M#'!&Ln'!&L]'!&LL'!&L;'!&L&'!&Kq'!&K`'!&KO'!&K>';m!s/&!&Ep-9B!&Ep<!sB8|!s=85x!s=9y!s=9z!s=9!t]95!tA:}!s=9~!s=860!s=9!u\962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!&SJZ!s$cSBpQ2QQ<0Q6X!s/'V!s/&<6!s/'<!s/'A!s/'D!s/'H!s/'L!s/'O!s/'R!sn,3bQ<0!#5'6q!s/'rQ!#C^'<0O2SBsQ!&I?$!t`%6X!#5q%s!#@]$tQBq!sX&!s%%8{Q2HO2SBuQ;QO2SBvQ8{O2SBwQ5VQ!s4$!s/$uQ;QQ5V!sV%!+Ht$O4!#{@$6Z!t2&w!t2%xO9SByQ8iQ44!&`F$gaSBzQ3d!'X8$2SB!sz%!s9+Q!sU$O4SB|!#^v$B{g02hjSB}Q1zQBSQBTQ45QBVQBWg02ikQ20!#Bw$g02k7SB~Q2HQ5nO2QBPO5SC0Q!'YN&8QB|O3dQ46g02kWSC1Q16f0O!s,$!+rC&?Q16f2O1f1f0!+1w'4pf3!,8Z$p!+;F%3SC!#Mk%!sI,!$>T$!s/$0O2!sc%16f3O1f!%aL%1000SC3QC2!sB&4O1!t$$!sB&g02l5f2!tJ%f0n20!#Ia&12!s-%0i2w2b!#Ky$wi2x2b!'o>$!%WR$eSC4Q!uM4C!+7C$w!s+$!,k9$eSC5f0Q1<Q21Q1HQ20O1SC6!#c:%20!#c:'!+t>$2!uO%Q1<QC6O2O3d!#gS%QSC7f4f3!u&&L!+Y\,Tg02lYSC8!&Y$%e!&ZX4C9g02m^SC:QByO1SC;!w:%T!+hI0g02nbSC<g02ojQ8}g0312O2SC=QC;O2!+gp&C>Q!+lq'!wQ$SC?!'\e%!,Yv%SC!+fu/!tr$325SCA!#M5+C9QByO4!+bB4!,[I1SC!+o_+0Q!'[?$C9g0339SCC!uF&DO2O1g034;SCEQC9!sf%g035BSCF!sK&GO3!+h}%!#TZ&!+^Q$!vj/Q!ve+f!ve6HQ!vX0!v#+!uv+h!uv'I!uv2Q!uq0H!uq:f!uq3J!uq5HQ!ud%QCEQCH!sx'!uR9!+fTIh!tE3K!+cZ$CLQ!+cZ1hf0O2SCMQ!+`O<XQ5YO7SCN!+f$8j!yG%O!+c71CP!u-%O!+`{0!,LQ$!w`2h!w`6Q!w`=COO3SCR!wW@Q!wW/CK!w<5Q!w</Q!w<;!tu0i!tu6SQC;!,=O$!tu1!v=+!,aX%SCT!t~@S!yW:!,b~1SCU!+qf,!uA&S!uA/S!uA9!yOJl!t=3V!yO&W!yO3l!yO%X!u@$!y1:n!y1%Y!y13Z!y1>!w4+k!w46[QC;f3!w451@f6f1O2QCYO3SC\!w1?!t+%l!t+6]!yJ0V!w/+4!w/']!w//]!w/;!ti47!ti$!v1%!,eh%SC^!trEm!tr6_!y>:!,gO1SC`!u5+5!u5'_!u5/_!u57!y<I!#ZK0O5SCa!y<&b!y<220!y<%c!y<>22f!+rI4Cd!y9>!v}/!,$:&21!vw'e!vwD20!vw6f!xk0a!v\+8!v\'f!v\/f!v\9!t;71!t;6g!x4921!vw3h!tV+9!tV'g!tV/g!tV5!x2J4!t93i!x2&j!x234!x2%k!x2?6!x27l!~E?!vF43!vF6m!w[0i!v'+<Q!'tY,24!s`6n!vD/n!vD7!v/35!v/3o!t=+=Q1H!#bg$Cpg036ESCqQ!s%7!sf&=dg037GSCrQ5}!#D+%!vF%5Q2S!v4&3Q>vQ!sH8V!sH+?K!sH9Y!sH,o!sH9\!sH+@D!sH9^!sH,h!sH9`!sH+A<!sH8!'zf$5!-E/%Cs!sV,VQCrQ2|!+SO,Ct!wB+SCu!$'}+!xI%!w22!xI+5!xI6vQBY!xI+v!w9&Bo!xI>6!,8<9>QCpQ!x9C!up66!x4D6!x4D6!x4D6!x4D6!x4D6!x4D6Q!w~2!wn,!~+%ef0O1SCwQCuQC4Q!#Ll'4QCp!#Ld&3!#Ld24!#Ld+pO!#Ld0x!#7`&LQCpO3SCyQ!,Wt$CpQ1=!x'58!x':@f0!x&W8!x&D8!x&D8!x&D8!x&D8!x&D8!x&D8!x&?012<f1Q24f0O6SCz!vx57!vx:?!xK$!vyU7!vyD7!vyD7!vyD7!vyD7!vyD7!vyD7!vy=SC{!-ED%!,BEJ!vS%p,1XO;SC|g038DSC}!sbKHLb!sh,Q=`!t}69!wA&SC~O2SD0f0!$Ad&rQ=s!&{~+p+01F!'kK14PQ;QQ5}Q;Q!$Ce&`!&AC'SD1!$Ci%012!&Pw&=vQ=w!&z&+!s{71UQ>!$]$$SD2eQB~Q1vQD0O2SD3g039NSD4Q5}Q!t~%5O6!tU1!-3}&=`O2SD6Q1UQD!+j0%!tZ2!$,m$!$bsT!$VnV!+w9/w!+w%$D7!$1@K!'qt,O7SD!%Kj+!tZ]!$3m$D7Q=hO3SD9!tZI!s[%9!&bW'!te-!$dZP!wm$:EQ:UO2Q1!&Jm%O2SD!+sM&7BQ!+u&$2!$Tx$D;!&4d$D!%Kj%1KQD<Q1mO!#I{$!$lo4!,q3$!-9j$fy!y{3!t2$4_!&Iu$!z1$!y:%SD=O2eQ1gQD6Q!s2%D3Q!y};d!y}&>!y}%!,b\,!z&8!z,6!+IXD!xQX9Q3uQ!+}z+78O7SD?!yMa!+Io,7!yM'@!yMO@!yM]!s+$Z!ve,!y:&MQD;!yV%2!yV'A!sB&!+J4$7C!yL&B!yL,B!$g=$DC!yO;!s+$Z!yU+3PBL!xH+fx!+ln2gQ!xm%>5!xm0!yN:!-h[$!#5}+!#<]$eg03:^SDD!sD$38Q32Q=`Q>4fg!${kH!wD?!&FN$=!+lqNQ4ZQ>g!v:$!,o^:Q1UQ38!{f$e!tre!&]k$!,qiNUQ>hQ4[!trD>5Q4QO2eO8!wW'ODSDE!#<oJ!#@G/D0O3!#<z%DFQ!#<uO!#A7A:!#A7,SDGp,1XQ>s!sO9V!{O%HO2SDI!#=E'?1Q?2!#=E0G!#=EC>s!#=E,J!#=E,SDK!s~'5Q?6!#=H0G!#=H4?8!#=H%L!#=H'IO2SDMQ!#=C$!t|%N!#=C:>sO2SDOQ1UQDJ!#=Co!#;rp>yO3SDP!#5KNP!#;rc!#;Y1D!&4i$SDQ!#5%+Q!#;OKz!#;O:!&JO&?8!#;O&R!#;O&OQ!s2%DMQ!x1;d!x1&S!x1%!#;Ow!#:^p!x9%T!x9OT!#:^l!#:E5!xB$U!xB,!'El%DV!#:EWy!#:E5S!}`&!#:E1!xD7!#:E$!~},!#:E%Q!#:@/>sQ>4fh!#:@j!&O''!#:@J?@!#:@F>s!#:@g!&Iz$!#:@P?A!#:@F?8!#:@+!wR%ODSDW!#:@MQDGQ>vQDI!#:=+X!#:=S!#:@A;!#TQC;!#TQ,SDYp,1XQ?H!sO9Y!#:b$ZO2SD[!#:b+UQ?V!#:b0H!#:bC?!&kF+SD\!#:b/]!s~'YQ?Z!#:b0H!#:b5!sc%SD^!#:b'[O2SD_!#:b&!t|$`!#:b:?HO2SDaQ1UQD\!#:b~!#:ba?NO3SDb!#5ONb!#:bu1lO2SDc!#5F+c!#:bK{!#:b:!&GT&?!wF&SDd!#:b&aQ!s2%D_Q!x1;d!x1&e!x1%!#:b~!#:bi!x9%f!x9Of!#:b~!xB%g!xB,!&i2%Dh!#:bWz!#:b5e!}`&!#:b1!xD7!#:b$!~},!#:b7?HQ>4fi!#:bj!&L0'!#:bKd!#:bF?H!#:bhX!#:bUe!#:bG\!#:b+!wR%ODSDi!#:bOYQ?KQD[!#:b+j!#:bV!#:eA<!#:eC<!#h8C<!#h8,SDk!#;/$l!sO9!&IH$D!|#$m!#;/+yQ?z!#;/0I!#;/Dl!#;/,n!#;//!,C}&?}Q?~!#;/0I!#;/4@!#eo$SDp!#;/'!}\$q!#;/&!t|$r!#;/;!sE$sQ1UQDn!#;/~!#;/brO3SDt!#5tNt!#NkvGO2SDu!#5k+u!#;/K|!#;/;!&D~%@!#iP%SDv!#;/&sQ!s2%DqQ!x1;d!x1&w!x1%!#;/~!#;/j!x9$x!x9Ox!#Nk~!xB%y!xB,y!#;/%z!#;/W{!#;/5w!}`&!#;/1!xD7!#;/%l!#;/@lQ>4fj!#;/ks!#;/Q@9!#;/Gl!#;/h|!#;/T@:!#;/F@1!#;/+!wR%ODSD{!#;/OkQ?oQDm!#;/+|!#;/Y!#;2A=!#;2C=!#;2C=!#|DC=!#|D,SD}p,1XQ@A!sO9!&%j$D~O2SE!#y`+@NQ@O!#;T0J!#;TC@A!#;T+E!#y`-SE!,@P%Q@RQ@S!#;T0J!#;T5U!#;T$E3!#;T&E0O2SE4!#;T&!t|$!#y^;@AO2SE6Q1UQE1!#;T~!#;Ta@GO3SE7!#6AME7!#;TvKO2SE8!#68'E8!#;TK}!#;T:!&Bu&@U!#;T%E9!#;T%E6Q!s2%E4Q!x1;d!x1&!x{$E1!#;T~!#;Ti!x9%;!x9O;!#;T~!xB%!#}-+E!#}-$SE=!#;TW|!#;T4E!}`'!#;T0!xD8!#;T$!~},!#;T7@AQ>4fk!#;Tj!&GQ'!#;TK]!#;TF@A!#;Tg!&BH$!#;TQ^!#;TGU!#;T'!wR&ODSE>!#;TO}Q@DQE!#vX+E?!#;T\!#;WA>!#;WC>!#;WC>!#;WC>!$8uC>!$8u,SE@!#;y$e!sO9!'h{$EAO2SEB!#;y+rQ@!$6[1K!#;yDe!#;y,C!#;y/D!s~'vQ@!$6^1K!#;y5y!#;y%E!#;y'BO2SEF!#;y%!t|%G!#;y;eO2SE!y}$EC!#;y~!#;ybkO3SEI!#6fNI!#;yu9RO2SEJ!#6]+J!#;yK~!#;y;!&A9&y!#;y&K!#;y&HQ!s2%EFQ!x1;d!x1&L!x1%!#;y~!#;yj!x9$M!x9OM!#;y~!xB%N!xB,N!#;y%O!#;yW}!#;y5L!}`&!#;y1!xD7!#;y%e!#;y@eQ>4fl!#;ykl!#;yQA2!#;yGe!#;yh!$3VUA3!#;yGy!#;y+!wR%ODSEP!#;yNE@Q@hQEB!#;y+Q!#;y_!#;|A?!#;|C?!#;|C?!#;|C?!#;|C?!$MsC?!$Ms,SERp,1XQ<a!sO8!$Mz$SESO2SET!#<F'<fQ!+H{-p+01L!#<FC<a!#<F,U!#<F/!/4w%QABQAC!#<F0L!#<F4AE!#<F%W!#<F'TO2SEX!#<F&!t|$Y!#<F:<aO2SEZQ1UQEU!#<F~!#<Fa7<O3SE[!#73N[!#yxvmO2SE\!#7&+\!#<FJp+01@!#<I:<a!sx%AE!#<I&]!#<I&ZQ!s2%EXQ!x4;d!x4&^!x4%!#<I~!#<I`!-G%P=!#ym~!x7%_!x7,_!s9&`!#<;W~!#<;5^!}U&!#<;1!x67!#<;$!~r,!#<;7<aQ>4fm!#<;j!+Wq'!#<;KM!#<;F<a!#<;g!&BN$!#<;QN!#<;FAE!#<;+!wR%ODSEa!#<;ORQA<QET!#<;+bg03;m!#;j4!#;mA@!#;mC@!#;mC@!#;mC@!#;mC@!#;mC@!$bbC@!$bb,SEcp,1XQ2>!%0m'=3!#;w'!#9HZ!%j9<!,F00!%iz9M!sM$!$[yPTQ4GQ3UQ7j!~u%Q1TQ8NQ:_!#8<8!%cN0!/GV&!z@1!#70L!|-?=7!-O3+!s+%84!+GV+7iO3O3!%r--!#64V1!-4V00!,{-,<5O2!s@&8\!-OH%7j!v@%RO!-OM1!#68&!&1[4!v:1O8SEd!}>Pc!$ic'58O;SEefSfI!}<8!}?BA!$h`&Ef!z~%g!}E9A!$Ri&EhO2SEiO3SEj!}N9A!$?X&EkO2SElO3SEm!}W9A!$'z&EnO2SEoO3SEp!}`9A!#ow&EqO2SErO3SEs!}i9A!#[O'tO2SEuO3SEv!}r9A!#FZ'wO2SExO3SEy!vz'SEzQ45f9f0Q5Ag03=ISE{Q1zQEz!+;A%EfO5SE|Q1TQ!s@+!'lP$EhO5SE}!s@0!'V3$EkO5SE~!s@1l!s@$nO5SF0!s@0!'%Q$EqO5SF1!s@1e!s@$tO5SF2!s=,!&V'$EwO5SF3O2SF4O2SF5O2SF6O2SF7O2SF8g03>KSF9!s[$y!uD+Q=3QCtQ!s>&v!s>,<aQEx!s>'s!s>,@eQEu!s>'p!s>-AQEr!s>'m!s>,?lQEo!s>'j!s>-HQEl!s>'g!s>,>sQEig03?YSF:!{-'`!sF,!#<]c=iQ4U!$`>O!~z$>gQ>gO!/Py>!ti&!$r75NO3SF;!sR/SF!-;|&!$qi5!sU$=!t%0D2eSF>O8QF<QF!&`$&?1Q?2Q!t#3?!#BN+!$\T0Q!sz3LeSF@!#M`&iO2SFA!#M`&hO2SFB!#HR7>5!$W3$FCQ!$W3$=!}1$!#HL2!we>!#G|V!$cH$!$Qz+!sS@!$P[$!xQ+!xSH!uR%hQ?@!#GO$?AQ>gO!#YKBgQ!u}%?!$f%$O2eQFAQFBO6O=!wr1UQ?V!wr4D!wr-!$Md/!wr4^eSFE!wr'lO2SF!#gt'kO2SFGO6SFH!wu9?HO2SFI!wu$\!wu~!wu4!$C5+!wuAX!wu^d!wu&e!wuJ!u}$?\!wu,FQFG!wu5yQ?z!wu4J!wu-!$>R/!wu4peSFK!wu'oO2SFL!wu'nO2SFMO6SFN!wu:!xM$!$f+$n!wu~!wu5s!wuI|!wu]@9!#jw%:!wuJ!u}$@1!wu,LQFM!wu4@NQ@O!wu4P!v~,!$-s0!wu3E3eSFQ!wu'rO2SFR!wu'qO2SFSO6SFT!wu9@AO2SFUQ!$%U$!wu~!wu3!#|D+!#f&@Q!wu^]!wu&^!wuJ!u}$@U!wu,RQFS!wu5rQ@s!wu4V!wu-!#vo/!wu4EeSFW!wu'uO2SF!#a9'tO2SFYO6SFZ!wu:eO2SF[!wu$C!wu~!wu5l!wuIu!wu]A2!#_B%3!wuJ!u}$@y!wu,XQFY!wu4<fQ<i!wu4\!wu-!#fF/!wu4WeSF]!wu'xO2SF^!wu'wO2SF_O6SF`!wu9<aO2SFa!wu$U!wu~!wu4!#[z+!#Z[E!wuZM!wu&N!wuJ!u}$AE!wu,^QF_O6O=SFb!wx0=9Q!+wYJ}p+01@p+01N!+w_7Fc!w_&2|Q!#lA'=3!#lA+Fd!#lA-F!w^'AuQAw!+k<S!t[-+02:!&]c71UQA!+#/$SFf!#lx&C!~W$gQD4!%Kd0FhO6SFi!u:1!ys'=3O2SFjQ1UQFd!ys0SF!&|j+!&mzD!&lx'6y!&l-/Fl!sP4[!+zx2!&mS'6wO3!/7M%!sf+m!{B'O3O3SFn!#\0+!&N'$!+zu+=?f3!&M},FoO4SFp!#\UY!&J;\!+v0+Fq!&m9$!&J;\=B!+{\34O2SFr!v?%!&JQ-FsQ7|O7O7SFt!#^[+!%7Wl!#km%6Q74!tI%!-0<'!s^B~Q!-Zi-O7SF!&q@[!03k@Q3|Q3}QFr!t9-v!#o-_!#5]$!#_]-!-ob%wQ!-oE,76Q=BO!&SY'F!&L,I!sb$FwQ7>O3SFx!#6B1O8O8SFy!&L5Z!s+$!,<;6!#`}+TQ88Q1TQAf!+{'%Fz!~u&=T!%A',!&EO$F{!sW$;Q=WO2SF|!sP&DCQ=:!#7h%vQDBO!#pZ-!s+/!#aT1!s+$!&dY5f0!&Ij%!#5u=!#Uy&@p+01B!#5u%:SF}!#8z3j!#5~%!#5+$SF~eQFgQFhO6O=Q5AQE}QF7!#Yv&y!#]Z'!#[V2!s>+!#[V1!s>+!#[V1!s>,!#[V0!s>+!#[V1!s>,!#[V$:QEg!+Dy%!s>%!#=|F!z&@>zQ4U!%%4O?Q2HQ?@Q?@!#[6@F?QF@O8!s-%QFDQ!#T/7?!$mv$SG0!yK$\Q>s!#@S~!#@S%!#XQ$!#T/O!vA+!#@SL?A!#T/-?@!#@SE!u}%?!u}'!#T//!vf%JQ!#Rx7?!$]U$SG1!vf$n!vf~!vf5!#RxN!vfY!#Rx,!vfI!u}$@1!vf,!#Rx+!vf%PQ!#Qi7?!$Lg$SG!t=$E1!vf~!vf4!#QiO!vfZ!#Qi+!vfI!sT%U!vf,!#Qi+!vf%VQ!#PZ7?!$;T$SG3!vf$C!vf~!vf5!#PZN!vfY!#PZ,!vfI!u}$@y!vf,!#PZ+!vf%\Q!#OK7?!$&#$SG4!vf$U!vf~!vf4!#OKO!vfZ!#OK+!vfI!u}$AE!vf,!#OK'G5!vi'cQ!#LA7?8!#LA$G6Q!#LA$!vi/SG7!#LA>!#J{,!#JVD!#H4D!#FfD!#Eua!x/%!#EFI!#E8$!x/-O8O8SG8!#E8|FzQF{Q!#DZ+V!#DZ/UO!#DZaQ!#Cx4!xc%A|!xc&SG9!#Cx2~QF6!#Cx+!#z:&!#Cx2!s>+!#Cx1!s>+!#Cx1!s>,!#Cx0!s>+!#Cx%:QEj!+J|%!s>%!#C`c?OQ4U!%22O!#C`$dQ?d!#C`ADQFEO8!s-%!#?x<\!#?x%:!xQ$nQ?H!#4h~!#4h&X!#?xS!vA+!#4hMe!#?x/d!#4hF!$wh&!u}%!#?x/!vf%!#?x:\!#?x%;Q!#?x$!vf~!vf3!#?xO!vfZ!#?x,!vfH!u}$@U!vf,!#?x+!vf%!#?x:\!#?x%<!vf$C!vf~!vf5!#?xN!vfY!#?x-!vfH!u}$@y!vf,!#?x+!vf%!#?x:\!#?x%=!vf$U!vf~!vf4!#?xO!vfZ!#?x,!vfH!u}$AE!vf,!#?x+>!vi'!#?x:\!#?x%?Q!#?x$!vi/SG@!#?x~!#?x~!#?x7X!#?xS!x/-!#?x$A!#?x~!#?x0h!#?x/g!#?xv!xc$A|!xc&SGB!#?x1F0QF5!#?x,!$:r%!#?x3!s>'!#?x2!s>'!#?x2!s>+!#?x$:QEm!+M#%!s>%!#?`dsQ4U!%6cO?Q2HQ@9Q@9!#?`AJQFKO8!s-%!#;x;@1!#;x%CQ!#;x%l!#4P~!#4P&|!#;xTs!#4PS@:!#;x-@9!#4PF!u}$@U!u}&!#;x/!vf%!#;x9@1!#;x%DQ!#;x%!vf~!vf3!#;xO!vfX!#;x,!vfI!u}$@y!vf,!#;x+!vf%!#;x9@1!#;x%EQ!#;x%!vf~!vf2!#;xP!vfY!#;x+!vfI!u}$AE!vf,!#;x+F!vi'!#;x9@1!#;x%GQ!#;x%!vi-SGH!#;x~!#;x~!#;x7|!#;xTs!#;x1I!#;x~!#;x0z!#;x/y!#;xv!xc$A|!xc&SGJ!#;x21QF4!#;x+!$OR&!#;x2!s>+!#;x1!s>+!#;x%:QEp!+K&%!s>%!#;`c@HQ4U!%6oO!#;`$]Q@]!#;`APQFQO8!s-%!#7x<U!#7x%K!#7x%@A!#48~!#48%!#;3$!#7xO!vA+!#48M^!#7x/]!#48FK!#7x%!u}%!#7x/!vf%!#7x:U!#7x%!%,[$U!vf~!vf4!#7xO!vfZ!#7x,!vfHL!#7x%!vf+!#7x+M!vi'!#7x:U!#7x%N!#7x%!vi/SGO!#7x~!#7x~!#7x6!x/%!#7xO!x/-!#7x$P!#7x~!#7x/E=!#7x-E<!#7xvN!#7x%!xc%SGQ!#7x22QF3!#7x,!$`2%!#7x3!s>'!#7x%:QEs!+E,%!s>%!#7`dlQ4U!%2VO?Q2HQA2QA2!#7`AVQFWO8!s-%!#3x<y!#3x%R!#3x&e!#3x~!#3x&!$C3T!vA+!#3xLA3!#3x-A2!#3xFR!#3x&e!#3x3S!vi'!#3x:y!#3x%T!#3x&!vi-SGU!#3x~!#3x~!#3x7u!#3xTl!#3x1V!#3x~!#3x0O!#3x/N!#3xvT!#3x&!,8_$GW!#3x-!#3o'!$ld&!#3o&:QEv!+>3%!s>%!#3Wc<dQ4U!%%rO!#3W$MQAM!#3WA\QF]O8SGX!s1%!{o<AE!{o&Y!{o&<a!{o/Z!{o~!{o~!{o9!#4K$!{oP!wb+!{o'[!{o~!{o2`!{o0_!{owY!{o&!xc%SG\!{o-!'_t-!&zm%AQEzO2SG]e!+hh&!''-&IQ8mO2SG^!/q0$G_!sD3pO2SG`!/pw/Ga!sK3kO2Q1HQ1V!sF%b!sF2!&v2$4L!&v2$GcO2SGd!sW$!1CY$BcO2O1SGeO3SGf!sc89!26q%GgO2SGhQ1HQBdO1SGiO3SGj!sZ98!sZ&kO2SGl!t?$pO1SGmO3SGn!sZ81BQ14O1!s_&oO2SGpQ1H!'^1$GqO3SGr!s_8<5!sZ&sO2SGt!t;$!2;i'!1hi-!1hu1!s%~!s%62@O1!s$ySGuO1SGv!s6,wO1SGxO3SGy!vP85!2:X%G!zY${!vP1!vG$Gu!t-/|O1SG}O3SG~!x%;<:!x%'H0O2SH1!s{3!tn-H2O1SH3O3SH4!xy<1Q<9O1!s{+5O2SH6!zx-3JO2SH7O1SH8O3SH9!sp<2Q1\!sp-:O2SH;Q1HQ8CQH7!$Z5+O1SH<O3SH=!sq<]!sl+>O2SH?!{s$jO1SH@O3SH!~?32RO2SHBQ1HQ38O1SHCO3SHD!t&93!t&+EO2SHF!2P8%SHGO2SHHO2SHIO2SH!un$KO2SHLO2SHMO2SHNO2SHOO2SHPO2SHQO2SH!tJ$SO2SHTO2SHU!x$<9!tG+VO2SHW!#3V,HX!s\;27!s\+YO2SHZ!}a$FO1SH[O3SH\!v%3^O2SH]!t&/^!sI3!tM$_Q1HQ5XO1SH`O3SH!#5H22!t=$b!sL$YO1SHcO3SHd!sI0\O2SHe!t`$!'gP'HfO3SHgO2SHhO2SHiO2SHjO2SHkO2Q5AQG_QHTQ!1WQ%!%0d%8mO!+ZZ$?!1WT%N!%Ca%<p+02?QG^fAQ8!->_$OQ2PQ8mQ2QQ2NQ!2Ew'Go!s/'!15V&Gz!sJ'!0{|$NQ8k!s/&H!2EH&H!sA'Gc!s/'g!s/'!sS'!2Eu'!2EW'!2EA'H!17,&H5!s/':!s/'>Q3bQ2NO!'h&GSH!'5m&6SHm!vE$aQHS!vE3p!vE2!#:Q+!vL,>QG`fAQ8p!vL-pQ!t-/n!t-$bQHRg03A<SHo!z6,GQ2NeSHpO2SH!0&|&!'1'$A!'1'4Hrg03AZSHsQBlQHp!t/$1!}=$!1y$%ZQ1RQ5!%8-$HtO1SHufEQHpO1SHvQ44Q1=QHuO2SHw!1YO'HqQHuO3SHx!uu&Hu!uk1!{@&!ui%SHyQ!1]K0QHtQ1VQ4Tf}O8Q1@fJQ8kO2f0O6SHzi2y1ApB212y!u}$fQHQQ!ux%!#=H$6tQHrQ!uI%Gc!uI&GefEQGcO1SH{!u,&GeO2SH|O6QGf!tw&Ge!tw/Ge!tr'QH|!uR&Ge!s=$e!te%Gc!te'}!t`-jQHP!t`'h!t`4g!t`'ifEQGgO1SH~!t`'iO2SI0O6QGj!t`'i!t`0i!t`+I0!t`'i!s=$!t`'g!t`&I1!t`-nQHO!t`'l!t`4k!t`'mfEQGkO1SI2!t`'mO2SI3O6QGn!t`'m!t`0m!x6+I4QI!2`v&Gm!s@$!tc'!x+'I5!tc-rQHN!tc'p!tc4o!tc'qfEQGoO1SI6!tc'qO2SI7O6QGr!tc'q!tc0q!vE,7!t`'q!s=$!t`'o!t`'8!t`-yQHM!t`'t!t`4s!|+,B^O1SI9fEQGsO1SI:!th&I9O2SI;!{p+GtQI9O3SI<!tv&I9!tv0x!tv+!'7%,I9QGx!'7%%GwO!'7%0I9!'7%'GxO!'7%-!tA&!sd$!u^,s!u^'=!u^-~QHL!u^'{!u^4z!u^-`O1SI>fEQGzO1SI?!u^'>O2SI@!u^,{QI>O3SIA!u^'>!u^0}!u^8>QG}!u^'|!u^3>!u^,}!u^8>!s}$!u^'z!u^'B!u^,H4QHK!u^&H1!u^3H0!u^-hO1SICfEQH0O1SID!u^'CO2SIE!#50+1QICO3SIF!u^'C!u^/H3!u^8CQH!+F;&H2!u^3C!u^+H3!u^8C!s}$!u^&H0!u^'G!u^-9QHJ!u^'6!u^45!u^&H8fEQH5O1SIH!#7`&8O2SIIO6QH9!#7R&8!uH08!|X,I!u{'8!s=$!t`'5!t`'J!t`-=QHI!t`';!t`4:!t`'<fEQH:O1SIK!t`'<O2SILO6QH=!t`'<!t`0<!t`,L!t`'<!s=$!t`':!t`'M!t`-AQHH!t`'?!t`4>!t`'@fEQH>O1SIN!t`'@O2SIOO6QH!{D'H@!t`0@!t`,O!t`'@!s=$!t`'>!t`'P!t`-DQHG!t`'B!t`32R!t`'CfEQ2RO1SIQ!t`'!zT$RO6QHD!t`'!zF1C!t`,R!t`'C!s=$!t`&2R!t`'S!t`&!#@70HE!#@7/!2qC&!#@2'<QHFfAQHE!#@2+HE!#@2-IT!+6:8!#UJ%5AQHXQHk!uv'W!wX4V!}T,1VO1fEQHVO1SIU!u{&!#?+&2SIVO6QHX!u8'!s>%QHyQIV!ur&!s:'!#?`'eSIW!wa&V!v#'X!wa-\QHj!ti'Z!ti4Y!ti,7!tb$YfEQHYO1SIZ!#3?&YO2SI[!#3?+ZQIYO3SI\!#3?&Y!ww0[!#<4+]!#AD24NQ2FQ!1wS-2!%$R,7^!+N_1!#^v'!%\VE!#];>!0x+%!#]h&SI^!#^_'I^!%\KP?Q2Hf0f1O3Q7e!#\J4!0wg'fO!%Xu1!#5Z&Y!v@$SI_!|_'!v}$`f0!/5&%!w|%^QHi!w|']!|_4^!yg42^O1SIaQ!yW%^!yW6!y;&2^!y;'b!t=-aQHh!t='_!t=4!z~'H`fEQ2!y=$c!}v'`O2SIdO6QHa!}v'`!x}0`!}v,!#No&H`!s=$!}v'VO2SIe!uw2dQHgQ!#J',4vQ2NeSIfO2SIg!tq3If!v0-KQ!0X}%EQ1VQ7!0d6,!0Y,45!wD$hO1SIifEQIfO1SIj!{`'iO2SIk!{`+IgQIiO3SIl!{`'!#FP/Hc!ua+!{]2IhQ5YQ4TQ4P!y^$F!ya+!t|2f0!t{EmQ5YO3i2z1z!t<$zSIn!t#&1VQIn!#=5%5YO2Q2FfUO6Q4NfdO!0h$&!t[$O3e!#KV&2!s|$o!wF-!xw&e!xw4\!xw'ffEQ2\O1SIp!xw'!w_$qO6QHg!xw'f!v<0f!xw,q!xw'f!s=$!xw'\!zY'r!tW%!#6e/2DfI!'rY;eQ2NQ2dfCf1g03B^f1QHlQ2bQ46f0O5O2i2{2H!1ec${!s+$0SIsO8i2|3HBR!t=$|i2}4HBR!#K3$!#Ls$|!s2LW!s+$Qi2~4__rc!s4$~!t8$Wi304HinvpB0130!'EX$n211!xJ$1012!xS&!sT$Q!s+$S!sLCi312HR!sx$1!sxH2!sL'0!sL-123000i321epB2132i334Hsok!s4$3i343Hfb!s3$4i353Hv!s3%5i365Hpins!s5$6i374Hsc!vX$37i384Hsc0!s4$8!1YR9!1\i,!1\]$5iQ!1[H<!/[L$Yi392CZ!ul$9f0O1Q2nQ5PO1!t+$!1[UP\O3SIt!1[U,!s7$u!1[UeItQIuO7SIv!1[Um!0ee,!1SM%!0aT,!1RJ,!1Q:%!1RE-IwQ6pO3SIxO3SIyO3SIzQ!1NN1Iy!#to<QQ3YQ6z!s/'x!#=5+O!+dn9!/9O%!18N24Q7rO4O4SI{!+di%SI!&$RC!0vjWvQ2HQ<9O2SI}!1$12I~!#v=B!%>#WtQ3uQI}!#?H&J0!01`$J!+c]Z71!%?\$!#wo'@O!/B,d!xL5!#@^$3Q!0y]/SJ2Q1TQBGf5O2SJ!0<j$TQ87!00#$3FO2SJ4O2f7O!,%C05!'SI$J!,Jo$f5!,%C&!sI$!1D^$4!sz%6!1H<'A!&~:$!#wh$!s6%!1H1&J6!+ne$J7O2!|A@!#x%<!/PW/4MQ2Fp,!/Ki33fCf\f^!/Kh0Q7IeQ!1I72IxQ!1I2E!|Y'!w,,!/Tu-!|88:eO4f1!%Fv,J8!|$C!{/\J0!0>K$J9!sg+42!yrV!0v907f!yV-:!yF$;f4O2SJ;!s3%Q3UQ=Vf2!xZ%!0^a+f3O2SJ<!#}LM;f0!x:+!2K{,f3fC!%?/%7!x81OO:Q7WeQ7YeQ!1G`/Iw!1G`'!uC-!0>O4!%LO$!1\6$SJ=O3!#Ko:!1FWD!#5#97aO6SJ!+q4C!1Ef-!#4lr!1Ft+J?!0Db$!t9'!u&;cO6SJ!#4GR!yM-7d!yJ-AQ7eQJ;QJ!xwG!xq+!1Fk%fC!/[Y12nQ7gO1e!s/$hO1!0xW3Iw!1FS5!1CsE!$,h5!1Br4!#;N?5Q=?O4!~N$7sO4SJB!~I~Q7!x?$C!yoD!,AOu|O7Q7~O7SJD!#;LZ{Q=IO7SJE!sgZ4CQ=MO7SJ!1#b+!1?J+O!,3vy!yEB!#<b$4!#<b2GQ1TQAlf6O2SJHQJ!0nM&!+s5$5O2SJIf9O2SJJf:O2SJK!sW$hf<O2SJL!sd&>O2SJM!#Pk+Ao!1?/+Q!1?&E!#<EH!/K&E!%`?+!#<f:!%`E$3fC!1?L/@!}}08AeQ!1>u>8HQ8OQ!15m$8UQ8VQ!151,!wB3!14_,!#EOD!}&E!#Cb[8Y!#Cb08[!#CbwJ2Q!#CB$BG!#C0$UQ:o!&8%+5!&8%$:oO!1413!#B:R4I!#<~-!#B:2!xG&9!xG/O4O6Q8]eQ8^eQ8_eQ!10Q2Q!10L:IzO3O4SJNeQJNQ!10G$!106OIwQ!1/e/JO!1/e6JOO4SJPeQJPQ!1%%'95Q:AQ!0m5-!0lE:!0l4-!0k{-!0kj-!0kY-!0kH-!0c{K!#E9:!#Djf!#DK,!#7YQw!s@<!/aP;:\!%c|%!0cu\~!&D>0!0bk$O!/p^h!#7{@J:QJ;!0V6%Tf!,@2%f3!0c/$8O!#Fn&f:!#G#%!,Ox%Uf4!0c+6!}1C!/ZvA!0cD'!#AS$!0cJ06fF!0cN'!%p&/!0cNB!z#~!z#F!0d@u7wO7!#AP%Q!yJ,a!yJh!y8;!,1v1!#SF%f8O2SJRQ1UQ1VQJ6!y#af0!#<a-!#7006fFf]f_!#RD1!#F^C!0d#3I{!/mY34Q6{O4O4SJS!#<E~!#<EA!#3}<!0dh$|O7SJT!t'C!/lj[=I!0ct$JU!yh,k!#E?a!#E9W!#>6'1Tf7QJ4!y{'V!#44$=RO2SJW!/hc$1UQ1Kf4!0c\/JXQ3UQ8>!0cS<!#>^O!#4Y7!/~r,!#Z5;6fF!0cu+>!#4^1!0^=;!0O;%Q!0F7%!0A/&Q<2Q<`Q!00c1<yQ!00E0!#5@~!#5@f!#4],!00b$!#4]~!#4E+7!#4E|8fHf_fa!#4E]!#3{~!#3{+!#3@f!~y-!01e&!~y~!~y<JVQJWQJ!/sx'>!02%A!~M~!~M-8fH!02K+!~M3<~eQ=0eQ!00k6=4Q!00B6!#ZG@!#Ykf!#YLf!#XiD!#XJD!#X',!00F+O!,d{zJY!w+BJGQ!#Wf$JKQJLQJMQAq!ynD!ytC!,dzBJZ!#VsN!#3{%!00q'!#Vs/SJ[!yd8!ua62!,kW/!#a3-!00F$!#A\/6QB:!#A\$\f1Q=@O4SJ]!#a1~!#A$$^!sgZ7~!#@x;E!#_|%_O7SJ`!t-Z=M!,yN$Ja!sgZ!0-T9<O6SJbQ=KO7SJc!t&q=O6Q=NO7SJ!,{S+!0-H+!}%bt!}/Ai3:4__p!sp$3:!zZH!#bH$5!#bH2e!#KL%!,Va$SJff7O2SJgQ1Tf!1zs&1Kf4!,VO%5!#Qg$!,VL'SJh!#Dk$AiO2SJiQ1Tf>QAkO2SJjQ1Tf@QAmO2SJkQAr!~Wjt!~]ApB113:!&BC3!~c/!,y+=!#9p-!~o&BSJl!#9y1=\eQ=]eQ!0,$6=aQ=fQ!0$>-=pQ!/~m4=tQ=!-P\&!/vX$Q>HQ>;!-9pd!#F60!${n1!#45%!13w6:e!#4@$m!#46B!/hz-!#9|9>!#4XZ?!1r50>fO8O8SJn!#z0a>i!#Ly,UQ7Cf4!#Yo&!'+>$3!$0k'!zJ,SJo!zS@!#t#+!/hs'fEfUO7SJ!-Bb-!-:nz>oeQ>peQ!/e56>tQ>xQ!/`K-!/_#7?3Q!/ZM'!/Z#%!/W4i!zC@!yyE!/Uw,!xjd?BQ!x7CQ!ww~!ww,?DeQ?EeQ!/SO6?IQ?MQ!/Ne-!/MA7?WQ!/Hg'!/HA%!/ENi!wwcc!wwnf!ww~!wwPheQ?ieQ!/Ai6?mQ?qQ!/=#-!/;[7?{Q!/7%'!/6[%!/3hi!wwb!/2S,!wwd@;!ww~!wwO@=eQ@>eQ!/0'6@BQ@FQ!/'A-!/%u7@PQ!-}C'!-|u%!-z&i!wwc\!wwn_!ww~!wwPaeQ@beQ!-vE6@fQ@jQ!-q[-!-p77@tQ!-k]'!-k7%!-hDi!wwb!-g/,!wwdA4!ww~!wwOA6eQA7eQ!-d_6A:QA>Q!-a4-!-_h:!-]''!-\]%!-Yji!wwcL!wwnO!ww~!wwPPeQAQeQ!-V@6ATQ!-UP3!#PL8!-S8'!s/&!-SJ'_Q!-S@3!#Wof!#WPD!$9[v~O7QJ_!$#_D!-R^D!-R?[=M!-R?0!-Q8-!#VR{!xjAJeQJg!$9:+JIf!3f1,Kf5Q!-,8'SJqf;!$Ne,AjQ37f!3e2$!$O,$8!#V@%!#{A%!--5%Uf9!1vh&1Tf?!t#&7!#t8-Q1TQ!-,o$BI!--G1!$45+8!-0-'9!#WE&r!-%j$!$Ox&JrQ1!0[z+!#W7I!#WCgf!-Q1+!#W1M!-Q;5B!#3;,!-Q;,!-Oo7!#cDZ!}y~!}y-!#aeD!#aFD!#`dD!#`,,!-P%+!#`,~2bpB013:SJs!w>H!|n&hQJiQJjQJk!zj&Ap!$WY%t!#qEH!z_b!s+$!#^|%SJuQ!#^30Q!-N'$!-MU%!-IF:B5QB6QB7Q!-H:]!#9w9!-hR960O2Q!-Gv+!sJ91O2!-Hl,!$bR<B;!0u$6!s607!-HV%7O2!$#K%!|7B!-FDD!#^k_~!#:LD!-Fo~!-Fo8B@!-D[$!sE;AQ=M!$=7]4CQJb!sd-!-C&-!~7ci3;4__x!sL$3;!~E<!zkDBD!#k8%7!#k80!#k5+8!-BS%3!s4'!s0&!/e2%!$8''9O2f=!#<_-9!#kR%8!#kR+>!#;W&Jff@!#;a,!t/+Kf9Q!-f0+!#<-,f8!sJ&f9Q1Kf8!-BhR!#4%S3;!#4/:!-C$-!#e,$!-C-B!-B|'GfW!-C$4C!#4n,!#H+du!s+$!-Bj>BKeQBLeQ!-@vBQ!-?+$Q!-?#+!,ye%2!->I3!->9%JvQ!-=lSQBXQ!-=_9!-=R4!-=J'!-=B'!-=:'!-=&'!-<h'!-<`/[O1Q!-7^9JwQ!-4x$BpQBrQ!,~G$BxO9SJxQJOQ44Q!,}+3!s@$O4SJyO!,}+%Q!,}#1!v&%!,|\/Jy!,|\$Q!,xr<QC8QC9QC:QJxO1SJz!,xO7QC<QC=QJz!|-$2cO3SJ{Q!,ws3!,nJ09QJx!,_\+!,wS6QCC!tE&|O2!,Z$%!,wI%QCF!sA&}!,wDICHQ!u40J{Q!,vlC!to/!,vQ7!tg-!,vQ&!t_:!$zn8!,v$-!,ut?[Q1pO7SJ~Q!,uHHCQ!ud5!,tyB!ud/!,ty7!ud-Q!ud;!tN'SQJz!,t`,J{Q!,tIC!tN/!,t-7!tN-S!tN9!w+:!,s],!,sQ$J~Q!,r}BC[QJz!,rd,J{Q!,rP@C]!u80!,r77!u8-]!u8;!t<+!,qr?C_!t<0!,q>7!t<-_!t<7!vL:!,pm,!,pa$J~Q!,p8BJ{Q!,oy@Cf!t~0!,o`7!t~-f!t~9!sz2g!sz0!,o+7!sz-g!sz5!ux:!,n[,!,nO$J~Q!,m~KCm!td0!,me4Cn!td/n!td6!,d5%xQCyQCzQ!,[P+C|QDEQDFQDWQDXQDiQDjQD{QD|QE>QE?QEPQEQQEaQEbQEdQ!'qO%!'m_-QE|QF8!%~9+!'kB2!'I20JYQ!$7|PVff!'I<5!$8&0K0Q!%}4'!'Hq'JsQJu!$,TZVff!'H{8!#UK0Ff!%xC'SK1!tS-k!$KF;!#M\1Fm!s/'l!#L~-SK2!#M%1J\f1QFoO4SK3!#Uj~!#Uj&!#K/PFq!#Lp$!sE;sQ=IO7O7SK4!tG+Fy!#UUw!#U7C1TQJJ!s+$q!#]3%K5!#^f+!3Ql+!1%c$K6QAn!%-l-QJ5!,U,$K7!#]Y$Ap!#]l$JtQK!%-SB!#HnM!$N+4!#H_,!'A{A!z~0!'B#&>SK!2F#/Q!'AlQ!''g'K0Q!{S/!''@0!w@9!{5-!z}~!z}-!y~-G8!y~~!y~>K5Q!yS9@O2SK9!yS59!yS{Q!xg2!'&[Q!&pV'!xg3@!xg~!xggA!xg~!xgV1lO2SK:!xg5:!xg~!xg1!&oJP!&aE'!xg3H!xg~!xggI!~P~!~PWGO2SK;!xg5;!xg~!xg1!&`9P!&V4'!xg3O!xg~!xggP!xg~!xgWKO2SK<!xg5<!xg~!xg1!&U$P!&N{'!xg3U!xg~!xggV!xg~!xgV9RO2SK=!xg5=!xg~!xg1!&MoG!&Kj'!x^3Z!x^~!x^g[!#=q~!#=qUmO2SK>!x^5>!x^~!x^1!&J^;!&JQ%!&=O$!&<w$!&<D$!&<#-!&;u%[O1SK?O3SK@!sB-bQGmO3SKAQHgO2SKBO2SKCO2SKDO2SKE!&;>-!&8'-!&7/,!%gf&q!%gf/Jw!&6S+HuQHvQHwO6QHxQHz!uN$!&4qBJw!&4q-QH{Q!&4_&!&3xIJw!&3x-QH~Q!&3f&!&3#IJw!&3#-QI2Q!&2m&!&2'IJw!&2'-QI6Q!&1q&!&12IJw!&12+I9QI:QI;O6QI<Q!&/;IJw!&/;+I>QI?QI@O6QIAQ!&,DIJw!&,D+ICQIDQIEO6QIFQ!&'MIJw!&'M-QIHQ!&';&!&&TIJw!&&T-QIKQ!&&B&!&%[IJw!&%[-QINQ!&%I&!&$bIJw!&$b-QIQQ!&$P&!&#i'!%~rGKE!t-'W!to4!%~r1QIU!%x&%XQ!%}u1KD!sl'Z!sl4!%}u&IYQIZQI[O6Q!%}M-!%}7B!#5u,!$'j&J=!%}:\!%fJWw!3^62!#90AI!#^,[y!%XC0I^!#9nQ!$D{,!%Ws'!%e6%f4O3!#8\E!%W|/Wfffg!%W|0O8QI_eQ!%~l5KC!xs']!zi4!%~l1Q!%~e,!%~C-K@QKB!sl'_!sl4!zO'K?Q!%~<'K?O2SKFO6QK@!yl&K!&,|$!%xC%K?!%xC'KF!#9Y%K?!s=$eQ!%~22KA!%~2+!%}y1Jw!%}y+IiQIjQIkO6Q!%|w-I4!%|d51p!%|d8ImQ1p!ti&zg03CiQ2!3_o$!5$]%KGQ4!1`?%!#;c%!sF$!%vC$Q45O3Q3U!-sP%KH!x=%Q>@!sO,!-x>%!-Pr'SKIQKH!sF,3!52]'!sF%g03D!t,&!-x&8!tz$d!s+$e!tg&KI!yL$d!s+$ef!%hO$!36wbJ@!|NC!3Y~-1!|0J!32?'!&/f$!$0n448!v/$BE!|/:!|%+fXfh!+q/0!&08%QO!4vy$OQ45QKGO3g03De!s6&2O!%Xa+8D!&%S$!xp+<!&%i%1pO2QKG!zT+Q!&%o31p!&%o$!&%eDJw!&%e-QIpQ!&%S&!&$lN!#}Q$eQIs!3,O%!&#wL!&$'5!s+$!&#{%p!&#smp!&#mgpB21!1Y9$!1Y-$!/Mq$!/Mf$3!w2$3!yz$!&#9LIv!&#9Dp!&#3'n10212<1!}2$2111321!|f$2!&rS%!%MI$!4gj?56!4r`7[f!5F}A]f1O!5F}Ie!tT$Yi3<3U2!vM%<i3=3U2!&&]$=i3>3U2!vm%>i3?3U1!|7$3?i3@3U1!y_$3@i3A2U!s?%Ai3B2U!s>%Bi3C4HT2'!s4$Ci3D3HT!t5%Di3E3P!s@&Ei3F2E!t4%Fi3G2V!s2%Gi3H2R!s2%Hi3I3_!5%v$3Ii3J3_!5%p$3J!xu+0!yC9i3K3Hmf!sS$K!yJ7!sS1L3HF!sS%L!sSEM2_H!sR$M!sR?2!sR$N6USTRM!v:%Ni3O!s6%!w1%Oi3P5UWIN!s5%Pi3Q4UPB!s4%Qi3R3US!s3%Ri3S3US!sm%Si3T4Htt!vg%Ti3U3HfP!t`$Ui3V3HfS!s3$V!vCC!vi2!}T?M!v5EW4Hsp'!sT$W!sT=i3X4Hcf!u2%Xi3Y3BLc!s3$Yi3Z3TDl!s3$Z!xb'[2M!uQ%[!tPE\2M!up%\!uJH!upl]3HTL!sS$]!sSE^3Har!sS$^!sSE_3Hsc!sS$_!#5u<i3`1a!vT$`!u$%i3a2HD!s2$a!t2Eb4HPB!w~%b!sTEc3HS!sS%c!xS?d3HL!xR%di3e2P!}z%ei3f2P2!s2$fi3g3P!56l$3gi3h3P!56l$3hi3i3P!56h$3ii3j4regs!s4$jo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma sc_head_cont : forall regs m Y n pl c k mx mn,
  BRm m Y -> SH regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl Y t) i < 65536) ->
  k + 1 < mx -> c = Len Y t (n + 1) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0xb4)) : word) m s6u_rom)
    /\ SJ R n pl (Len Y t (n + 1)) (k + 1) mx mn /\ getr R 19 = zw pl
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof using HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m Y n pl c k mx mn HB HSH Hn Hc Hk Hmx Hmn HdlY C1 Ec. open_br HB. shd HSH. skd HSK.
  pose proof (HdlY (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl Y t) (n + 1) = Len Y t (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  runs_open 40%nat [false; false; false; false; true] [RVal (EApp1 0 (EAdd (EVar 45) (ELit 1)))] (SHP [])
       ltac:(PV n c 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [| split; [reg1 HR Hfr | fr_weak Hfr]].
  unfold SJ. split; [skregs HR Hfr | regs_of HR Hfr].
Qed.

Lemma sc_head_emit : forall regs m Y n pl c k mx mn,
  BRm m Y -> SH regs n pl c k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl Y t) i < 65536) ->
  (mx <= k + 1 \/ c <> Len Y t (n + 1)) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom)
    /\ SU R n pl c (Len Y t (n + 1)) k mx mn
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof using HLb HUB Hcf Hdl Hl15 Hmc Ht.
  ltac2:(KReplay.run1z (kr_t_ScanTree6u ()) [] "#0'Jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g00@`S1>Q!ss&8!sP%?O1S1@pB1!tg$3EAg00LlS1AQ!s%1g00E]g00BES1Bg005JS1C!t[11!tp71!s/11!u&+DO1S1EO1S1FO1!s$,S1GO1S1H!s:/O1S1IQ!t=61Q!sO5JQ!tf91Q1G!sR1O1S1Kp,1Fp,4mem0p,1Sp,1pp,3PBLf7f6O;g00IJf9f6f5f4f3f2f1O7g00:\S1Lg00;7S1Mg00;SS1Nf7O2Q1Mf7p,2mcO2O2Q1LQ1MQ1Nf6O2S1OQ1Mf6!to$1!s%'!v,&PO1S1QO1S1R!s_+Og00mPS1Sf6f5!s<%!se'!uM/!xg$T!uJ,U!se'Q1S!sU,!yf$VO1S1W!sq%A!tk,0O2S1XQ1Sf0g00_CS1Yp,1tO1!u:0g00`VS1Z!x|%ahS1[f?!sN$2f1O3S1\O2Q1SQ1\!wI4!s%5:!wR3!u2%]O1S1^O2O2!zQ%i201ipB1120g00>cS1_Q1Mf9g007kS1`f:!t:$3!ty%g00[?S1ag003LS1bQ1Af;g00K;S1cf>p,1tQ1`f=!sZ-3O!s-$p,3HLbg009Z!y$%!xy/O4!uz$!u}&p,1SO2S1d!s5$`p,1Sg00<1S1eO2S1fg00=9S1g!u{'!xO&h!xe-!xV$iO1S1jO1O2S1kO2O2S1l!t6/g00=VS1mp,1pO1!xk$Q1`Q!s7'!ti&2S1nQ!sf'o!sc$_!sP$fQ!sa2n!u/%O2S1pQ!z{$?=S1qp,1F!u=&!w}-!y?$r!w\$2!s=$!y{$sO3!t0$!s[:!}N/!s2/!z9$t!u}%u!xZ,v!xg+2Q1h!t%A1Q!sU1CQ!#5K$wO3!sZ+!v713O2!uc%xO2S1yO2S1zg00@FS1{Q1=!s%$Lg00ABS1|Q1Bg00CQS1}p,2fxfDg004gS1~Q1;!#3W<!ua2!s+%VO1S20!uY$2!s'$2O1!s$7S23g005hS24O3S25fCg00DRS26O5Q!tV'0Q!tQ?!s5-!t4=7Q!t/%8fCQ26O5!w/$g03FaS29f0fAf@f?Q1cfB!|-'A!|-/f>f=f<O8Q16Q15O1S2:Q1bg00O>S2;g00O^S2<f0g03H4S2=!}<$RZS2>O3S2?Q1b!#9s$3fS2@f2f1O2S2AQ2@fFf!t/$!~G'11r!~G$!~$$i221RpB0122O2f0Q1lQ1z!y7$oQ1yQ!x1-Q!x+$!vO+HQ25fGQ!vc228!s:&!y|%!un$EfDfCQ1cfF!un'E!un0BfAf@O8Q2:Q!u='Q!u/%J!u//!u&,!t}/!tt%LQ1pQ1x!t}>LQ25fK!t}6K!t}3IfHfGQ1cfJ!t}'I!t}0FfEfD!t}8N!t}EpQ1xg00S:!tj$IQ1JQ!#;a>MfLfEO<!|O%T?S2B!s^/fM!sU'fLO8!sK%UJS2CQ1B!sB%f!#6Q$g00VTS2DfLO1!s5%WkS2E!sM'p!sM,Y4S2F!t^-fM!{+&0Z;S2G!s|%Q1e!vN&GfM!~m4Q1<Q1a!v7$@!sl'0O1g00[XS2HQ1?O1S2IO3O1S2J!sQ+fOf1O1Q!s?%!zi'31x!vf$!#3j%!s$'!tJ$!v%1N!v%+M!v%$Q!u|%!s=$fM!#9O$2DfM!uw$Q!ur%N!sV&!sC%!um0N!uW+N!uh3N!uh8!u@/P!u@4!u;5!zi>QQ25fP!zi6P!zi3NfMfLQ1cfO!zi'N!zi0KfJfI!zi8S!ziD!v~2P!v~+O!v~/Q!v~$P!v~+P!v~/Q!sV$P!v~7Q!vm+Q!v~3Q!v~DS!v~H!tq'R!tq$Q!tq+Q!tq/R!tq$Q!tq7R!t`+R!tq3R!tqDT!tqD!xo>UQ25fT!xo6T!xo3RfQfPQ1cfS!xo'R!xo0OfN!{v$!xo5W!xoE!v\$T!v\$S!v\+T!v\/U!v\$T!v\7U!vK+U!v\3U!v\DW!v\F!t\$U!t\/V!t\$U!t\7V!tK+V!t\3V!t\DX!t\B!x8>YQ25fX!x86X!x83VfUfTQ1cfW!x8'V!x80SfRfQ!x88[!x8EDfW!vG/Y!vG$X!vG7Y!v6+Y!vG3Y!vGD[!vGD!tP'Z!tP$Y!tP7Z!t?+Z!tP3Z!tPD\!tP@!wo>]Q25f\!wo6\!wo3ZfYfXQ1cf[!wo'Z!wo0WfVfU!wo8_!woE!v;$\!v;$[!v;7]!v&+]!v;3]!v;D_!v;B!t;3^!t&+^!t;3^!t;D`!t;>!wN>aQ25f`!wN6`!wN3^f]f\Q1cf_!wN'^!wN0[fZfY!wN8c!wNE!u~0`!um+a!u~3a!u~Dc!u~@!sk$b!s|3b!s|Dd!s|<!vz>eQ25fd!vz6d!vz3bfaf`Q1cfc!vz'b!vz0_f^f]!vz8g!vzEGfd!ug3e!ugDg!ug>!si$f!siDh!si:!vP>iQ25fh!vP6h!vP3ffefdQ1cfg!vP'f!vP0cfbfa!vP8k!vPGh!uTDk!uT:g00\:Q1Bfjp,1Sfip,1tfEO6g00]BS2K!sA$Q1`!#YW+8HS2L!#]+&S2MQ1hO2S2NQ1wg00^ES2OQ2Og00^dS2P!#RY$QQ!#]_&Q1ZQ1AQ1[!t9%O2O2O7g00c@Q1Bfk!tS$jg00dHS2RfFO6Q!tR%k!#W1&2LQ2R!#Vz$wQ!t#$!s6$Q!#^M&ebfjQ2R!t#%p,3Hcfg00g:!}h%3mem!yt%!vN0p,2sp!wW$:O1S2SO7Q!#[G'2S!sD$O2S2TQ1M!sQ&kO2S2UO2S2VQ!#X}'g00hLS2W!sJ%2SO2S2XQ2SO3S2Y!zG%!tQ%Q!s=+Z!sd$!#[p&2XO2!t2'p!#[l&2[!sG'n!sG0!u:+!sL%\O2S2]O2S2^O2S2_!zv>pQ25fo!zv6o!zv3mflfkQ1cfn!zv'm!zv0jfifh!zv8r!zvEVQ2_!t8$YQ2^!t}>tQ25fs!t}6s!t}3qfpfoQ1cfr!t}'q!t}0nfmfl!t}8v!t}E!tt%LQ2ZQ2]!t}>xQ25fw!t}6w!t}3uftfsQ1cfv!t}'u!t}0rfqfp!t}8z!t}E!tt%LQ2[Q2\!t}>|Q25f{!t}6{!t}3yfxfwQ1cfz!t}'y!t}0vfuft!t}8~!t}E[Q2\g00hi!}0,1!#bT-!#n['S2`Q!#4/-a!}[$!s7&!sZ-2!#d,31!#c2$2bO1S2cO1S2d!#`22eO2S2fO2S2g!tS'!t<,g00j=S2hQ1wQ!#k_0C!t732!s~2iO2S2j!sy'Y!t{-!#cJ1T!s^1kO2!vg$Ag00jZS2l!u`-hO2Q1NO3S2mO2S2nO2S2oO2g00k:p!#[n+HUBO3!sk%Q2l!#5S$s!sa&g00lE!sR5S!#j|'g00ml!sG9!#4,,g00o8!sL9g010E!sN,11M!sN<2[S2p!sQ-3a!u<<Q!sO'!uA,!#dz$IHS2qp+01F!#L?$!zC&@!s9$Q1~Q15!wt'PO1S2rO1S2s!#eo%t!u@$6gS2up+01CO1!{c%!sk;EO1S2v!sc&wO2Q!s^%A!s^C!tC$x!s^&y!s^+@!s^B!zv%z!s^&{!s^$f~!t;C2!s^&|O1S2}!sc&~!sc%}!sc%!t=:cO1S30!sX%31!tu+BO1O!#WNGp+01HQ25p+01!#g/5!s=,!#3i+p+01Ep+01D!wG$Q1c!tc$!#3u%!sD$!#3x-!t]$!w9$!v^%!#4%5p+01!#gMB{Q!yJ%H!yJ5IQ2t!up+F!w27IQ!xi-D!sH:!xS,C!sH:{!v~1!sH6~!yw3!sE0!wg-E!wg3!sq1J!uI/G!t;7J!uI/E!sH:y!ukAJ!uI/C!sH:~!uk3!sE0!uI-F!uI/!z0AL!z0&K!z09K!z06Ip+01H!v,$!z0&J!z0-I!z03Fp!zd+!z0;!#lXE!ua-L!wX/I!vJ7M!wX/H!sH:y!xDAM!wX/F!sH:~!xf3!sE0!wX-I!wX1!so1N!t}/!uG8N!t}/H!sH:{!uGAN!t}/F!t}4N!t}/J!t},!yUAP!yU&O!yU9O!yU6Mp+01Lp!ys$!yU%N!yU-M!yU3Jp!z1+!yU;R!yUPP!w4/K!vH7Q!w4/!sH;{!vK1!sH6~!xB3!sE0!w4-M!w4/!sm1R!tY/L!t77R!tY/K!sH:~!t{3!sE0!tY-N!tY'!xeAT!xe&S!xe9S!xe6Qp+01Pp!y'$!xe%R!xe-Q!xe3Np!yA+!xe;V!xePT!vh/N!vF7U!vh/!sH;~!w|1!sE2!vh-Q!vh,!sk1V!t5/O!t57V!t5/N!t54V!t5/R!t5%!wuAX!wu&W!wu9W!wu6Up+01Tp!x;$!wu%V!wu-U!wu3Rp!xQ+!wu;Z!wuPX!vD/Q!vD7Y!vD/Q!vD4Y!vD/U!vD'!si1Z!si/R!si4Z!si/V!sE%!w,?\!w,&[!w,9[!w,6Y!ub$p!wK$!w,%Z!w,-Y!w,3Vp!wa+!w,;^!w,P\!ux/T!ux4]!ux/Y!wL7^!#Gb,tO1S32!#G$%3!s^$Q2MO1S34!s_A2Q1DO1S35O1S36!sg&7!tG%,2mc!tG@W!sV&8!t?%!}p9!sT+R!sT&9!sT&!$6o+1!s%1j!#Pf,3:O1S3;O2O1S3<!uBA9O1S3=!t4&>!t4&CQ2dO1S3?O1S3@!sgATO1S3A!sg&B!sg&wO1S3C!s_A4O1S3D!s_&E!wE&zO1S3F!s_A!wB$G!s_&H!u%+11!#Su32!vE4!s%~!s%B3!$B%7!s$qS3IO1S3J!s6,KO1S3L!vnAPO1S3M!vn&N!vn3!ve$3I!t3/OO1S3P!|2C2r!sT%Q!t$&R!t$5!tx/SO1S3T!s{A1!s{+U!s{&V!{~02iO2S3WO1S3X!}yDQ!sp%Y!sp&Z!sp$g02=GS3[Q3Wg00J]S3\!#5$&1S3]!s{AiO1S3^!sv&_!ue,2Q2c!t;%`O1S3a!sl>h!sd&b!{v&XO1S3c!#5=1!tB/3O1!sY&dO2p,2ra!#P+-!s$3!#8_@`!#8_%_!#8_8_!#8_5]p+01\p+01[!#8_%^!#8_,]!tq'!#8_&Zp!#9;'!#8_:b!#8_AE!v%0`Q33O2Q!#7X6aQ!#7:BaQ!#7+@aQ39O2Q!#6A6aQ3>O2Q!#5s6aQ3BO2Q!#5U6aQ3EO2Q!#576aQ3HO2Q!}b7aQ!}L$!}$7aQ!|e$!|F7aQ!|'$!{o7aQ!{T$!{57aQ!zw$!zb7aQ!zT$!zL4aQ!z9J!su1b!weDb!weBb!we=b!we=b!we=b!we=b!we=b!we=b!we=b!we=b!we=b!we=b!we:b!weG!~vAd!~v&c!~v9c!~v6ap+0!~b%_!~v&b!~v-a!~v3^p!#3R'!~v;f!#DWOd!ytDe!ytBe!yt=e!yt=e!yt=e!yt=e!yt=e!yt=e!yt=e!yt=e!yt=e!yt=e!yt:e!ytI!ss1f!wABf!wA=f!wA=f!wA=f!wA=f!wA=f!wA=f!wA=f!wA=f!wA=f!wA=f!wA:f!wAE!~5Ah!~5&g!~59g!~56ep+01dp!~S$!~5%f!~5-e!~53bp!~i+!~5;j!~5Ph!yPBi!yP=i!yP=i!yP=i!yP=i!yP=i!yP=i!yP=i!yP=i!yP=i!yP=i!yP:i!yPG!sq1j!vw=j!vw=j!vw=j!vw=j!vw=j!vw=j!vw=j!vw=j!vw=j!vw=j!vw:j!vwC!}GAl!}G&k!}G9k!}G6ip+01hp!}e$!}G%j!}G-i!}G3fp!}{+!}G;n!}GPl!y-=m!y-=m!y-=m!y-=m!y-=m!y-=m!y-=m!y-=m!y-=m!y-=m!y-:m!y-E!so1n!vZ=n!vZ=n!vZ=n!vZ=n!vZ=n!vZ=n!vZ=n!vZ=n!vZ=n!vZ:n!vZA!|`@20!|`&o!|`9o!|`6mp+01lp!|~$!|`%n!|`-m!|`3jp!}<+!|`:22!|`O20!xi<21!xi<21!xi<21!xi<21!xi<21!xi<21!xi<21!xi<21!xi<21!xi921!xiC!sm12!v==2!v==2!v==2!v==2!v==2!v==2!v==2!v==2!v=:2!v=?!{~A4!{~%23!{~8!s=&!tX%!{~&21p+02!|0$o!{~%22!{~,21!{~3n!|Z,!{~;6!{~P4!xL=5!xL=5!xL=5!xL=5!xL=5!xL=5!xL=5!xL=5!xL:5!xLA!sk16!ux=6!ux=6!ux=6!ux=6!ux=6!ux=6!ux=6!ux:6!ux=!{DA8!{D&7!{D97!{D6!sV$4p!{b$!{D%6!{D-5!{D222p!{x+!{D;:!{DP8!x/=9!x/=9!x/=9!x/=9!x/=9!x/=9!x/=9!x/:9!x/?!si1:!u[=:!u[=:!u[=:!u[=:!u[=:!u[=:!u[::!u[;!zbA<!zb&;!zb9;!zb69p+0!{$'!zb%:!zb-9!zb36p!{>+!zb;>!zbP<!wj==!wj==!wj==!wj==!wj==!wj==!wj:=!wj=!sg1>!u>=>!u>=>!u>=>!u>=>!u>=>!u>:>!u>9!z$A@!z$&?!z$9?!z$6=p+02<p!zF$!z$%>!z$-=!z$3:p!z\+!z$;B!z$P@!wM=A!wM=A!wM=A!wM=A!wM=A!wM:A!wM;!se1B!ty=B!ty=B!ty=B!ty=B!ty:B!ty7!yFAD!yF&C!yF9C!yF6Ap+0!t>%?!yF&B!yF-A!yF3>p!yz+!yF;F!yFPD!w0=E!w0=E!w0=E!w0=E!w0:E!w09!sc1F!t\=F!t\=F!t\=F!t\:F!t\5!xdA!$T9%2!$T982!$T952E!wA$p!y&$!xd%!$T9,2!$T922Bp!y@+!xd;J!xdPH!vk=I!vk=I!vk=I!vk:I!vk7!sa1J!t?=J!t?=J!t?:J!t?3!x&A!$R3%2!$R382!$R352I!v_$p!xH$!x&%!$R3,2!$R322Fp!x^+!x&;!$R3O2L!vN=M!vN=M!vN:M!vN5!s_1N!sz=N!sz:N!sz1!wHA!$O~%2!$O~82!$O~52M!u}$p!wf$!wH%!$O~,2!$O~22Jp!w|+!wH;!$O~O2P!v1=Q!v1:Q!v13!s]1R!s]:R!s]/!vfA!$N#%2!$N#82!$N#52Q!uC$p!w+$!vf%!$N#,2!$N#22Np!wB+!vf;!$N#O2T!ul:U!ul/p+02F!ta&S!ta,S3eQ24g014oS3fp-0!%_n-PeS3gg015KS3hg0167S3ig016cS3j!sI$17LS3kQ1AQ2QO2S3lQ!s?$Q!s:&OQ2P!t4%m!s9'PO2S3nO3S3oO3S3pg0185S3qO2g018aS3rQ3hO1O3S3sg019AS3t!s8$g019aS3u!tF%:?S3vQ1Af2O2S3wf1Q!s5%3O2S3xO4S3yg01;;S3zQ1A!sd$;YS3{g01<=S3|!s;'<hS3}g01=GS3~Q3~g01=gS40g01>GS41Q!sQ&Q3}Q!sG$Q!sB%kS42!sB:?OS43!tt%@:S44!vm$NO2S45g01@]S46g01ADS47!sA$3O2S48O4g01AgS49O7S4:Q!t,9Q!t$$Q48Q46Q!sf&!%`i%2S4;O4Q49O7O7S4<Q2HQ3~O1Q3{!sp9!uR;FjS4=!sB7f5O6S4>!ti@g01BGS4?!tt$;Q!ut&!z++4@O3g01BjS4A!u6'2!sC+B!u6&S4CO7!u6+!tw9!v?B5!v?$?!vK'@O3S4D!t,+E!sdBDQ4AQ!t]-FO7S4GO8O8g01CQ!sa+40O2S4Hg01D3f0f2g01DeS4IQ2;g01E?S4JO2S4KQ1b!s9&_f0f2O2Q4JO3dg01FK!y5%f1O3O4S4Li244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!~y$7i284__x!#3/$8i294__x3!s4$9i2:4__p!sP%:S4M!~K/Q1LQ1XQ1M!tm%O2Q1Lf4Q1SQ1`f3!x//N!sF+!%as$Q1`f2!sG/OO2Q1SQ4O!}B$4PO2!#4u'!#4{&7!s+$8!s+$9!s+$:S4Qf0!%c}&2mcO2S4R!s0$!$z+'p+02U!#6:$,3HmcO6i2;7__arith!v+$;i2<;liafast_de!vP%<!t{0!%1S%p+02T!s}$2Q3eO3S4S!u,&SQ!%g<$g01GN!sP&U!sP%S4T!#6?%T!ug/Uf0!#6w%Ag01HcS4VQ4TQ4UO2!#8]%!sf$Q4UO3O3S4WeQ4Wg03J[!#8m%!sy$!%K~,S4XO2g03KBS4YQ1M!sM%!s;'bS4Z!s8,O2Q!sJ+RQ3eO2Q!sE%!s3&!#;2?[!#;2%Z!#;28Z!#;25Xp+02Wp+02V!uS&Y!#;2,X!u;/[!#9k$!wy$Tp+02S!#;5:]!#;5D!uW$S!vs$g01[dS4\g01\ES4]g01]MS4^Q1B!u+$g01^SS4_!uX$g01_WS4`Q1AQ3gQ1Ap,1S!s0%Q1N!s/`2X!sx'2mc!s:'M!sU;!v=%!s1+V!sE6U!s:6T!s1,SQ3rQ!$vZ$!s$Ig01`4S4a!s0$a;S4b!wv$O1g01bOS4cO4S4dO3S4eg01cSS4fQ2>g01n5g01ngS4gg01fUS4hQ2O!s%~!s%HQO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5Eg01g]S5F!|N+1S5GO2S5HQ5EO4S5IQ3gQ4]Q!wi'mCS5JQ4gQ!wj$ooQ5E!%0?$4hQ!t1%KO2S5LQ5F!$]b$5MO2S5N!s6$NO1O4S5O!sz/Q5Jg0217S5PQ5Pg022?S5QQ5NQ5KO2Q5QQ5H!sc+2S5RO2Q!tq%S!sz/!zn$!}J$k3Q5LQ3GQ2Qg01l;Q2PQ5HO2S5UO4S5V!tK,4Jg03L>S5W!uG$!z'-!v<%XO1S5YO1S5ZO1S5[!tF&\!sQ,!s?%]O1S5^O1S5_O4S5`Q3rQ4]O1O3S5aO3S5bO3S5cO3S5dQ24Q3f!~t$!#EG$Q!#E=%!#Dv%!uZ$eQ!#Dl%!#BlG!#?E&Q4HQ4L!#=V$!#=J$!#=A$!#=9$!~?$Mf0Q1`f0!#6,,5fO2!#;c$!#6g$ZO1!#:r$!#:c$Q1Mg023GS5gQ4dQ5EO2Q!s1&HO2O2eQ!#5W+!s<$IO4eS5hQ4\!w+$eQ5OQ5c!um%p-0!s%+Q!#>A+AQ3gQ3hQ3i!#I</4jO2!s71iO2S5!sK&g02:QS5!s1&;:!sp$wO2S5kQ3mO3Q3nO3S5lO3O3Q3qO2Q!#IX+5m!w<,u!t-$wf!s1+!#I_&]S5n!w@$f4!wb&4O2S5oO4f3Q!sA&O4O4S5p!wu+!#Fq:!#DaB!#C{-5q!#GhX!#F-X4Q1AQ2`O2S5r!yd$!#IB&S5sQ!#H]96O6S5tO7!sF;7O6S5uO7S5v!uA[!u&FSO2S5w!#KV,EO2S5x!u5+y!tm;8O6S5zO7S5{!tm[:!t&;9O6S5|O7S5}!t&'g02;cS5~!u_V?!s++g026ES6!|D$48g02<GS61!v+,1hO2S62!&5[&3O1!{O$63O3!sm'BQ4;O3S64O3S65!s^'wO2S66O3g01K0S67Q45!#O3&6S68O!s$&!#3b@!#Im$!#Ie&=4__x4!s4$=!#Ik$i2>4__p!#B7$>i2?4__p!#J=$?i2@4__p!sV%@!#3$;1S!#Ks$2S69Q1!%PQ'`f3O2S6:f5O2f6O2S6;!sA'S!s:$8O2S6<!#HW'!sU%=f:O2S6>!#Gc$!%T3$Q2hf4Q1gQ1h!vl&?O2S6@Q1`f5f6O2O2S6!vO%!%Ch%2<jS6B!#K'1!s+5!#K=6=!#KC$!s+$>!s+$?!s+$@!#EI'Z!#KT&6CQ2UQ2oQ2f!%R\%!%E~%p,1S!sP%!%04&Np!$gx%2RO<!#7k0!%WT$A!#7a&N!#7l+!#<H'6DO3O1S6E!#7y3OO4S6Fe!#7y,TQ5bg01J5S6GQ2;Q2>Q2;!t4,3[Q3[!s8$A!#9b+Q1Nn010!s#$20000S6H!sJ%g02=eS6I!#IC%!${R,S6J!#Wi$6K!sm<O!#Ol,!w`$O1i2A1b!yg$AS6LQ!tr>1NQ6H!sh6!sc%!#=C%!#=@2!#8K%!#8D'!~:X@Q!|{1!|p;!zb'!ut+O3Q!z4'f0!#Q5&B7!#Q5%!s7$B!u]61N!u]6eQ6IQ4[!w&&Mg02>BS6N!#V5$Q6MQ2>O3!#Qy%6J!#SX&!s7&4[O2!sP'K!sP$!sE%g02>]S6O!t#'!#>:'Q!#A+5!#@z,!#7&j3O6S6PO7S6Q!#Zj+E!#4rG:!#3}&LQ1X!#3t$R!#Vm+!$=@,S6S!#V^,!~A':f0Q6C!}K'2RO3!}</O4O6!w_6!{i$Q6M!|6>T!x%7S6UQ!|B$!#4k$!#ON$6?O2Q2MO2S6V!#8'%W!s6&XQ!xG,X!xG+2M!sh0Y!sh/Y!sh&Z!ua'S6[!sZ&6W!xj,IQ6Z!sX$!xr-S6\Q6OQ!tK+]!xs0!#C{,g02?=Q3n!#D',nQ3l!#C:%!#C</6^!#C<+y!yL[!#`KE!#A8'6_Q4>!#aG-!#=CE8Q4BO3S6`!#a>,!s+$!#=R%;Q63O3Q6`O3Q66O3!t:+a!#<SN!zk1!#_/'MQ1Nf2O2S6b!#;/$c!%Y_$f1!s<%d!#;1+3!xW%6dO2!xT$!{46!#^f/!{@,!#9w3RO5!{MC!{J&X!{J<Q!{J8S6ee!#:Z3SO2Q!#:J&f!#:J3TO4S6g!#:J-VQ5ag024oS6h!sQ+2N!%[s,[p!#\=&O2S6iQ4[Q1`Q6VQ3GO2S6jp!$}X$4Q3fQ4MQ4Qf0Q!#a[6!~S%!#a[&!v2/!#O\+!{a&!#Ob2y!#OXI!ya%!#CD&3GO2O3S6kQ67!z'14Q62O3!z3&66Q4DO3!z'+!y~M!yu-!#A`00!yU-3GO2!s@&6d!#Uc$!%`Y$5fO2!#_F%!yj2f0!#@U4!#6'0S6lO:Q1{Q3t!&9o$6mQ6m!#vv&>Q6mO1S6ng026hS6o!xG&[!%-P$Q6Y!v:%1Q2QO4g027hS6pQ6mf0O2S6q!#df+28JS6rf0O1Q!#]=$ZQ2PQ6J!vM$2i2C2bs!v&$CO2S6seQ1{Q!tY/6nQ!tL45gQ!#a<$\Q!#a7~!#a7MY!s1,W!sE6!#aK=p!#aB$!#a7PQ4aO3!vn'O1Q4cO4S6tQ5L!yE&!w_&Q!wP,Q!wK&5gQ6tQ5UO2O3!#e`%!w@$u!~H4VO4S6v!~H/!#Yo'!#l@$!#36%_O2S6w!s4'\O2S6x!#W^5`O4eg02?i!st%O2S6yO6!s$'g02@JS6z!sY/!#\6$5IQ5dO3O4S6{eQ6{g02AQS6|!sm$!t1'[Q6tO3S6}!s['`!s/'!#\}&!#]W&Q!#^\'5I!#\6+!s$%S6~O3S70f0O4Q!tZ+[Q6tQ70O4S71eQ71g01XgS7!%iU$!#}%&]Q33O2S73!%1f62]Q37O2S74!$~4-S75!sN68O2S76!$sM+S77!sL69O2S78Q3<O3S79!sG6>O2S7:Q3@O3S7;!sG6BO2S7<Q3CO3S7=!sG6EO2S7>Q3FO3S7?!sG6HO2S7@Q3LO3S7A!sG6NO2S7BQ3PO3S7C!sG6RO2S7DQ3TO3S7E!sG6VO2S7FQ3XO3S7G!sG6ZO2S7HQ3]O3S7I!sG6_O2S7JQ3aO3S7K!sG6bO2S7LQ3cO3S7M!sG52tO2S7N!%HG$2Z!wY%O!sN6wO2S7P!sN&X!sN%Q!sN6yO2S7R!sN&W!sN%S!sN6{O2S7T!sN&V!sN%U!sN6~O2S7V!sN&U!sN%WQ3fO2S7XO2S7YO2S7!vG$[O2S7\O2S7]O2S7^O2S7!v?$`O2S7aO2S7!v,$cO2S7dO2S7eO2S7!sq$gO2S7hO2flQ72Q75Q7hfh!s1$7Q7gfd!s1$9Q7ff`!s1$;Q7ef\!s1$=Q7dfX!s1$?Q7cfT!s1$AQ7bfP!s1$CQ7afL!s1$EQ7`fH!s1$GQ7_fD!s1$IQ7^f@!s1$KQ7]f<!s1$MQ7\f8!s1$OQ7[p+01A!s4$QQ7Zf|!s1$SQ7Yfx!s1$UQ7Xft!s1$WQ3ffpQ24O!s$H!w<,73Q2u!#9v+]!#9v~!#9vNZ!s1,X!sE6!#:2=!yL$!#9v^[!#9v&7iQ5KO2O!%%2/74!vO&7iQ4hQ5@O1S7j!sL46!sL,!#Y#'!sI28!so-g!sr$7O1S7kQ5FQ3;O1O2S7l!s\4:!t#03?O1S7m!sL4<!sL-M!sD4>!sj02zO1S7n!sL4@!t81KO1S7o!sL4B!sL1OO1S7p!sL4D!sL1SO1S7q!sL4F!v00!v$%2i!v$%r!sT4H!sz-PQ7r!t$$!%Ix%!sY$s!sY4J!tU1`O1S7t!sL4L!xP1!w%$u!sL4N!sr-E!sD4P!sj1XO1S7v!sL4R!sj-[!sD4T!sD-_!sD4V!t002OQ5^O1S7wO1S7x!sT&3!#Gv$!s$DS7yeQ7yeg02B_Q7i!~i%3gg01ZdS7z!#Fw$CgS7{O2S7|g01[DS7}Q1AQ7{Q32Q5KO4Q3gQ7|Q!s=,6Q7j!s=51W!#w,+!sB4RQ7l!sp6=Q7m!s=6AQ5M!s=6DQ7n!s=6GQ7o!s=6MQ7p!s=6QQ7q!s=6UQ7r!s=6YQ7s!s=6^Q7t!u\6hQ7u!s=52sQ5E!s=6vQ7v!s=6xQ5[!s=6zQ5_!s=6}Q7xO4Q3rQ7|O!#5nIS7~O3S80eS81Q80Q7!$3f$dQ1S!%]q'2!s%~!s%T]O1!s$AS82!sIC!s$AS83O1S84O2S85O2S86!v1$!$6t'NO2S87!&0e%!sM%8O2S89Q1LQ8!#nG&!sH+3AO2S8:O2S8;!sB31^O2S8<O2S8=!sB4hO2S8>O2S8?!sB4CQ82O1S8@O2S8!t/$B!sJ612Q8!$'F$8CO2S8DO2S8E!uD02XO2S8FQ1SQ2X!uD&GO2S8H!sM&4R!xy$2mc!xz11Q11Q2|!vW1IO2S8JO2S8K!t41MO2S8L!t4$M!t4&!s9$N!vL40O2S8OO2S8P!s?$!t}0!#=R$2S8QQ!#Uw$[Q!tB%RO2S8S!sQ3YO2S8T!sQ&YQ3=O2S8UO2S8V!t&$=!sW3!v'$W!sW&X!ug335!ub/!sR$!t0$Z!ss9WO2S8[!ss&WQ!sW%\O2S8]!sQ3VO2S8^!sQ&VQ1!sa$_O2S8`!sQ/g02DoS8aQ1AQ2PQ4aQ1NO4S8bO2S8cQ1SQ8bQ!xY%dO2S8e!sc/Q!s^&!$L5$!sc,fO2S8g!sc$f!sc&!z8$i!sc7Q!s^,jO2S8k!s^$j!s^&lO2S8m!s^64i!s^,nO2S8o!s^$n!s^&pO2S8q!s^7j!s^,rO2S8s!s^$r!s^&tO2S8u!s^7k!s^,vO2S8w!s^$v!s^&xO2S8y!s^7l!s^,zO2S8{!s^$z!s^&|O2S8}!#Kn$8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HQ72Q1dQ85!#pWa!#ou-:!#ouHS9I!t=&!#on&f!ux$J!#oa4S9K!$G/%!'%';!s+%uO!#7'29LO2Q1kO2!#aB&K!#aB0!#sGx6P!#l?J4Q1AQ9LO2S9MO3Q46Q!$&Y$!$&N%jO1O3S9N!#l9&9O!#mJK8Q4!$'H&8!yb$P!#x^&!#t\Pf1!w@%f0Q!vk+O2Q1Sf1!t#$!#tX71d!w6:O4S9QQ72Q89Q9G!s/$7Q88g02EKS9R!tA$Mg02F9!s1,nO3S9S!|^%9TQ4Ig02GSg02H!{q$UO4S9V!sz'FQ!s2&;Q9E!t-':Q9TQ!sO%W!s:$=Q9D!sC'<!sC,X!s:$?Q9C!sC'>!sC,Y!s:$BQ9B!sC'A!sC,Z!s:$EQ9A!sC'D!sC,[!s:$HQ9@!s/$FQ8G!#zWy!y$?!$4?%8!#kp&6P!ybL5Q46g01KW!yp&5wO3S9\!ygYQ!$/h$0O2f1O!'54$NQ2Wf1!$66$9]!yj:2U!&Xq$+01_!}{~!}{M8Q46Q!}R+!vkK9\Q4AQ!}D`f0!}<,Q9]!}==2T!vQ;O4S9^!zL$KQ9?Q72Q4RQ8J!#sS%9IQ!#6q$SQ1`!#C<+!#v>%!&Rd'!s@$!#tB%!#pp09_!$B4;3s!$@o6!$@C'S9`!{c[!$'984O6S9a!s[<>!#}eXB!|Z$!$>+$kO2S9b!#7I'cQ5tO7!y#0!u?Q5uQ4F!#86WIO2!tU+d!$;bO:!s+$>!s+$?!s+$!$;67Lf2Q1Lf!#V\$Mf1!us$f4!#Ur$Q1Lf6Q1SQ6Sf2O2S9e!#8v$2!tg$!$9q?!$9e84RQ2mQ2jQ2g!#{S+!z2$+01Q!z7&8!{=1!{:$NQ9>!s/$LQ8M!zH/!zB5!z,F!$GHE!#6S&S9f!$GH~!$GH1!$G=%!$Hm'9gQ9aO7!$,0N5Q46Q6`!sh+h!yLX!y:0S!'K[%!#G?+2`f2O2f3!yA%!#8@%1`f!s9$S9i!y3If0!$?Q$!#}u21O!x}$!$%L6!$C98!$O815iQ3o!$NG49j!$NGA!#4b&f3Q3x!$N82!#4rZ!#4T<!#4=Ke!~c-kO7Q5t!#48_!z?@x!#;I/S9l!t9]zQ!#F[L6`!#<2/S9m!$J%R!#5KN!#@C$Lf3!#5I%eO2!{0'Lf6Q1Mf3!#<~'Lf8!#GU%2!#GU1Q1`f3f4O2S9n!#=H0!$H`B!$HZ9dQ2T!{x$a!$HK7!&FG$_!#HR$:!#5{5PQ9=!#F'&O!#F'+o!#FH&<Q!#F7%SQ9;!s/$QQ8R!#>`2Mp+02]!$J0%!s2%+02U!#>N2p!}G5!}JCp!}J6q!$<Ue!#>0;5t!#>JX;!{k$!#>?+rQ5u!#>?`z!#EPF!#8F,s!t9]|!#Q`GBQ4@O3Q4A!$?i,9!#3^-!#?U$!}8gi2D4__p5!s4$D!yG<!#?l%f!#z@$Mf2!#Bf%u!'_S$!}B%7!}h$!$wd+9Q1SQ4N!}<%v!#@+$3!#a2$9w!}F_!s+$D!#@A$!#_u']O2S9x!#@Q<!|9$!}]$2U!#@[%;!}^6VQ9:!s/$TQ8U!}58[Q1R!}3%!$wk$!#M4~!#M4P!$Zh%R!#:1'!#FUV3=!se,!#MDYR!#WZ+3=!#MC98Q!v`;O4S9y!wI$=Q99Q!#U}%ZQ98!s/$WQ8Y!#MO3p!$BS&YO2S9z!s5+S!#5p2{!$KE2!#M74!#?T/2Q3wO4!#MI0|!#FB`!$c&$DO2S9}!w|-UO2S9~!~M':0!#3iY9a!xYG9}!y8^8X!#A&+:1!#FAQ!#3\+Mf1Q!'kG%f3!yD$!#3A&Sf2!#k@$:!#F%A!%'7'+02Z!}J%Y!xj+R!xo%5!~C6=Q97!yo']Q96!s/$[Q8\!$Hm/!#K~-|!$Pu|!wR+S:3!sVA9}!#Lm/!x&/!#g,H8!wB'LQ9J!w9%0!w9$!#g-58!$rd%!vs+S!#5?6Q!#5<X!#4zD!{q+!uZ+:1!uZC!ym&0!ym&Sf1!y]$!uQ/!uK%!uF$RO2!~z0:4!y4&`Q95!s/$^Q8_!#3q7XQ1W!z,%Xp+02Q!#8Q~!#8QN!$ls'W!}X-5!vb/5!#7zUSf0Q!'u`&Sf1!ur%!#7z7W!v1;!vx&eQ9!s/%cQ8dQ!#hO&Q9SQ8bO4Q9U!sN&iQ93!s/$gQ8h!sN1f!sN/mQ92!s/$kQ8l!sN1j!sN/qQ91!s/$oQ8p!sN1n!sN/uQ90!s/$sQ8t!sN1r!sN/yQ8~!s/$wQ8x!sN1v!sN/}Q3f!s/${Q8|!sN1z!sN'!$=r4S:6O4!s$G!#uc-g02H_S:7!$>/%^!$>/~!$>/N[!s1,Y!sE6!$>C=p!$>:$!$>/\\!$>/&:8Q57O2S:9!#P&$:9Q84!#E|%!#yD+:7Q:8Q58O2S::!sO&:!sO>9O2S:;!sO&;!sO>:O2S:<!sO&<Q3A!sO;;O2S:=!sO&=!%=]%!sO7<O2S:>!sO&>Q1h!sO;=O2S:?!sO&?Q8@!sO;>O2S:@!sO&@Q8C!sO;?O2S:A!sO&A!ul>@O2S:B!sO&B!#d\$!sO8AO2S:C!sO&C!sx>BO2S:D!sO&DQ30!sO;CO2S:E!sO&E!uC>DO2S:F!sO&F!tr>XO2S:G!sO&G!#GJ$!sO8YO2S:H!sO&H!x1>ZO2S:I!sO&I!#B2$!sO8]O2S:J!sO&J!sx>^O2S:K!sO&K!sx=7wO2S:L!sO&L!#8%'!sO42OQ7wO1S:MO2S:N!sW&N!vn=2OQ:MO1S:OO2S:P!sW&P!sWAOO1S:QO2S:R!sW&R!sWAQO1S:SO2S:T!sW&T!sWASO1S:UO2S:V!sW&V!sWAUO1S:WO2S:X!sW&X!sWAWO1S:!xi$Z!sW&Z!sW'!$C1J!s$3S:[eQ:[eg02IcQ:8Q3gQ7zg02JlS:\Q1!|D$]Q7}Q!s4$Q57Q84O4S:^Q3gQ!s@08!s@&_!s@49!s@&`!s@4:Q3AO4S:a!s@4;Q1^O4S:b!s@4<Q1hO4S:c!s@4=Q8@O4S:d!s@4>Q8CO4S:e!s@4?!tj&f!s@4@Q8IO4S:g!s@4A!sZ&h!s@4BQ30O4S:i!s@4C!tP&j!s@4D!t6&k!s@4XQ3=O4S:l!s@4Y!v<&m!s@4ZQ8XO4S:n!s@4]!sZ&o!s@4^!sZ&p!s@37wQ1WO4S:q!s@3:M!uF&r!s@4O!s@&s!s@4Q!s@&t!s@4S!s@&u!s@4U!s@&v!s@4W!s@&w!s@4Y!s@&xQ3rQ:]O1S:y!#=jD!s$7S:zO2S:{eQ:{Q7!+<Q/!#><%^Q2Pf0O3S:|!}J&|!#6;%S:}pB!'an$L!s_9!$;u$!sd%~!sd&~!sd';!#Fu$3S;1!~<$!$M[$KKS;2!$sH%^!$sH$f0O2Q:}epB0123Q72Q!sX$Q1AQ;2g02Lc!sS$!t7$2Q;0!sO'2!#Cc+!tk,g02NAS;3!#Cf%`!#Cf~!#CfN]!s1,[!sE6Z!s:6!$nB,X!#Cf^^!#Cf&;4!xZ';5!wt%;5Q!+@i'!xW6;3Q;4!xU0;6!s_&6!s_1!#7e$S;7eQ;7eg02OF!wH&_!wH~!wHP\!s1,!w4>!s:0!%Tu,W!wH_]!wH&Q!~G22PQ1^!s=6!$E]%!sB$!~X&2S;8eS;9Q;8Q72g02PO!$o5%_Q;4Q7}g02QWS;:!%b]$im!%NR%1sO3S;;Q2>O4S;<O4S;=!#N+%!xR%!%-K-]!%-K,;>!$t#$2S;?!sQ$`Q;>!'WK%gQ1h!$5-$;@O2S;A!#zw>1AQ!%Iu,!%I2D!%H]D!%FdD!%E?D!%D]+!$#rGk!#U}&;B!%C$T!s+$!%Bx%!s+$!#x'FAQ69Q6;Q6<Q6>!wr,6!%$S%!#wO8!#m5<!%A7D_!%A7&;!%A7B_!#wo'Sp!&jS%2W!%A71!#vW6!uW3!s%%!%QA8k!%QA'!%Q6&Q5!s+%k!%4\$!%Pw$!#w44;D!#hw8of2!#hk+!$%j95!%Q-%6O2S;E!$%ti5z!#c{X!%ph&!%,i+!#`G$4O2S;F!#3i$!$&='i!#]_+;GQ5|!#x6]!$9h9:O6S;HQ!$&']!t#:;O6S;I!#x?I!$Jn&!$'d+;J!t_s<O6S;K!#sOG!wX%7O2S;L!t_+M!t_s=O6S;N!v@G;L!#{Y';F!t_+!$MuL!%5D01sO2!$N}2;!%<0+;PO8!#5cZi2E4__x!#|>$Ei2F4__x!sT%F!#6#;B012Di2G4__p!sR%G!#3hG!$/7$!#@c$`f!%6'%!$=v$!|H$f7!s1$!#|y$Mf6!+Wc&;QQ1Lf;!s^&3!$/a-S;RQ1Lf=Q1Mf3!%Qc$Q1Lf?Q!$/y$7!$E0+f8!sC%!%C}+f5!#<U$1`f6!tI%S;!'o0%;@!#8#?!#8,BE!s+$F!#89:!s+$D!s+$G!#~T1_O2S;T!$15&nQ2g!'}/%!#~\-!#8W8!#8R+Mp+02W!#~s%A!#iN1!#E''!%7V$;4Q5LO2S;U!#:n%!#?J&U!v$,O2S;Veg02R]S;WQ;4Q;;O2S;XeQ2;p-0g00NaQ;:Q2;Q;<O3g02Sb!#AL,g00LO!sF-S;YO4Q!sp&YO2!%AH,101S;ZeQ;=eQ24O4g02`d!#B?-3gQ7z!sr%O2S;[Q;<Q3rQ;[!#9k$\O4S;]eQ;]g02amS;^p,2fxQ1Bg02c9S;_Q5?Q3g!%Rv%!s/;4JQ3rQ2;!#E=+S;`Q3gQ1>Q7{O1Q6pQ7{Q5U!#;9$!s<&!tQ%aQ7~Q:zQ;\p+02a!#F9%!#H?~!#H?A^!s1,\!sE6!#Lu=p!#H^$!#H?PS;bQ4a!#H@%_O1Q4cQ23!%{?%`Q26g02dLQ5FQ27O1S;!u;$7{Q4h!#H<$!s4,!&4;%!s9'7u!sB,4i!sP/4j!sK,n!s/'o!s/'p!s/'v!s/&5_!s/'!$xN$!s4'K!sO'j!s8'U!s/'H!sA'l!s/'m!sA'M!s8'x!t_-y!s|,[!s/'\!s/'R!sO-}!u>0~!s4/50!s401!s402!uh,q!s/'r!s/'s!s/'tQ3r!zY%3!s$aS;dQ3rg02eUS;eO1Q:!um$:]Q!#`O'!#`>'!#`,'!#_t'!#_c'!#_R'!#_A'!#_0'!#^w'!#^f'!#^U'!#^D'!#^3'!#]z'!#]i'!#]X'!#]G'!#]6'!#\}'!#\l'!#\['!#\J'!#\9'!#\$'!#[o'!#[^':x!s/&!#PF-8C!#PF<!sB8Q!s=84i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!yU952!s=93!s=94!s=95!s=96!s=%!#cjZ!s$cQ3gQ;:Q;;Q3rQ;:!%2X$r!#>,%;:O2O1!s@'Q3gQ7z!s%'{Q1AO2S;fQ:\O2S;gQ7{O2S;hQ7}Q!s4$!s/$fQ:\Q7}!sV%!#Z5$O4!%NM$5UO4!t&$hO1O3O9S;iQ70Q4I!#o&$gaS;jQ3t!%K[$2S;k!sw$!s9+Q!sU$O4S;lO2Q1bQ;kg02hjS;mQ1BQ!#?[$4JQ;`Q;ag02ikQ23!#>e$g02k7Q1AQ;bO2Q;\O5S;nQ!%Ln&8Q;lO3dQ4Kg02kWS;oQ16f0O1Q16f1!+,3+6f2O1f1!&:v/SdS;pf3f2O2Q!s/$1O2O3S;q!#F?$!sN%Q;p!+q/$!s/%0O2!sh&6f3O1!sA$!%c_&;rQ;q!sB&4O1!t$$!%io+l5f2!tO%f0n20!#CX&12!s-%0i2H2b!%R5$Hi2I2b!%n$$Ii2J1n!s1$JS;sQ!uW4;!+rX$H!s+$I!s+$JS;tf0Q1;Q25Q2uQ23O1S;uQ4IQ1AQ!+Mx$!uR&!sK%!uT$Q1;Q;uO2O3dO4i2K1HpB212KS;v!,'E&f0OL!&<n-g02lYS;w!#dp%b!#dp~!#dpN_!s1,]!sE6!#Ck=!#Cb%!#dp\`!#i:'xg02m^Q;iO1S;y!z8%LQ2:Q!%j;$!+xF$2nbg02ojQ7~g031!zI$y!#OV$>O3S;z!%>D%!&??'d!&??4!+<5$25S;{!#J#%aQ;xQ;iO4!&AW4b!#E>%a!&AW3uQ5gQ;xg0339!u+&|O2O1g034;S;}Q;!sg$ag035B!sG&~O!'-T&O2O!&@n,S<0!&C-/!y9+c!y9~!y9P`!s1,^!sE6!yM>!yD&!y9]a!y9'<1Q!y/0!x\5e!x\8Q!xW+bQ<1!xW:c!xW&b!xW9<1Q!xM%Q;}Q<1!sP%!x>:S<!&HDA!'\z%2!'\z82!'\z52a!wK$p!}c$!&HD$!'\z,2!'\z22^p!$]r&!'\z:2!'\zAS<3f0!zM3e!zM~!zMPb!s1,`!sE6_!s:6!#Ql,]!zM_c!zM+4!zMCg!zMBdQ<4!zM:e!y9&d!zM:4!zM/4!sP%!zM4S<5!x,0f!x,~!x,Pc!s1,a!sE6!xA>!x8&!x,]d!x,+6Q;yf1O3S<7!x04@!#@m$!x6&h!x6BeQ<6!x6:f!x6&e!x611!x6'6!x6/6!sP%!x62S<8!#3U@!'^B%2!'^B82!'^B52e!v%$!wQ%!#3U$!'^B,2!'^B22!#7-$p+02!'^B:2!'^BAS<9f0!zH,h!zH~!zHPe!s1,c!sE6b!s:6a!s1,`!zH_f!#~{&;yf3O3S<:!zE66!zE-k!zEBh!v{&i!v{~!v{Pf!s1,d!sE6!w7>!w-&!v{]g!~E+;!}P:i!|D&!+oC1!%cM&<;!}P/;!sP%!}P4<!wy67!wy-l!wy5S<=!w|0i!w|&j!w|~!w|Pg!s1,e!sE6!x8>!x/&!w|]h!w|+>!w|:j!w|&i!w|15!w|'>!w|/>!sP%!w|0S<?!#6L@!'cG%2!'cG82!'cG52i!u2$!vZ%!#6L$!'cG,2!'cG22fp!#7$'!#6L:nf1O2S<@!#6O>Af0!z939!z9$!s]3S<B!z00l!z0&m!z0~!z0Pj!s1,h!sE6g!s:6!#3a,e!z0_k!z0+C!z0:m!x~&l!x~1!%nd&<C!z0/C!sP%!z02D!wE0m!wE&n!wE~!wEPk!s1,i!sE6!wY>!wP&!wE]l!wE+E!wE$S<F!wH5n!wH&m!wH19!wH'E!wH/E!sP%!wH-S<G!~P@3!'e7%2!'e782!'e752m!u3$!v[%!~P%!'e7,2!'e722jp!#3+'!~P:3!'e7AS<Hf0!yZ,o!yZ%30!yZ~!yZPm!s1,k!sE6j!s:6i!s1,h!yZ_n!#A~'!yW$I!xO51!xO%30!xO1!%x[&!vi%1!vi~!viPn!s1,l!sE6!v}>!vt&!vi]o!}E+J!|b/J!v[%!|b0K!w,52!w,&1!sK$S<L!w0+=Q2u!#}4$<M!sH,O3S<Nf0!{I$3!su&!s[3!we+2!we~!wePo!s1,m!sE6!wy>!wp&!we\30!we+OQ;c!we+O!vq%3rQ;eO1!wj+!wg5!$%k%32!{n1>Q!w\%!s=%!#42&ef0O1S<PQ<NQ;sQ!#jA'8Q<M!#j9&7!#j928!#j9'<M!#j9%!#j4%<Q!#5H%1~!sP$7Q24g006D!s4%O2dO3Q<MO3S<RQ6GQ1<Q<M!sV$!u<35!u<&4!y}&S!u?+@f0!s?,O!&c]$Af1Q28f0O6S<T!ss5!'m[%3!'m[1?!#8J$3!{V,Ug01XMS<V!#9?=6!ss&5!#9?7!s=&!#9?/33!w?$!x/%1c!t`$!#9?+3!'0F-<WO3S<Xp+030!zF$!#5R$!#9E98!#9E>S<Y!&5{$!}&&!v`-!ty&!va'S<Z!t|&@!tw,!tQ$!t|&3!t|-!'1{-<[O3S<\!tw,!|>$O8S<]!u#1@fB!#MF+37!#MF6^O2S<_f0Q72Q<]Q<^Q72Q2qf@!+zk0f@!&<r$<`Q2uQ<[O1S<aO3S<b!sL2!+PG%!,%J%<cO2S<d!&;^$30O1O3S<e!t#3wO2S<f!t#$\!sI%g!s|9CQ20!+QE&<hO2S<iQ!+TK$+02o!#>W,1S<jO3S<k!t93yO2S<l!&=>%o!t;%m!sK3{O2S<n!sK&n!sK%o!sK3~O2S<p!sK&m!sK%q!sH/3!wq$r!ur&!$8~$<sO2S<!vg$uO2S<vO2S<!uu$xO2S<!tl$zQ!&FT,f@!&FQ$<{!&FQ3f@!&FN$<|!&FN/<}!sK38O2S<~Q!&FK+=0!sI39O2S=1!&FH$=2!sD3>O2S=3!&FE$=4!sD3BO2S=5!&FB$=6!sD3EO2S=7!&F?$=8!sD3HO2S=9!&F<$=:!sD3NO2S=;!&F9$=<!sD3RO2S==!&F6$=>!sD3VO2S=?!&F3$=@!sD3ZO2S=A!&F0$=B!sD3_O2S=C!&F,$=D!sD3bO2S=E!&F&$=F!sA0dO2S=G!'II%S=!uT$IO2S=JO2S=KO2S=LO2S=MO2S=!uT$OO2S=PO2S=QO2S=!uJ$SO2S=TO2!#7P%!}s%5!+W-$1<!t?%f0!x~$!#7+$p+01EQ<{f8Q33Q4I!#wy$Q33Q3gQ2:Q<c!s/&2w!s/'t!sA'h!s/&!+]P/tO1!|u&Q3rQ2:!#<@-S=U!#iw$O6Q72Q<}Q=T!tx37!tx1!z]-!u#,AQ<|f8Q37!u#-7Q!t'1=0Q=S!t'38!t'3!{=&!#:0%|Q<~f8Q38!s~-8!s~32Q=R!s~39!v}2<!sy+xQ=1f8Q39!sy-9!sy34Q=Q!sy3>!sy2@!sy+tQ=3f8Q3>!sy->!sy36Q=P!sy3B!sy2C!sy+pQ=5f8Q3B!sy-B!sy38Q=O!sy3E!sy2F!sy+lQ=7f8Q3E!sy-E!sy3:Q=N!sy3H!sy2L!sy+hQ=9f8Q3H!sy-H!sy3<Q=M!sy3N!sy2P!sy+dQ=;f8Q3N!sy-N!sy3>Q=L!sy3R!sy2T!sy+`Q==f8Q3R!sy-R!sy3@Q=K!sy3V!sy2X!sy+\Q=?f8Q3V!sy-V!sy3BQ=J!sy3Z!sy2]!sy+XQ=Af8Q3Z!sy-Z!sy3DQ=I!sy3_!sy2a!sy+TQ=Cf8Q3_!sy-_!sy3FQ=H!sy3b!sy2c!sy+PQ=Ef8Q3b!sy-b!sy/!sp2d!sp0!'Xn&!sr%OQ=Gf8Q3d!sr-d!sr-!%9G?!#@d$eS=VQ72Q<bQ<yg03A<S=WQ1<Q!#@i$!#M&'5!#M&~!#M&M32!s1,0!sE5!#MI&!s:0!#RD,m!#M&^3!#M&&=Xg03AZS=YQ;dQ2!,Y-$1Q<af<Q2tO1Q4I!va$a!x?$<b!xB'uQ<WO1S=ZQ!#7X1`p+034!#FR,=[!#7j+!st&=Z!#Lp%<Q=ZQ=ZO3eQ2@fA!tN$f0O6i2L1!$X@$LS=\!xC$eQ<xQ!x>&d!x>&=XQ!u-%<c!u-&!#Ee'f<Q<c!u5+!#E|+!u<$e!u<+p!#CG$!u;1!wb$!u',S=]!sm01!%{$$b!sh1!#D;,!uC&<c!uC%!u>'^!u>$gQ<w!u>'f!u>32w!u>+!wo'Q2PQ<[O3O1S=_f<Q2w!uL+=_O2O6S=`!t[&<fQ=_O3S=a!wl,!sl%4!sl$W!sl%b!wy3c!{|$p,1tQ=!t8$!up,cg01JSS=d!zG$!sx$2uQ4V!%#Y$!#N4$O2Q<WO2S=eQ<X!ti$AQ1<!#KS$Q2uO2S=f!%QX0!$na/g029GS=g!'@b%!%KE$!+v9&S=h!'@\+!$nZ2=i!%wHk8Q67!%d[,=j!$f`'=jO8S=k!%Q]NbQ1Af0f1!$CL&f1f2O3S=l!#N_,!%Qd'!wE&!+9&,3!+9&,S=mO3S=n!w9,6!w9&=mO2S=ofPO!%Ky08!|g'b!}[$!&dX$=p!|o'wO2S=q!zU,!zR$kQ<v!zR'i!|j4h!~r'jf<Q<h!~r,j!|\%k!z+,!u6%0!#Nn/=rQ!#3%6!+C}-!~~4r!~~,rQ=r!|a,h!|a/!u2$mQ<u!#9_12y!#Dw2!~\'!t5&p+01QQ<lf8Q2y!#9g+2y!#;V1<oQ<t!t'3{!t'6!#Q#$!t',MQ<nf8Q2{!t'-{!t'3qQ<s!t'3~!t'7n!t'1IQ<pf8Q2~!t'-~!#<e=1O2Q=]p+01HQ<rf8Q31!#<S,1!#<S5S=s!#<J'<]e!#Vy$f:f1g03B^f1Q=UQ2=Q4Kf0O5O2i2M2Hr!to$M!s+$1S=t!se%i2N3Hms!wv$N!#]j$i2O4__rc!s4$O!sV$Ni2P4Hinv!s4$P!%Z~$n211100001012!s/$0!#c{$Ki2Q3Hf!t?%Q!sSER2H!->g$R!sRC!s+$2!sL'0!sL-123000i2S1e!u-$Si2T4Hsok!s4$Ti2U3Hfb!s3$Ui2V3Hv!s3%Vi2W5Hpin!uy%Wi2X4Hsc!'Pq$Xi2Y4Hsc!':d$Yi2Z2C!$Mf$Z!&}g$!%g3$!'cX$!&xu+!'W9&!&vh+!&vz'!'U3,2>Q5WQ5\Q5_O4S=u!s@1JQ7vQ5UO4S=vQ!'T]+=wO3S=xO3S=yO3S=zO3S={Q!'R,1=z!%,wA!s%%!'Pt4!s+/vQ1Af5O2S=|f6!%#1,!%#=D6Q!%#3&o!zk%}!%iPf8O2g03M0S=~!${f&!s?%PO2S>0Q4@!$wQ+>1!%/6C!'Q{q5sQ5zO7Q5|O7S>2!t'Z5yQ;HO7S>3!tl[:Q;IO7S>4!sg+!'M:+!%1:YE!s+$!$zE<!y{A4Zf4Q4NO2S>5Q!&2u$2O2S>!&^G,2`f4!$y/$f9O2S>7!s>'S!s:$;O2S>!#]V$MQ1N!sR$=O2S>9!#=T$Q1`Q;S!'Lg+Q!'LbE!#=|1!s+$!$yPMf0Q!'Le2p+02Vp+02W!'3@4f2p!'Lq6?!wC$!%2`&6EeQ!'L32=yQ!'J:'6LQ6UQ!'A\$6[Q6\Q!'@C7!s%%!'?q-!~94=|f5!%t#,>:!~28!&5/+!}}%!}zC!}&E!%hP:_Q5u!%'9,6a!zib:!v/6>5Q1LQ6=f6O2Q1MQ9i!'8`&@Q9iO!'?J3!y7I!'?\+!xi%!x\$!xn0!xi$2R!&@/2O6Q6eeQ6feQ!'>K2=xQ!'>F9!'>8$!'>,/!u`6!%ypC=|!xT/o!'ac1>;!#7S_9}Q!#7F';F!#7;0!+&XD!+&zYQ5uQ!+%P0G!#5Fc!y[=9J!&,g$!+:+&f!&h>$`f!#S[->=!sF+!%Ol&NO2Q9vO2!#49W:!'CY$!z$,,2!'Cc2!z%&!%,f%9!#3c0lO:Q6seQ6ueQ!':3/=uQ=w!#Od0!%sa1!#NybB!y$$D!%vv24F!%yRO4Zf1Q5fO2S>>Q9e!#Nh6!v<,!$jQ$!uv-1SQ6xQ6w!'<F4=uO4!v,/!#BL'!v20!|l,!%B\0=g!s+$h!'Ox%!%Bp$m!s=-n!#Zy%!#Rx$sO3!&+EBx!}S->:f5!#6|I!wI@>0!}K,9}!+1k$>?!wW3!xKZ67!#Bg%2bO2S>@!s}Ig024K!u@X46Q!u2,!']pW8Q67Q!tw+O6!t{-!sv:=jO6!#3X^Q!y\24Zf3Q4OO2S>!#W5&2f5O3!-7U$f5Q>=!#Sg%Af2f6!#@b,!s=+3f4!#@yB!#3Z=!#W}&2[!$=6,!-K5,S>B!$=9$!#@a%!#X+&!sV%O2Q>B!&$7%f2f5p!+BQ$!}$1!'Rt%!sk$!$6F%YQ2PQ4[!{y$1!'S?37v!'fs+UO2!sJ%!}c2vO4eQ!'Fv-O6Q!'Fs9={O3O4S>CeQ>CQ!'Fn$!'F^'=v!s/'uQ6~O3O3S>D!'F55>DO4S>EeQ>EQ!'$c'86Q9HQ!&i8-!&hH:!&h7-!&g~-!&gm-!&g\-!&gK-!&`$7!&_9=!#4N%!#><B5o!#Nv-xf4!%NqN>!#=7[t!#=Q>!s@99cQ5z!&Gi`|!&_&0!&EvY!%W1T>AQ1Lf5!%Gp'9u!%F7$!#>n$9Q4PO2Q!&ECM!%W4>!&^^,p!&9_'!%E_0!}X$!&^j';!}^/!&^jI!ys@!#Dx'4!#U}A!zD'4Q3x!#EC$F!#Jtd!&_Sr9g!&X{$!#KZ/!&^Q$!yPb!y>8!'x|'6:f6!%Mr$!#D_%9n!#DZS!&^c1!x~-!#KZ/!x}$!&^o%!#DV0!#[}C!&^O4!xq15!#[pO5!#KS$5!x~&!#Pq{!#4&<!&^[$z!#3i^!%[%];H!&^-0!&]Y&!#L$aB!#ZBN>!&]p&6!&SH%!&]p$7O2Q;QQ;R!#LK&f5O2!&]I<!#L4I!#4p7!&][2!zu@!&]g-=!#4x5PQ9=Q!&]VC!&\yC!{T&!&\Y+!#RvD>!#Qt^!s@:!%d:;9r!%c<%!z:`!&[y\;IQ!&[A7!zxtB!&[G@!{%%!#<X'f!#ar%f3!&tC$8!#<d+:!{E$!#Td+<Q1SQ>=!/<E&Sf4!&tP6!{Db!s+$!&[Y%!&[L,!#=?:p+02]!{N,!&[X'>!{O6VQ9:Q!&W8C!&VX&!vH&!&PJP!#[/ED!#PTI!&V7,!&TJL!xM'>!#4H$1UO2Q!&T&<!&MZ,Z!#KZ$R!$Sm%!vW1!&SlA!yv,!vKm48Q=~Q!#SyL!}&9:3!&x$$!sd'4:O!&X3Y4Zf0Q6SO2Q6cQ6b!{N@:f0Q!&]Q,Y!vy%!&Wg1Q:4O4Q!&J?K!&9;%Q!&07%!%}=&Q!%|Z';?Q!%{lC!s%%!#ts,!#snD!#rvf!#r;D!#qtD!#qU,!%{g+!#qU~!#qU;>5Q>6Q>7Q>8Q>9!%hA+;S!%{~D!#5lH!#pS>;!#pS5[p+02\!%jZ4f7p!%|56!#pS0!%|5L!s%%!%{D9!s+&vQ1Af7O2!#LGC!#FT2!s`%8O2O4f3Q;EO!#F[~;H!s@<GQ;I!#>a^K!#F[_NQ!%yct>O6Q!%y$t?O6Q!%xE/!%wR-!}Nai2[4__x!sL%[i2\4__x!sT%\!}j<B012D!s+$G!{3N4Zf6Q1`f!,KY-!%wM&!%wt&3!%wt%!#A+$2iO2f:!#AH,Mf9!'$T,!&/n$`f4!'$T0Lf@Q1Mf4!%xV+B!#JC%8!tH,f9O!%tT+!%wn$6!%wn'7!%x4&!%wkK!#3rN[!s+$\!#3~:!s+$!%w}/!%wp5!#48,!%wzA!#4F$!%w|9D!#?f1;VeQ;XeQ!%v:-Q!%u_$Q!%uZ+Q!%uUI!s/0!%u^0O3S>GQ!%u;3!%rRBQ;iQ>DQ4IQ!%^z6!#d<$H!#hR$;kQ!%^u1!t?%!%^U/>H!%^U$Q!%Z\1!%TG'<2Q!%M$&!%G|$<7Q<8Q<9f0Q<:Q!%8X$<=Q<?Q<Af0Q<BQ!%+f$<FQ<GQ<Hf0Q<IQ<KQ!$qI$<QQ<RQ<TQ<UQ!$nS$!$lC&<ZQ!$jL:<zQ!$Ph,Q!$KW/!$IK-`Q!$HH'=bQ=cQ!$G]1!$GG$!$G31!s%%!$FI,!#^3O=k!#4,T!tG0>AQ=l!#ma'3O3!|aG!$q;$1p+032Q=nQ=ofMfP!';c0O8Q=peQ!$EB/!$?=1!$>c&!sD$!$>\%!s+$!$>T%!s+$P!$=KGQ!sLH!$>?c!tl$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!sp$Zf0O1i2]1si2^1li2_1gn200112]01021112^1112_!s[$]i2`3Enl!s3$`i2a3V!s3&ai2b2K!$>Z$bi2c2K!$tB$c!ty+0!uG9i2d3K3!s_%d!uN7!sS1e3K3!s3%e!$B6Df3K!yi&f!sSEg3K!zD&g!sSEh2K!zv%h!sREi2K!{P%i!sREj2K!&59$j!v%Ek3K1!tS%k!sSEl3K1!tT%l!sSEm3K1!tU%m!u%En3K1!s3%n!t$Eo3K1!y/%o!sSEp3K1!y/%p!sS=i2q3Ppl!sM$qi2r3Pm!%lU$r!z8Es3Pmx!s3$s!t\Et2Pk!s2$t!sREu2Pc!s2$u!sREv2P!u#%v!sREw3HS!~a%w!v0?x6USTRM!#zn$xi2y!s6%!$IJ$yi2z5UWIN!s5%zi2{4UPB!s4%{i2|3US!s3%|i2}3US!sm%}i2~4Htt'!s4$~i303HfPpB0130i313HfS!s3$1!w=D323_H!s3$32!uiD332_H!sR$3!sRE44Hsp'!sT$4!v>>354Hcf!u?$35i363BLc!s3$6i373TDl!s3$7i383_H!z?$38i392M!ue%9!tWE:2M!v+%:!sRC!u}I!uwK;3HTL!sS$;!sSE<3Har!sS$<!sSE=3Hs!{9$3=!sS'!~q5i3>1a!v[$>!u$%i3?2HD!s2$?!t2E@4HPB!x,%@!sTEA3HS!sS%A!xZ?B3HL!xY%Bi3C5Hcase!s\$Ci3D4HdlY!s4$Di3E3H!#3A$3Ei3F3H!~y%3Fi3G2H!~Y$3Gi3H2H!u~%Hi3I2H!sW%Ii3J3HS!zg%Ji3K2HB!s2$Ki3L2!s|&Li3M2!s{&Mi3N1!sz%Ni3O1!sy%Oi3P2!#4z$3!z&$2Ji3Q1!tp%Qi3R1m!s1$Ri3S4regs!s4$So").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GS; apply sub_franges_here; unfold dsl_SIZE; cbn; lia ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac upd_fin Hms HR Hfr HB HAG i1 i2 tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      lazymatch M with
      | wbytes (wbytes ?M0 (zw ?a1) (Z_to_le_bytes 2 ?v1)) (zw ?a2) (Z_to_le_bytes 2 ?v2) =>
          let H1 := fresh "HBR" in let H2 := fresh "HBR" in
          pose proof (BR_st_blfc M0 _ i1 v1 a1 HB ltac:(lia) ltac:(lia)) as H1;
          pose proof (BR_st_blfc _ _ i2 v2 a2 H1 ltac:(lia) ltac:(lia)) as H2; clear H1;
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact H2|]; clear H2 | ag_tower HAG] | tregs ]
      | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 2 ?v1) =>
          let H1 := fresh "HBR" in
          pose proof (BR_st_blfc M0 _ i1 v1 a1 HB ltac:(lia) ltac:(lia)) as H1;
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact H1|]; clear H1 | ag_tower HAG] | tregs ]
      end
  end.

Lemma wrap16_szwrap16_add : forall x y, wrap16 (szwrap 16 x + y) = wrap16 (x + y).
Proof using .
  intros x y. rewrite !wrap16_mod'. rewrite <- Zplus_mod_idemp_l, (szwrap_eqm 16 x) by lia. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma wrap16_pb_add : forall (b : arr) i y, wrap16 (pb b i + y) = wrap16 (arr_get b i + y).
Proof using . intros b i y. unfold pb. rewrite !wrap16_mod'. change 65536 with (2 ^ 16). rewrite Zplus_mod_idemp_l. reflexivity. Qed.
Lemma wrap16_szpb_add : forall (b : arr) i y, wrap16 (szwrap 16 (pb b i) + y) = wrap16 (arr_get b i + y).
Proof using . intros b i y. rewrite wrap16_szwrap16_add. apply wrap16_pb_add. Qed.

(* [comment removed for export] *)
Local Ltac freq_eq :=
  unfold set_Freq, Freq; cbn [tree_fc set_tree_fc scF]; dsred;
  repeat first [ reflexivity | lia
               | rewrite arr_get_set_other by lia
               | lazymatch goal with |- wrap16 ?a = wrap16 (arr_get ?b ?i + ?y) =>
                   replace a with (szwrap 16 (pb b i) + y) by lia; apply wrap16_szpb_add end
               | f_equal ].

(*     (        ): sc_upd_run, case group 1 of 6 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma sc_upd_run_r30_1 : forall regs m1 m Y n pl c nl k mx mn,
  (k + 1 < mn) ->
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn R30P [HB HAG] HSU Hn Hc Hnl Hk Hmx Hmn Hpl HtyY.
  open_br HB. sud HSU. skd HSK.
  unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc Y) i = arr_get (ds_bl_tree_fc Y) i) by (intros i Hi; apply pb_small; apply HtyY; exact Hi).
  unfold STGT, sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + subst nl. runs_open 40%nat [false; false; false; false; false] [RVal (EApp1 1 (EVar 46))] (SUP [])
          ltac:(PV n c 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      upd_fin Hms HR Hfr HB HAG c c ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
      freq_eq.
    + runs_open 40%nat [false; false; false; false; true] [RVal (EApp1 1 (EVar 46))] (SUP [])
          ltac:(PV n c nl k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      upd_fin Hms HR Hfr HB HAG c c ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
      freq_eq.
  - replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
    + (* [comment removed for export] *)
      subst c.
      destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
Qed.

(*     (        ): sc_upd_run, case group 2 of 6 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma sc_upd_run_r30_2 : forall regs m1 m Y n pl c nl k mx mn,
  (mn <= k + 1 /\ c = 0 /\ k <= 9) ->
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn R30P [HB HAG] HSU Hn Hc Hnl Hk Hmx Hmn Hpl HtyY.
  open_br HB. sud HSU. skd HSK.
  unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc Y) i = arr_get (ds_bl_tree_fc Y) i) by (intros i Hi; apply pb_small; apply HtyY; exact Hi).
  unfold STGT, sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + exfalso; clear - R30P Cm Enl; lia.
    + exfalso; clear - R30P Cm Enl; lia.
  - replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
    + (* [comment removed for export] *)
      subst c.
      destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * subst nl. runs_open 40%nat [true; true; false; false; false; false] [RVal (EApp1 1 (ELit 17))] (SUP [])
            ltac:(PV n 0 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        upd_fin Hms HR Hfr HB HAG 17 17 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
        freq_eq.
      * runs_open 40%nat [true; true; false; false; false; true] [RVal (EApp1 1 (ELit 17))] (SUP [])
            ltac:(PV n 0 nl k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        upd_fin Hms HR Hfr HB HAG 17 17 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
        freq_eq.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
Qed.

(*     (        ): sc_upd_run, case group 3 of 6 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma sc_upd_run_r30_3 : forall regs m1 m Y n pl c nl k mx mn,
  (mn <= k + 1 /\ c = 0 /\ 9 < k) ->
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn R30P [HB HAG] HSU Hn Hc Hnl Hk Hmx Hmn Hpl HtyY.
  open_br HB. sud HSU. skd HSK.
  unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc Y) i = arr_get (ds_bl_tree_fc Y) i) by (intros i Hi; apply pb_small; apply HtyY; exact Hi).
  unfold STGT, sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + exfalso; clear - R30P Cm Enl; lia.
    + exfalso; clear - R30P Cm Enl; lia.
  - replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
    + (* [comment removed for export] *)
      subst c.
      destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * subst nl. runs_open 40%nat [true; true; true; false; false; false] [RVal (EApp1 1 (ELit 18))] (SUP [])
            ltac:(PV n 0 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        upd_fin Hms HR Hfr HB HAG 18 18 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
        freq_eq.
      * runs_open 40%nat [true; true; true; false; false; true] [RVal (EApp1 1 (ELit 18))] (SUP [])
            ltac:(PV n 0 nl k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        upd_fin Hms HR Hfr HB HAG 18 18 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
        freq_eq.
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
Qed.

(*     (        ): sc_upd_run, case group 4 of 6 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma sc_upd_run_r30_4 : forall regs m1 m Y n pl c nl k mx mn,
  (mn <= k + 1 /\ c <> 0 /\ c = pl) ->
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn R30P [HB HAG] HSU Hn Hc Hnl Hk Hmx Hmn Hpl HtyY.
  open_br HB. sud HSU. skd HSK.
  unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc Y) i = arr_get (ds_bl_tree_fc Y) i) by (intros i Hi; apply pb_small; apply HtyY; exact Hi).
  unfold STGT, sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + exfalso; clear - R30P Cm Enl; lia.
    + exfalso; clear - R30P Cm Enl; lia.
  - replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
    + (* [comment removed for export] *)
      subst c.
      destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * (* [comment removed for export] *) subst pl nl.
        runs_open 40%nat [true; false; false; true; false; true] [RVal (EApp1 1 (ELit 16))] (SUP [(19, EVar 46)])
            ltac:(PV n c 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        upd_fin Hms HR Hfr HB HAG 16 16 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
        freq_eq.
      * (* [comment removed for export] *) subst pl.
        runs_open 40%nat [true; false; false; true; false; false] [RVal (EApp1 1 (ELit 16))] (SUP [(19, EVar 46)])
            ltac:(PV n c nl k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        upd_fin Hms HR Hfr HB HAG 16 16 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
        freq_eq.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
Qed.

(*     (        ): sc_upd_run, case group 5 of 6 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma sc_upd_run_r30_5 : forall regs m1 m Y n pl c nl k mx mn,
  (mn <= k + 1 /\ c <> 0 /\ c <> pl /\ nl = 0) ->
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn R30P [HB HAG] HSU Hn Hc Hnl Hk Hmx Hmn Hpl HtyY.
  open_br HB. sud HSU. skd HSK.
  unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc Y) i = arr_get (ds_bl_tree_fc Y) i) by (intros i Hi; apply pb_small; apply HtyY; exact Hi).
  unfold STGT, sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + exfalso; clear - R30P Cm Enl; lia.
    + exfalso; clear - R30P Cm Enl; lia.
  - replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
    + (* [comment removed for export] *)
      subst c.
      destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * (* [comment removed for export] *) subst nl. destruct Hpl as [Hpl|Hpl].
        -- subst pl. runs_open 40%nat [true; false; true; false; false; false; false; true] [RVal (EApp1 1 (EVar 46)); RVal (EApp1 1 (ELit 16))]
              (SUP [(19, ELit 18446744073709551615)]) ltac:(PV n c 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           upd_fin Hms HR Hfr HB HAG c 16 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
           freq_eq.
        -- runs_open 40%nat [true; false; true; false; false; false; false; true] [RVal (EApp1 1 (EVar 46)); RVal (EApp1 1 (ELit 16))]
              (SUP [(19, EVar 49)]) ltac:(PV n c 0 k pl mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           upd_fin Hms HR Hfr HB HAG c 16 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
           freq_eq.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
Qed.

(*     (        ): sc_upd_run, case group 6 of 6 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma sc_upd_run_r30_6 : forall regs m1 m Y n pl c nl k mx mn,
  (mn <= k + 1 /\ c <> 0 /\ c <> pl /\ nl <> 0) ->
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn R30P [HB HAG] HSU Hn Hc Hnl Hk Hmx Hmn Hpl HtyY.
  open_br HB. sud HSU. skd HSK.
  unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc Y) i = arr_get (ds_bl_tree_fc Y) i) by (intros i Hi; apply pb_small; apply HtyY; exact Hi).
  unfold STGT, sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    + exfalso; clear - R30P Cm Enl; lia.
    + exfalso; clear - R30P Cm Enl; lia.
  - replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
    destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
    + (* [comment removed for export] *)
      subst c.
      destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
      * exfalso; clear - R30P Cm Kn9 Enl; lia.
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * exfalso; clear - R30P Cm Cz Ecp Enl; lia.
      * (* [comment removed for export] *) destruct Hpl as [Hpl|Hpl].
        -- subst pl. runs_open 40%nat [true; false; true; false; false; false; false; false] [RVal (EApp1 1 (EVar 46)); RVal (EApp1 1 (ELit 16))]
              (SUP [(19, ELit 18446744073709551615)]) ltac:(PV n c nl k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           upd_fin Hms HR Hfr HB HAG c 16 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
           freq_eq.
        -- runs_open 40%nat [true; false; true; false; false; false; false; false] [RVal (EApp1 1 (EVar 46)); RVal (EApp1 1 (ELit 16))]
              (SUP [(19, EVar 49)]) ltac:(PV n c nl k pl mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           upd_fin Hms HR Hfr HB HAG c 16 ltac:(split; [| fr_weak Hfr]; unfold SG; split; [skregs HR Hfr|]; regs_of HR Hfr).
           freq_eq.
Qed.

Lemma sc_upd_run : forall regs m1 m Y n pl c nl k mx mn,
  SI m1 m Y -> SU regs n pl c nl k mx mn -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= nl < 65536 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x100)) : word) m s6u_rom) (mkst R (STGT nl) m' s6u_rom)
    /\ SI m1 m' (sc_upd Y mn c pl (k + 1))
    /\ (SG R n pl c nl /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r)).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m1 m Y n pl c nl k mx mn.
  (*     (        ): which case group, decided without touching the goal *)
  assert (R30D : (k + 1 < mn) \/ (mn <= k + 1 /\ c = 0 /\ k <= 9) \/ (mn <= k + 1 /\ c = 0 /\ 9 < k) \/ (mn <= k + 1 /\ c <> 0 /\ c = pl) \/ (mn <= k + 1 /\ c <> 0 /\ c <> pl /\ nl = 0) \/ (mn <= k + 1 /\ c <> 0 /\ c <> pl /\ nl <> 0)) by lia.
  destruct R30D as [R30P | [R30P | [R30P | [R30P | [R30P | R30P]]]]].
  - exact (sc_upd_run_r30_1 regs m1 m Y n pl c nl k mx mn R30P).
  - exact (sc_upd_run_r30_2 regs m1 m Y n pl c nl k mx mn R30P).
  - exact (sc_upd_run_r30_3 regs m1 m Y n pl c nl k mx mn R30P).
  - exact (sc_upd_run_r30_4 regs m1 m Y n pl c nl k mx mn R30P).
  - exact (sc_upd_run_r30_5 regs m1 m Y n pl c nl k mx mn R30P).
  - exact (sc_upd_run_r30_6 regs m1 m Y n pl c nl k mx mn R30P).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma sc_cnz : forall regs m Y n pl c nl,
  BRm m Y -> SG regs n pl c nl -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 < nl < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x19c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0xb4)) : word) m s6u_rom)
    /\ SJ R n c nl 0 (fst (cntsnz c nl)) (snd (cntsnz c nl)) /\ getr R 19 = zw pl
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof using HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m Y n pl c nl HB HG Hn Hc Hnl. open_br HB. sgd HG. skd HSK. unfold cntsnz.
  destruct (Z.eqb_spec c nl) as [Ecn|Ecn]; cbn [fst snd].
  - subst c. runs_open 20%nat NoDirs NoReads (SGP []) ltac:(PV n nl nl 0 0 0 0) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| split; [reg1 HR Hfr | fr_weak Hfr]]. unfold SJ. split; [skregs HR Hfr|]. regs_of HR Hfr. all: cnt_reg HR.
  - runs_open 20%nat NoDirs NoReads (SGP []) ltac:(PV n c nl 0 0 0 0) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| split; [reg1 HR Hfr | fr_weak Hfr]]. unfold SJ. split; [skregs HR Hfr|]. regs_of HR Hfr. all: cnt_reg HR.
Qed.

Lemma sc_cz : forall regs m Y n pl c,
  BRm m Y -> SG regs n pl c 0 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x1cc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0xb4)) : word) m s6u_rom)
    /\ SJ R n c 0 0 138 3 /\ getr R 19 = zw pl
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof using HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m Y n pl c HB HG Hn Hc. open_br HB. sgd HG. skd HSK.
  runs_open 20%nat NoDirs NoReads (SGP []) ltac:(PV n c 0 0 0 0 0) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [| split; [reg1 HR Hfr | fr_weak Hfr]]. unfold SJ. split; [skregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma sc_latch : forall regs m Y n pl pl' nl k' mx' mn',
  BRm m Y -> SJ regs n pl' nl k' mx' mn' -> getr regs 19 = zw pl -> 0 <= n <= mc ->
  0 <= nl < 65536 -> 0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 -> (pl' = -1 \/ 0 <= pl' <= 15) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0xb4)) : word) m s6u_rom) (mkst R (SNEXT n) m s6u_rom)
    /\ SH R (n + 1) pl' nl k' mx' mn'
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof using HLb HUB Hcf Hdl Hl15 Hmc Ht.
  intros regs m Y n pl pl' nl k' mx' mn' HB HJ P19 Hn Hnl Hk Hmx Hmn Hpl. open_br HB. sjd HJ. skd HSK. unfold SNEXT.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - runs_open 20%nat [true] NoReads (SJP []) ltac:(PV n 0 nl k' 0 mx' mn') Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold SH. split; [skregs HR Hfr|]. regs_of HR Hfr.
  - runs_open 20%nat [false] NoReads (SJP []) ltac:(PV n 0 nl k' 0 mx' mn') Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold SH. split; [skregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).

Lemma sc_loop : forall m1 f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m Y pl c k mx mn,
    SI m1 m Y -> SH regs n pl c k mx mn -> n <= mc -> BND pl c k mx mn -> c = Len Y t n ->
    (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl Y t) i < 65536) ->
    (forall i, 0 <= i <= mc -> 0 <= Len Y t i <= 15) ->
    (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y) i < 65536) ->
    exists R m',
      msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0x1d8)) : word) m' s6u_rom)
      /\ SI m1 m' (scan_tree_loop (Z.to_nat (mc + 1 - n)) Y t mc n pl c k mx mn)
      /\ SK R
      /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof using HFS HLb HUB Hcf Hdl Hl15 Hmc Ht.
  ltac2:(KReplay.run1z (kr_t_ScanTree6u ()) [] "#3>np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g00@`Q10Q11Q15!sE%:O1S1;pB1000S1<g02JlS1=g03MWQ1=g00LlS1>g00;7S1?g00;SS1@f0O2S1AQ!s8$hLS1Bg007kS1Cp,2mcg005JS1DQ!te$2S1Ef!s,$Fg02X_S1Gf2O1O2g0000Q!uP%:S1H!uG$!u?&IO1S1JQ19O2S1KQ1<g03EAS1LQ1>!s%/g03N8S1Mf=f6f5O3g00IJS1Nf8f;f5f4f3f2f1O7S1OQ1?f<!tn$O2S1Pg03OKS1Qf7f6!sP%O5S1Rg003LS1SQ1>f7g00K;S1Tf9p,1tf>O3O3S1U!tF$0:\S1VQ1Ag00mPS1Wf0g00_CS1Xp,1tO1O2O2S1YQ1VQ1?Q1@g00`VS1Z!sd%ahS1[f<!sQ$2f1O3S1\O2Q1WQ1\Q1DQ!xW4!s%17O1!s$7S1]O2O2!x?%i201ipB1120S1^!vN$VQ!w|$f0!u~&O2S1_!tp+Q1Tf=!u`$!t^$`O2!s>$`!t^$H!s%'!wh&aO1S1bO1S1c!tA,!t<'d!t<-Wf0!sg1!zc$eO1S1f!sq%g!tW%h!tW-!vD%2LcS1if>O1!t`%j!v@&jQ!u^/!tC'kg00@FS1lQ1K!s%$lQ1<!s%$Vg00ABS1mg00BES1ng00CQS1op,2fxfAg004gS1pQ18!wB4H!s+'H!s2'!s;/2Q!zi%q!wH,r!wU/s!wd1tg005hS1uO3S1vf@g00DRS1wO5Q!t['1Q!tV6!tS5HQ!t7%S1xO1S1yO1S1zO!x{2{Q!t8%|f0Q1wO5S1}O3S1~!w/$MfGf0g03PZS20g02_^S21Q1BQ1EfDO2O1f?p,1t!y@$fDf>f=f<f;f:O:S22O3!vt$3IHS23f1O1Q10Q1JO1S24Q1Sg00O>S25g00O^!t4$H4!~O$RZS26O3S27Q1SQ19g003fS28f3f1O2S29Q28fC!s2%:O3!{/'11r!xT$!s>$;O2O2i222m'pB012!s4$31R!s3$3!y+-!s+Ji242mn!t-$4i252mx!s2$5i261k!s1$6i271c!s1$7i282pl!s2$8i291Y!s1$9i2:1m!s1$:i2;4regs!s4$;!t81<1!t7%<S2<i2=1f!u'$=!|=$A!{c$FQ1Gg00^dS2=O1O2!{0$<Q!#5P3Q1Mf<!#5K$Q1OQ1PQ1RQ1UQ1^Q1dQ1kg03R2Q!{s7Q!xo+Ff0Q!x:$!vr%!vl'!vg'g02YaS2>!tf$!y-$BO2S2?Q1GQ!tk'?Q2?Q1@O2S2@g02X:S2A!to'?Q1>f0i2>1x!sy$!s9&!~9%[1Q1?f1f0O2S2BO1i2?1y!sM$?!sS%S2CQ2?Q2?g01DeS2DQ1>Q2?O2!tM'!t+$!t#'@O1g02]<S2EQ1=!vD-G!s%$!sP-!s1-=Q!s|%1Gf0O1!uo&>S2FQ2=Q1@!sD'@O2O<O<f@O4Q2@p-0!u;'18aS2Gg015KS2HO1g019AS2IQ!s3'aS2J!sP%:]S2KQ1>O1f1g01:?S2LQ1>f2O2S2MO4g01;;S2N!sI$g01;YS2Og01<=S2P!s;'<hS2Qg01=GS2RQ2Rg01=gS2Sg01>kS2TQ!sQ&Q2QQ!sG$Q!sB$?OS2!#:S$1KWS2V!s1%BGS2W!s1%ADS2X!uK$3O2S2Yg01@:S2Z!s9$!#=]'2[O3S2\Q!sQ&H!s>+]O3g01@]S2^Q!s[&!y#$_!uM$AgS2`O7g00[XS2aQ2RO1Q2O!tz7Q!u99Q!u4$Q2]Q2^Q2YO4Q2`O7Q!sr&g01FjS2b!s`7f4O6S2cO8O8g01CQ!sJ,SO2S2dg01D3f0f2Q2DQ25g01E?S2eO2Q1S!s6&_f0f2O2Q2eO3dg01FK!uW%f1O3O4S2fi2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!z&$Ci2D4__x!z8%Di2E4__p!sB%E!z#+!}6'C!#<8%!w=&g!#5}$h!w4$Q1?f2!s7%if4!#5;112C!s+$D!s+$Ef0g02<jS2jfD!#8,$1f7O5i2F7__arith!ty$Fi2G3Hf0!s3$GO2i2H4HtyY!tl$Hi2I5Hl15!s5%Ii2J4Hdl!s4%Ji2K2Ec!s2$Ki2L2HB!s2$Li2M2Hn!s2$Mi2N3HSH!s3$Ni2O3HSI!s3$O!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;i2P2H!#6H$Pi2Q3Hn!~@%Q!s+$<!~F$<!vf$!#6a0ES2kf3O1!#6eB>!#6eAQ!#;_$f9f8f4O6!#?V$>cS2lQ!#Dw$9!#=d&!#=R'5O1S2m!#=@'2nO3Q!sU8!#BL$2oO1S2pO3!sH0aO1S2qO3O2O2Q1V!sg,8!#BO&!sd&rO3S2s!sC04O1S2tO3S2uO2S2vQ1V!sF&;Q1@O3S2w!t:+!sf%x!ye%!uT%[?S2yQ2wO1S2zQ2y!sR&<f=O3S2{O1!s7&:Q2t!#=]&!sf&2zQ2{!sE,!t&$|!sH/O2!s$%!uI0:Q!vB1:Q!v,-:Q!u}22x!u3,!u[$}O2S2~!u[,<!u[%30Q!tJ'!s`$yQ30O1S31!uI,=f>O3S32!uI+;!uI531Q32!sE,rO3S33!uI5!#<|9mQ1n!#D,'CQ1vfBQ!#DA$}O3!#=@%Jf0Q20Q!#C#'FO2O1fA!#C#+Ff@f?!#C'$O:!s]%!#Bw%24Q!#BL&Q!#B>$!#NM$34!u<-!#B9$35!#>E6f0!w=,<!wM2<!wM/<Q!zL8<!v0&6!s6,tO3S37O2S38!wZ,?!wZ&9!w@'!s^&:!wg19O1S3;!wg,@fAO3S3<!wg+>!wg6;Q3<!sE,!s}$=!wg7!u,$3:!tP,tO3!s>%!t;&!tr&>Q!sf'!te'>O1S3?!te,AfBO3S3@!te+?!um&A!th1?Q3@!sH,!th$B!th3!yOGGQ1vfF!yO4N!yO2J!yO$E!yO,JfDfCfBfAf@!yODI!yO%C!yO5D!yO=3BQ3A!vb/C!vb&E!vH'!um$!vl1EO1S3F!vl,DfEO3S3G!vl+B!xS6FQ3G!sE,!vi$H!vi5!tU'D!tU&IQ!sL'!tK'IO1S3J!tK,EfFO3S3K!tK+C!tK6JQ3K!sE,r!sE1!x1IKQ1vfJ!x14R!x12N!x1$I!x1,NfHfGfFfEfD!x1DM!x1%L!x15M!x1:!uJ%F!vL$!vY+!wx4!s?%G!sL$O1S3N!s;,HfIO3S3O!v]+F!v]6NQ3O!sE,!v]6!t4-H!t4+P!s;,IfJO3S3Q!t4+G!t46PQ3Q!sE,!t42!wiGOQ1vfN!wi4V!wi2R!wi$M!wi,RfLfKfJfIfH!wiDQ!wi%R!wi5S!|t;!u{'J!v8&!s8,KfL!s7$!vC&!#<}5!sP+!sb'!s5%LfM!x^+J!vJ4fEQ1QfM!uL'O5Q!#8@-Ng00J]S3T!#?h$!vD%?Q1@fN!#F$$NQ!#[|$!}F&!sD'M!sD%M!sD&!sB0LO2Q1WfLfK!sA%Sg01ZdS3U!#C-$O2S3Vg01[DS3W!s9%fKfJO4g03SfS3XfNfMO2!#:=&!xXETQ1vfS!xX4[!xX2W!xX$R!xX,WfQfPfO!t=$!xXCV!xX%Y!xX3!#<tBPQ!vy6PO2S3ZQ1?fP!v^&S3[!vc%3[!vi0O!vi%OfN!vi&Q3VQ!vT+NfMO4Q3XfQfP!vO,!se-Q!wl%Q!wl13ZQ1WfPfO!sz7OfN!sz%RfQ!sz%!wIGXQ1vfW!wI4_!wI2[!wI$V!wI,[fUfTfS!t;$!wICZ!wI%\!wIJ!u{+SO2S3]Q1?fS!u~2]Q1WfS!~a$!u~4RfQ!u~%UfT!u~'!vx-T!w_%TfS!sc7SfR!sc%VfUO2O3!vaG\Q1vf[!va4c!va2_!va$Z!va,_fYfXfW!t9$!vaC^!va%^!#4^4_!vdCV!ug%!uG%!ug4VfU!ug%YfXO2O3fPQ1Cf`!#Rb,3`Q1ug014oS3ap-0!#S9,!s%,g00PeS3bQ2Hg0167S3cg016cS3d!#XM$7LS3eQ1>Q2k!s%'=O1O1S3fO1S3gO2S3hQ!sT$Q!sO,=!tP%i!s9'=O2S3jO3S3kO3g0185S3lO2S3mQ!tJ$Q!s/~!s/~!s/~2GQ2HO1O3!s$aQ!#_W%Q2J!wO$!s+/LQ1>f5O2S3nf6Q!#_h%O4f2!s2-1!sY66O2f4!sJ-3!s2,S3oO4Q!#`8%!#]_9g01>GS3p!#]{U_Q2^!#_I&IO2S3q!#^-%S3rQ!#]|98O6S3s!#^Q+!#_E;!t{:2;cS3t!t{U3qg01K0S3uQ2_!tu+vO6S3wQ!#`y^3qQ3u!u|'eO2S3x!t,+y!t$,!vg@!sc%!xj$z!st$Z!s=$rO2S3{!st+|O8O8S3}!vYYQ!u^E!vv:3yO6!u?I!u40tO2S3~!u4'40!u4$41!u4[v!s_+3|O8S42!soBg024KS43!st9|Q40O7S44!xj`2Y!{h$]!#fe1!srY_!#gY/S45!wuD!}j:!}/99O6S46!tRBWQ!#i3%[O3S47g01BjS48!z`'!$%'%2S49!tu&!uk-!#3I]\!uk+:!sVB\Q48Q!tL+S4;O7O8!s$1Q2dQ2!#iY%!#iM$!#iD$pB012C!s+$Di2R4__x3!s4$Ri2S4__x!#fE$Si2T4__x!#fM$Ti2U4__x!#fU$U!s+$Ei2V4__p!#>e$V!#=b:!#>y+3O2S4<f6O2S4=!#G>%4!#U%$4>Q2j!#?r$S4?!sB&5f7!#L>'7!#Ut$4@!#LA-S4A!sQ'!sm&B!sm-C!sB&6f8O3S4D!sA+Q2u!sl1!#W}&6!sl&FQ2s!sB'GQ2vQ1?!t[$!$&;$@!u8%HQ1Vf>Q1WQ1C!#f\%!y'&If8!#E4'!$%R$C!#fA%!sG&JO2Q1WQ4Jf9!#BM$!t[,!s+J!#m50R!s+$S!s+$T!s+$U!#mM$!s+$Vf0!tV%!$/p&4KQ1?f[Q1cO2f\fXf[!s@$Q!$/,&fbf7f?f@fDfHfUfap,3HmcO@!#my&W;liafast_de!#p@$W!ud0!#sV$[f[!$/Q$Q3`O3S4!#Ot$Q4L!$+8%g02W5!w?$=Q2k!#FW'Q1Cfa!vK/MO2S4NO1S4OO1S4P!#G%+aO2S4QO1S4RO3S4S!x4%Q1Cg03U6S4TQ1@Q4NO2S4U!sx/VQ!sA&QO2S4WO3Q2A!#yx&SQ1=O1Q1!#]+%O1!s?$=g03U!t-+G!$%t$!#yx$!z_%=f1f0O3g03V0!#{h$O!|c%!#{`%Q4PQ4VQ!#{0%!#{3&2k!#{3'Q2g!sP%S4Xg03VSS4YQ4OQ4U!s[$>!s[-!#|40!sc$!uF$f0!#{U'4Zg03W7S4[Q4NQ4N!#{]%4N!#{]$Q4RQ4W!t#D4ZQ4[Q4QQ4Q!sg'!vP$\!sj$!#~Z$4QQ1GQ2kfcO1O1S4]!|3%4QQ1CQ1GfcO1!wA,O2S4^Q!$#T2!t?'?Q2C!t<&4\Q4]!sC/4X!ss&O1S4_O1Q!#~rM2F!tn&Q4_!wH<4XQ4Yfc!u%'!$#K'c!u-$<O<O<f_O4Q4^g03WdS4`fdO1!{X'GfdO1O2g03XIS4a!s:$!za$!|}$bO2Q2l!|/$W!z6$b!#MO$!x#'!s7$S4cQ4b!#Pn'?Q4b!#xt%!sO%c!#[2$2O2!s[&!t/%d!#3p$>Q!tD-Q1Cfe!{W/dO2S4e!tT3e!tT3eO2S4fQ4e!tT/e!tT0f!tT8Q1Cff!t?/g!td&!#8b$!#8h<>!#Jx&c!#Nj3!s%43gO1S4hO1S4iO1S4jO1S4kO1S4l!y,%mO2S4n!so'i!s/%g029GS4o!s1%:!tT$!#Z$&2S4p!t@&4lO2S4qO3Q3jO3S4rO3O3Q3!s<$s!ts<4mO1O2!s<&!t2$Q4pQ4nO3!s:'q!sv$O3S4t!sv+u!sv&!s/,s!s/4!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ~!sJ1!#4l'4nQ4r!#4;'v!sE,4t!s:&w!sY4!#51&!#6'%hO2S4xO3S4y!s9&3fO2S4z!s}+{!tM'{!sr<4zO3S4|Q3h!s\+}!s\'}!se3!sn53hQ4|!s`+~!sN'!s/+!u;'!uX/!#7e-4kO2S50!s:1jO2S51Q4x!#8M+52!sf&!s/+!t;5!sJ5!t;3iO2S53!u$-54!sY'!s/=!ut5!v@G!v&P!uw+51Q53!ul-5!t['5!s}=!tmX!tI,1!s/'3!xr$!tI+6!tI'6!sY43Q4y!sN+7!sN'!s/=!wq6!sJ5!v3'!vE,!uaY!s\4!ua5!{c+53O3!y}18!tf'8!tfO!x~j!vXY!vjH!{&|!w~l!sJ4!}RH!t^5!u&F!{c8!xu09!t7'9!s}=!vqY!t[-!#l4i!s$~!s$~!s$~!s$~!s$w!#q<8!$Qi%2!#pk/7O2f5!#p_+O4f1Q!#pcEQ!#hF:!#dR8!#enCYQ3uQ2VQ1>Q47!#e}%3qQ2[O3O3S5:!#ed+!#e\V5:Q2^!#o}+!tZH!#pR'5;!#g+/!v-h!#gZB48!v',3qO3S5<!u2H49Q3uQ!sS+!vM[<!vM2!#k78:O6!v8G!#vxb2oO2S5=!wU+>!t^;;O6!wn\!#tmFqO2S5?!#r_+!#Vl+5@!vI'!uc]5?!w5B<!w5I!#uQP!xvA=!{p2AO6S5B!#rd_!sz%!uc+S5C!#vxIxQ3uQ!#x{+5D!#oq$!v'X!u:E!vM:5C!#xxK!t~%!#xm'5E!t~_A!s_+5DO8S5F!{MZ5DQ5EO7S5G!x3`3q!#xe9!#u1A3u!#u1+!#u+2!#u-H!s+$!$m4$S!s+$T!s+$Ui2X4__x!$\E$X!s+$E!s+$Vi2Y4__p!#k{$Yi2Z4__p!#u`$Z!#cLD2lQ1Vf!$5z$>f0!$`I%2!#dA,5HQ1Cf3!s8/IO2S5J!#eB,5J!#eB,f0!#t;$5!$A3$!#f8-1BQ5If4O2S5L!sU+2Q5L!sr/L!sr$!#sg$Q1VQ4Hf;!sn&!sV$9!$?769O2f=!$7>&!$\#$@O3!#v7+!sa&f;O3Q!$X=0!s|+!sW7:f<!s;/37!s`6:!s`%36!sK'8Q1?f;f:!#hK+If:!$Ei0!s+P!#v1HX!#v7-!s+$!$rL$Zf0Q1?fbQ1cO2Q1?fa!s0&!u3$3!wr&M!wh,!#j4$h!x_/NO2S5OO2fbf^fafh!$<f$3f1f2f4f=fAfEfFfJfNf[OD!#vk&[3z17!s3$[i2\3H!s3&\i2]3z16!s3$]i2^3H!s3&^i2_4cstr!s4$_!$fI%4Q4Sg03DeS5P!#vp5b!#q[-O1S5QO1S5RQ1=!$?YFbQ1vfa!$?Y+S5S!$?\%if0Q20f2f`!$?O+ef_f^f]f\f[!$?OCdf!vX$T!$?O35U!$?O6!s-$<g01J5S5VQ1LQ25Q1Lg03XkS5Wfb!#{I&5Xf[!}r$Tf^p,1tQ1Cfc!wr/YO3S5!#zg$Cf\!s@,!~L$!sz&YHS5[g02=eS5\f0f\O2g01ZGS5]!$k_%5^O2!$BT%4eO1!u|-Q4df_f1f0!u}%Q!$LC&!t$&fS5_!sj'`!$C>-Q1Cfg!tw/aO2O1g03[;S5bfbf]f4faf2O5!t9,5af4!za$f1f0O:i2`3mx'i2a3mn'n200112>00012012`12an010!s#$20000i2b6count'!yb$bi2c8nextlen!s8%ci2d6curlen!s6$df]!sh-100Q1L!y]9!y>/f2O3Q!xE9i2e1d!s3$eg03CiS5cQ25Q5XQ2e!vU'VQ1S!s;$W!#|n$Q2eO3Q2i!#3U%2B!sF,!vv$!sF$!sC%S5dQ2i!sF,3!$r\'!sF%g03\M!s|%f0!vN$!uR%1!v=$!zT$!$nX'!$n3$>Q5d!zi$:!s+$<f0fc!$&B%uQ3a!#9+&!#T5$!#NE2Mf1!$?a,5e!#MzB!#KmB2^!$2H,5f!#>b+f!#<;H!w$'?f0!zO%g!$}]$2O2S5h!#6^4!%31%fefXO3!#4u$!s+$WO3i2f1H!s3$fO4!w7&2eQ5XO3Q5P!s4&25!#3zFcQ1vfb!$LU3jf0!}V%f2f_!~@&b!~@$5aO3Q1>Q3`!}z+Q5[Q!}p$`O2Q!}b-!|x+i!|x/i!#5p$jfd!|i-ifc!}|$`f_!}|1Q!}n5k!st/k!st%lQ5bfffaf4fe!}l2k!}l0!}^E!}T%!}H%!}>&a!}>1!#6kAef1!$-6$!#6h-!}F9g1b!s3$gQ5Z!#;G%!%7a,]O!y2$meQ5mfZ!~>%af`!tM$g00E]S5n!x:$!%6772!s;:HQ2oO1S5o!%4b15pO1S5q!s<3r!t,7HQ!sO5s!tV:HQ5p!sR1O1S5tp,1Fp,4mem0p,1Sp,1pp,3PBLfbfaO;g00Y4S5ug03\mS5vfjfb!$TgHfQ1vfe!{84m!{8'!zl%Q4M!zm%]fbf5!#DJ$0Q!zT65!sP$!zU5_!s^%!s\$!z<+dfeQ5Y!z=2df7!z=N!ysBh!ysKf0Q!y4%5rQ5sQ!w7?dfcO;Q5uQ5vfmfeO3!w#$!$}i9v!$}i$S5wQ1Nf8Q1Cfs!}G,!%D$/5xQ1?Q1Cft!}h/y!#>{'zQ1R!#D$%7Q!%Cr&Q1Cfv!sV/{!#]'$|!$~w'f{Q1Cfz!sJ/}!#8_+!#8\3LQ1>!#6o$~!#_MC!$Fc+4:!#7|B!v-$A!$?A+!$6_,S60!$?5,12Cf0f|f{O2!#7m-!$53&Tfu!#6W$}O3S61!#G3'FQ61O3S62eQ62Q!%8Z-{O2S63!$8?%}!|^$64O2Q1?Q63!$8?%}!$8?165!$8?@63Q63!ta&63O2Q64Q!$8G3!t:&6O!$8GU}O1Q66!$8GA}!u1'!$8G'}O!$8G+yO4Q65Q4`f~!$8B-~O1O2!#Pb2!#>S>!#eg,4O2S67!$WK-O4!#>g`V!s+$\Q49O3Q2^Q47!#Tf3!#`HO!$Wb<6O6S68!#UgK!tg'!#fm$49!$Ml$6!tu&!#V]'!#Ur[E!#U,3?Q2hQ5H!#SS'1@!w6%:f5O2S6;!#T[$f4!$HI3!#Pr<E!#PN$w!$G[$wQ1Gp+01AO1f~!#Ad$2fSO7!|u-!#Nw%i2h6heq_nl!s6$h!%'x&!%3D'!%QB'f2f1f0OCpB!#Ei%!s+M12a!s+$`i2i2k!%GI$ii2j2c!s2%ji2k3pl!s3%ki2l2Y!s2%l!s+$2i2m2R!s8%m!#7%;5wQ5xQ!#6:$!#5k,!#;`FA!%LO&tQ1ug006DS6<!s7%O2dO3Q19eS6=f@Q!%M-8{Q1uQ!sX&{!sX+!%LP&6>!#<Z&!wY$!$jF0Q1Cf|!#5w-?O2O1S6@!%LY,Q6!w[-O:!%GC'i2n3m'!v6%n!#Q[-!yJ0!s+G!wg$112`!s+$!%TP$j!s+$!%K4$!%J{$2!s+$!wH;Mfvf5f4O3S6Ag03^@S6Bf7fsf4f?!#;@'6C!#=K&8f8!v]$J!us$fO1S6D!%P&$6EO2S6Fg006gS6Gfn!#\2$?Q1Cfu!vI,!#;t%Q1Qf7fB!zd%O5!#N0%6HQ1VQ4HQ1Wf6!#B^0HQ12!#Cp$6I!#BW,6J!#8]$KQ6K!sb3qO1S6L!sF%M!%8?-!#]y5:!#Z]$:!$z,'S6N!#:W'1T!%YV$Q5}O3O3S6O!vY$!%Z0+!$QS+!xm$!%Y~%6PO2Q1WQ6P!%Vd66Q!sY$!%Y'0@p!%Y'&6R!#;H%RQ!%Xf56S!sc$!%X72Q1ifA!%X2%6!$sJ$Q6T!tL8Uf;!{A&CfAf@!v&%!#B@JBfA!#B@&p+01DfB!#FJHF!%W93!#I='!%X-06V!yk&WfE!#Fy2p+01G!}E4!u@$!}H/X!}H%YfD!}H-XfCfN!%4RIHf!sn$Z!#\S36[!#Ew'n!#EwWDfC!v]/GfEO3g03_S!%13$!vq%}fDfO!%6O%1f?f>!#U{?!#UfD!#U9,!#D]D!#|x:5Q5f!#<BLS6\!#84&g!|v&!v^$]!}-,!|x$^!%K:$3O2S6_!#<+<S6`!#VC%p+01Ffxp+01EO4!#E\-fN!#;K&OC!zP-!zG3H!zG&!y~$!#8R%6V!#9+,afG!#9+00g03`lS6b!tC%1!sF&!zS&Nf0!zB&E!zB/cfEfP!%;]$O7!yy18!#`V%6dQ28fJ!s2%e!#Lx4!yu'!uC>IQ6WfH!t}2Q!tx%FO1!sA&!tx4F!tx/ffFfQfE!zY$!tx1!to%K!to%g!to;!~\GKQ6W!%:4%S6h!~02L!~08H!tr/i!%:M1Q6ifHf!|C&!~,$!%9q,!}P1!vU/6h!vD4HO1!tg&!vD-!t+0!v24!%;?4!#DF%!ui0LQ6WfK!#?f2!tC%IO1!sA&!tC+1!um&I!um/jfIfT!%=/$!y[3!y^$N!wa%k!t^3!wYGOQ6W!%9|4p+01P!wV8L!tg/l!#6`$m!%:=,Q6lfLfW!%7r%!wY$S!wY;!tW0NQ6WfM!vG13!vG&KO1!sA&!vG+4!t71!|j46!v2%nQ!%;C4!sh&5!uH&M!uH/ofMfX!%:%$!sz57!sz%pQ28fR!s2%q!t'1!w8GSQ6WfR!w87T!w88P!tn/r!w8%sfQ!w8-rfPf[!%8vIU!u-%t!#Yh;!wj2Nf7!tV&O!tV/ufOfZfNfMfL!vF5:!t2%vQ!t53g01YBS6w!sx&Q!sx/xQ1EO2g01YdS6!%?/%Q!s<%3Q5]!s1&2O2Q5]!sf&R!sf/z!sE$Q25Q!sd+!sL%S!sL/{!sv%!%8k26W!%8k%S6|!s=+=Q25Q19f1Q1|Q1v!#]l0!sV&!#A+H[Q6WfZ!xa,S6}!xd,\!xd8X!u+/~!xd$70fY!xd-~fXfc!%6V+S71!xg@]!#_N6S7!xg8i2o4Hms!#J\$of1!vn0T!th-73!vn$S74!#6Y&!v]/1|!vD,5VQ1LfW!#rP;!vO1\Q6W!%9b4p+01]!#ro%!%8_,!#MY/!#rj$1XMS75!t56!w?2fYO3Q!uz7f>Q75!tl;ZQ6WfY!#4Y0?Q!%uq'!t}/[f0fX!}I+?!w`38fA!|:$76Q28f\!s2%7!}R=fXg01XgS78!ta2YQ6WfX!ta1>Q1|!s:&!ta/ZfXfWO3S79!td&>!td5!#C,$7:Q28f[!s2%;!td1S7<O2S7=O2f0Q78Q79Q7=fRQ78!sy'7<g03bB!s5'1V!t,,>!#PP,2Q1aO1O1S7>!#Bh&JQ7>O2dO3O2Q6G!z5&V!z5/?!#Nz'!sy65oO1S7@!st-@!st,fa!sa?12Q!%|n$S7A!sf-A!sf-U!sf@eO1S7B!sa-B!sa-T!tICe!tI%C!sf-C!sf-S!$xe'!sc06D!sV,6D!sV$S7D!sY%VO1!$pe$!s$%f6O3f5O4!s$'!#4#/7!#Wi$7EfW!#3m+7?fVfa!%G+$O:g03b]Q!sH=!#Kh$!$4}5!$Q]1!$WV+1O3S7FQ3j!$Q`&7G!sS&!s/~!s/~!s/~!%@r~!%@r$67!$NK-!%@h=3n!#h0-!$O$0!#h<_69Q3u!%3w+!#h1s7O6S7HO7S7I!t&D!%=_C!%;sD!%;LCQ!%;$-!$'6A48Q6!$@M6!$@G]E!$?`6!#BX$0Q2gO3Q4=Q4AQ4EQ!%3w%Wf6Q1Cf7!#74+O!#c?J!$;oB!#j%$!#DG%cO2S7Jp+01Rp+01N!s=$p+01X!#j5$3flftfufyf}O<!#UV-O;O!%8[$oi2p2E!%xp$pf0O1Q2yQ74O1!#@97!%Ut&O3fZf>!%Qg%a!%UT'6!#505!#qHI3O2S7K!%Im/7L!|5E!$MHV!$Fb$!y;,6!|Nt5O6S7M!}OE!#\Z-!u$B!$3M/7N!{:X!{-2!{$$2gQ60!$Db/VQ4<f4O2S7OQ6_Q1?!$Fm%!zlLEf0Q!zS%Q!#\t'Xf3flp+01K!#q]/WS7PfOQ7PO1!%f&$fGO@!#FyF@Q6=!#JJ&!#n@&!#IQAB!#C$$Q!#IT4R!#GK6!tTGA!%[37!#HO%!#Ku5Y!#B|-S!%[I1Q7SfYfd!|c%!#on,!tg1!teG]Q6Wf\!te7^!te8Z!te/T!#@m$U!%>>$!th&TfZfe!%]8$!#SBC_!w-%V!#G02W!#SE<!uC?CQ1vf]!uC7_!uC8[!uC/X!w&$\!u@-Xf[fffZfYfX!#Yn$5!tc/!tV>DQ1vf^!#JZ02!#L=+S7Y!tj/`!tj8!$FH,S7Z!tj$]!tj-Zf\fgf[fZfY!w+-2!w+38f4!w%%[Q28fF!s2%!%d~<n!yIGaQ6Wf`!w+7b!u@8^!u@/]!yI%^f_!uC-]f^fi!$K-+S7_!yL@c!u=%`!#YhJ!#pD8v!u:+!s:&4!wh/a!#3-%!tX'4!tX26nQ!#o,4O!#c77G!$N2-!s:&5Q1|f1!t:&b!vb/cf1!vb6_!vb/c!x|$!$Kh,7cf_fj!$Ni$!x|-5!u&3pQ!%~]4!#4lHeQ6Wfd!xb7f!xb8!$Q\,S7d!xb%efc!u%-dfbfmfa!$;>$S7f!#30A!&;V$7g!xbK!u40IQ1vfc!wH17Q1|f3!wH&h!uH14Q!t^-8!vd3vQ28fL!t^%i!#i$9!so$gf5!v96!$Qs-7j!x9$!$>O,7jfcfnfbfaf`!x9-9!~75;!tP%k!#jU5!x@GiQ6Wfh!x@7j!x@8!%C|-7!#hu$7mfg!u0-lfffqfefdfc!#8GCk!#^z6!x:;!td$if7!td6!%F{-7n!td%off!td-nfefpfdfcfb!td-<!vn5!$=X$7pQ28fP!s2%q!vw5!sd$=!sd5?!sX%r!#j<3!wRGmQ6Wfl!wR7n!wR8j!ul/s!yY$k!ui-sfjfufifhfg!wODo!wO7S7t!wR:!#_Y57QQ28fT!uv%u!us2!#ai7!us1pQ6Wfo!us621!us8m!us/v!xa%wfn!uv-vfmfxflfkfj!uvDr!zGIfA!#cD=oQ6Wfn!#3e0B!#9C-x!uL/0!uL8l!uL/y!uL%zfm!uL-yflfwfkfjfi!uL-B!zI5D!wQ%{Q28fq!uUAf=Q!#d#3nQ6Wfm!u0&!#O8+AQ1|f=!s=&!zb0of=!uG6!$SI-7!#k5$80fl!uG-~fkfvfjfifhO:O3S8!#Hb&A!uJ3:Q28fp!uA5S82O2S83O2g03d8S84Q1nQ!u'-SQ1v!uB&Q7}fEf9O6Q78Q81Q83f5!#e2%AO1Q82f!tC'5VQ19Q6tQ1!&@;$9f0!vi%2!%[2'gfL!$]R&:!$=d%2S85O6i2q2Hr!sJ$q!s+$1!#aQ+i2r4Hfr!$T=$ri2s4HSK!s4%s!si%!$]H'1012!s/$0!$>3$fi2t4HSI!sT%t!sTEu4Hms!sT%u!sT'11!sT;v2m!sR%v!t$+!sR-!$PZ$!sR'w2R!sR%w!sR=i2x1epB212!&[b$o!s+$pf0O1n10212g12101021112x1112<f7O1!sX$g!s+$1i2y4Hfr!$@E$yi2z4HSH!s4%z!uuC!tB%!um+!vC<{2R!sx%{!um?212xi2|2_!&R+$|i2}3HB!|O%}!t3?2!t3$~4Hty!$?@$~i305Hl15!s5$30i314Hd!$C3$31i324En!s4&2i334H!$CO%33i344Hmn!s4%4i354Hmx!s4%5i363H!$D9$36i373HB!s3%7i383Q19!s3$8i394HSJ!sA%9i3:4HSI!s4%!$d>$!$E/%!s+$i!s+$k!s+$!$Dh%!s+$!$@@96AQ!$?u0!#jK&!$?W$6HQ!$>K$6MQ6NQ6OQ6QQ6SQ6U!#;cFDQ6afC!}z%!$D/0E!#6H7A!#4#,86!#4#$7fB!#4#+86fAfL!&Mi$!#8n@!#M@4S88!#;`6!sK+!s+e!$Do6!$Di5f`Q1Nfiflff!#BQ$fbO7!u@&j!#r{1j!#o=%7>!$=X$89!wd%m!#pL3!sP+@!sP&:!sP%f!sP=A!sP&;!sP%e!sP=B!sP&<!sP%d!sP=C!sP&=!sP%c!#q\0jQ6E!s?%g!#qB0!#BIH1v!#BI4ftf!$`I05Nfg!$`I$if<O2!$h>4p!y|/>!#Ba28>fjf<!sl$ff!$`e4!sz$!sx3r!sx/?O2O1Q5bfmfhfkflQ1Cf!#C|-8@!$a8-8?fkf>!$a8P!#Ci,2!#Ci2l!yW2mQ!yI'p!w{4mQ!y;'i!sB7!y,&h!sB7<!x4-!sB3=!z70!s?,!xi'j!xi3!se-n!t}+q!t%4n!t}+j!sB7;!uA;n!t}+h!sB7=!uA0!s?,!t}'k!t}/!zfGqQ1vfp!zf4x!zf21Cf!#Dh-8Afk!zu%mf@!zu45y!zf$o!yO,5yfnf@Q8A!#GR$!zf3!sk$!si1{!zW'qflfofpQ1Cfn!tP,!$hf/{fofB!$hfls!#FJ?!{'1!wI+p!xz+s!w~4q!xz+m!sB7!xz&l!sB7<!xE-!sB3=!yv0!s?,!xz'n!xz1!sc-r!t_+n!t#4r!t_+m!sB7<!t{;r!t_+k!t_1r!t_+o!t_,!zYGuQ1vft!zY4|!zY28>fo!zJ%qfDO!#6A5x!zw/B!zY$s!#5&,BfrfD!sl$fn!zY5!sz$!zY1}!zY'ufpfsftQ8?!zM0}fsfF!zMmw!zMWt!xP+!#6H4u!xP+!sB8<!ws-!sB3=!yL0!s?,!xP'r!xP/!sa-v!tA+!#6$4v!tA+p!sB7=!t]0!s?,!tA's!tA'!yiGyQ1vfx!#XO6A!#=/2yfs!yl%ufH!yl'6@fw!xW,6?fvfH!sP$fr!yP5!s^$!zJ3~!zJ/C!y_'yftfwfxQ5{!#<\/CfwfJ!y_m{!y_Wx!x$+!#5-4y!x$+!sB8=!y&-!s?/!x$'v!x$,!s_-z!s{+t!s{4z!s{+s!s{1z!s{+w!s{%!x{G}Q1vf|!x{7E!#3i2Bfw!x{%yfL!x{'87f{!#Ic/zfL!sP$fv!x{5!s^$!yY$YQ5bf}fxf{f|Q5}!x_/6Xf{fN!x_lp+0!$Yl$!xbS|!wI+v!wI4}!wI+v!wI1}!wI+z!wI'!s]-~!s]+w!s]1~!s]+{!s?%!w~Dp+01BQ1v!#NB%!x+5I!x+26?f{!x+%}fP!#8o36cO2O1!vJ$!wP-cf~fP!s`$fz!x<5!sn$!#Oy5G!~</D!~<&!t~$f|!t0%!u&$8C!~E0D!wo%R!xgp!#`'$8E!xjR!to&!wr&y!wr0!w?%!wu'~O1O3g03e?!#DQ+}!uv,f|!w9%~fQO2O2S8FO1g03KBS8GQ!%7M$8F!%<@$!s4,6!yN$!sG+!}3&Cf}!sr$!vE&!su%H!sb0H!sb$!ySJG!yS&F!yS7N!#Fw3!z-&!xG,I!vC$O2S8J!td&CfUO2S8K!y'8J!sb/L!z''!&v;+Q8L!ww%UQ!t%&!u_$!z44!t7+Q20Q6m!yp&G!tm$!sx%!uJ%!tC$D!tC/M!#3k/l!sS$fW!z,pI!#3nP!xK+!t|%@!yN-~!xZ+A!&cH$S8N!xZ%5VQ!%=eM!td$!xX&!$d4$S8O!x[2P!x['f!vs&!vp%!vJ2FfWQ8!sV$!xz%!w`8EfW!xl8N!wO/P!~q-!xY$!~Y$!x1$HQ6f!~t0P!sA$fY!wmp!$fI$8Q!wpG!s-$gS8Rg03ef!}@$6p!zX$2S8S!wj&BfTO2S8Tf0!#8v'25Q8S!}T0T!s4$!#8`'25Q8J!sG0K!s4&!xCHJ!xC&I!}u7Q!#`916o!}#'H!xE-o!vz%XQ6c!wL+C!#qyBp+01L!{MU\!yR'O2S8U!um/!v`%FfXO!%Jy%!yi&!vC'5\!#ft$S8V!sF&!%K/%!tM%S8WQ1!%Ka&!sX+!$mp$8X!sX$S8Y!sR%Q8YQ1!%KM%!s8%g03DE!sc%f1!%KHI8W!ui$!%KH'!#:Y%Ff2!tk$!s5'O2!u@4]!u@'Z!uw+1>!tz$3S8[!uF'\!s>&1f0O3S8]!sd'^!uC&^!uC'^!sO&3f2O3S8_!uI+fI!uIS\!uI1!yw$f\f3!ts'!s7&O3S8`g03fip+01Op!$Eo&!xI$R!y1$p+01K!sU$p!~='HfX!v0$!$we%6\Q!$tu/Tp!~\'S!$tx1ffb!%=]<!%=SE!%n&VY!&aX,nO2S8a!$NI&!sudpO2S8b!$O@'!s^LqO2S8c!$FR&7O7S8d!$MKK2^Q!u9+!$E,BS8!&Gg$!%+V&0!'9X10!'9X-0!'9X,?f1!vL$!~p-CS8f!y_%Kf}O!%@v0!$Ji4!$U:$!&:v5iO3!$Xj,8g!sP4|!sE/h!sE&!sN6!sx+h!sx1i!sY'!sb4!s/,!sA>!s/+i!s8=!t$Gi!swE!uB,y!u7,!sx=!t;[!$Y\'S8j!$YCD!s$?!&%=?3Q2M!$YM,7L!%BQP!$Nw95>Q7MO7S8k!$N_B!$Nv:!%v]f!&pp+8l!}_L!%v]/8mO!%v]~!%v]98l!%v]J!t~&!%v]'8nO!%v]g8m!slE!#7-98mQ8nO!&l]C45!$\VF!#6x$6LO2S8o!#6x+!$\aZES8p!$TP0VQ6]f3O2S8q!#>E&!%r@73f4!#6p'3!';m45M!&jv+8r!sN&4f5!so54!'Fq$8s!sf04>!sE,rO3S8t!s?&2lQ8tQ8sO!%Hy,5O2S8uQ1Wf5!v9$O!#|wD!$VC7S8v!$^$'!'9V$!#?/0JfhfpfqfufyO9!#9/-p+01Bf2f0!%4H>p+01PQ6=p!$}I$!$84-0Q6a!s=,!#Ff$6B!#:D$S!t\&T!tZ%,1tQ6{O3S8!$}C&K!#L1-!#HQ$p+01I!#~F$!#GH%8f0Q7DO2S8yQ6G!sy$O1O3!#Gm/6d!#Gm%!%%y$8z!#Gp;!%4c?p!$a^$v!uf%!u^3W!s=,!u^1!uV%!u^&O!u^$73O3!#OK%!#C@$!uI46EO2S8{!uI&N!uI=S!#J8?!#LJJS!uM&!%+S$S8|Q1}O3S8!$zZ,Z!#LP$7E!u}$!#LC+7!yl$Pfa!#PI%!sS$L!#LCF!%+G$8~!$,Z390!#LI:!w[-8|!wD4R!wD6V!tl$!wD&!u,$Q7?O3!t{1!wD-!w:+P!w:7!t{5O!#gn&!vq3T!vq&S!y@11!tz&S!tz11p+01!s?$Q!tz&R!tz$!{p%W!{p-91O3Q6up!}w+!yR21!yR%92!u>&Q!u>4!wG+V!yR9!yJJW!uW&V!#Rn6!$^[%7Up+01U!yD-!uR$TfeQ6zp!$k#&P!yDGY!yD$93!#RdJ!t}3V!t}&U!wV13!wV&U!wV14p+01Z!tz$!wV&!u;$Q7TO3!u11!wD14!wD&4!wD&T!y\5nQ!u;7!tF&5p+01[!t_&!tF$V!tF%XO3Q6{p!#O\&Q!tF25!tF&5!tF&U!tF5p!vg&!'C{$96!tR3!xeJ[!vf&Z!xe7!$]w%7^p+01!%2Y,7]p+01Xfi!#35%!y,$T!xeG]!t|%7!xeJ6Bf7!s]$p!z`%!va$X!|Y-]!|Y/8O3!s=&!&{\-99p!#7]&S!w,/6F!v{&X!v{5vQ!tq5!wg09!wg&:!sj&Y!sj47k!ui&!'E%$9!%-}1!weJ_!we&^!we7!$\z%7e!vA%!we,dp+01\fm!}V&Y!u\%!weFa!tz%<!#l]Qf;!v,&=!v,&[!v,5pQ!s}3fff=!uZ$!uW$!u:$Q7Xp!}`'!u+%f5f1Q1?Q7j!uR$O2Q5P!#YF%]!#D7%!#Se&!vN%!%YP4!s>$O2S9>!#Aj%_!$xl$9?!#8<'!+2j'!s@&@O2S9A!sA'?Q1@Q98O2Q1WQ9!vG$\!sa%!'IZ/!s>$!ut%4Q3!u?$_f0O!'Q,%O2i3;2nlpB013;Q78!u-0^!u-:^O2!u'&^!ti&B!u'/!sM']O2S9C!sP&]!sP&DO2S9E!u;07ZO2S9FQ1WQ7!w'$[O2S9GO2S9H!uD6[p+01Z!uD+!wj%O2O3S9IO2S9JO2!#W2'!$~G2!#Sz17F!#W2%lO2S9K!sE&!s/~!s/~!s/~!'Je~!'Je%!#V>%4Q67O4S9Lf4!#VH0!#VN%K!'JR-S9M!s51N!%0ua!&Mq%XQ1>Q6!yb$O!%1$`!#QJ@_Q2^Q!t1,68O7S9P!t9Z5>Q7HO!&SpxYQ3uQ!&SUC!#T2E!+-=+!~j$Q!#Vg&9RO7S9SO7S9T!#[%~!#[%B!'FF+9U!su+!&R3~!&R3<9U!#ZT,!&Q^H!&Q7D!&Pp,9TO!&OPf!&O6%!&Nl6!#oU%3O3Q6;Q!%,}$7O!&M&,3!#9U04<Q1?f3!%n$'Q!'DA,5O3!'Ck'!s+%Q4F!#Xs+9!#A;$>f7f6!#Xs-2}!sY0!sJ&!#Z1%!+&M%S9WQ2~!td,8!%om68!#j-$8!tk+!s~/!s+J!%{4=!s+$Vf0Q9?Q1WfqQ1]O2fq!#=R'_p+01`fDfpfzf~p!#}D&Dp+01Hp+01LO>!#kR/78Q9EQ9J!s/$CQ9D!#kd/!#q'T!~Q>!%5h83O6S9X!#4>,45!yxHES9Y!y`'VQ1Af1O2Q6]!vc4ES9Z!vN$!v=$fzO3!#nJ;!udl9XQ9R!uI-9R!uIK[!uI+f1Q9!+8[%1!#5\%\!uS7]f0Q9>!uS8O4!xD$HQ9I!s/$FQ9G!#A#5!%<v9!#<]/2!#<S'!#<3+^!xz^cO7S9_!#44B!#l5,4:!#4$O!#3t7!y=$2O2S9`Q1VQ6^f4O2S9a!#E4%5HO!&,N@!}42!#E&-!}2+^fvfzO6!yz<!w9@!%A1,!#p5'7K!#ovF4;!#?_|!&j^%aO2!#=n&!%@P/4;O!%?WcWQ!+A9$Q7OQ1WQ5Hf3!wRB!%?7+!~8&p!#Sn&^fF!wH3O4fs!$r4$fofBO6Q!#X}$^fo!#Jf&p+01ZO5ei3<3HlepB013<!#J;8!#Fk$!#w4+xQ3k!#J8'b!#G2&!s/-!#G;/!|t8!#uT$!|o2!&9+`\Q48Q3z!#El`45Q!%F'F!#E?<!&9D0!zy:!#E?U!'e_$!$&z`!sj&!$&oH!sS&!$&d-!uN+!v[;!'`zG!#sp%JO2S9c!#sp3!|dTB!#BB7!|m$!#`e&]f4O2Q4=!#@W+5!$'n15!$'n-5!+>H/!&/Q%Cf4!#]9-d!#VZ%d!u?$!#A&?!}|8!#6V+B!#6V%!~$$\!#6V$\!#6g+fEfufyp+01O!#ry0!#6b2!}3%!$%;-!$$\$!}5+!#:\[5>!#:\%e!#:\Cd!y9D!#z'G!y-2!#;JM!#;A-6]!&^|$!xS'1!xc21!xc/1!xc06^Q1Wf2!xK9!#;i1!x3$!ww+\!ws'5!ws5Q8pQ8v!sV+!#_,+[!s[%!s<$!$Ow$p+01K!x_1f{!&II$fn!y;%Sp!#h[+C!#b|Ef?!#x[%!%C1%!$zJ0!&j=$Q7op+01!%BY-n!ty$fp!#_-&!t~$!$z5A!#iR3S9f!#bp'!%PfQ@!#m7%b!#e#6!%=a%7m!uN$!u+-l!u=$fq!#ip%!|k&:O3Q!%R@6!#fZId!#fZ%c!tY,S9g!t\,kf!$~-6!&jB-9h!$E,&b!t{,9h!u4$frQ7cp!#B@+!#f|Ef!#sG6S9iO!#we<!w-<B!w-&!%G'7l!uP8!&sY-9j!uP'!%G',9j!ua$fs!sW&!+/d,p!{g+!ybB{!uV5k!x0/!uI>C!uI&!&]`%!%QL0m!uI8!&e=-9!%D4$9!ys$!%FA,9!ys$cf!#o9&!'lR-9!|=$`!uT$!uO-!%Qn27[Q!+Qx59o!uO,!zQJh!zQ&g!zQ/p!u\,o!u\%80p+01!%De-~!v7$fvQ7!wj%!u?$O:O3S9q!z5Cj!z59r!z5;!wa6E!wa&!u-&!%QE&!tJ+!%QE528fG!#oT$s!tJ5tO!#~F6fF!t5&!%I~%!%Q@/20!%Q@$7z!tW$!v:-y!vK$f!$/-&d!xN/up!{I$+01!%H=-!%Q@5!&CK59vO!#x4Jl!xF&k!}D623!zy8o!tu/w!}D'j!zv-wp+01ifz!#3x%fp+01eO:S9x!#3qDnf!$QxM!wJ0H!wJ&j!wJ&h!uA14Q!tM-!%QB5!&>>4S9y!xZ&!si$4!%Q<62!+h;-9z!v+'!%/%,9!xe$jf{!#4T%g!v1$!xB-!%QI27kQ!%Rm4S9{!x@I20!x@&!%J$77!x@72!'0r-9|!u:'!%J$,9|p+01mf~!~-&!u?$i!#90E22!x=O!tq$6!%QV62!'2w-9}!tq'!%IM,9}p+01lf}Q7s!tl$p+01h!tq-!%Q`2!%QW$O!~H%!$3b4:!+Tb$!%QZ47rQ!%R-2S:!#}LI24!wc%23!wc7;!wc8!%t~,S:2!up&22!up,:2p+02!v-$C!}2&n!v;$!wfG6!wfN!%Qj;S!vc$:!$-l1S:4!%QmE!uY&!v4$6!#9S,:5!v7,>!v78:!v7/6!v7'!$c%,:6!w9$p+01F!y6%!vD$20!v7G9!#9r7:7!v:5!%R1>!uL&!uT$5!#4F%!%Q{/=!uQ8!+/B-:8!uQ'4!uQ-!tr$3p!&NS$!sZ$1!#A&/20!~b$!u`-!%R?27{!u`&8!xqA!%R95!uD&!uL$4!uL$S:9Q!%R'/2<!%R'62!+1J-::!uO'3!uO-:p!{D$+01D!#69%o!{8$O:O3S:;!uC&!%R87p+027!uC5S:<O2S:=O2Q!%R6$:9!#9&'R!#9&$!u<&Q7}fN!%R9&:;Q:=!%R9/:<!%R917uQ!%R9/!vl%2!tO%012gfG!$b6%:>Q2:Q85!%~?%!%R13!s6$!%RM$!%QyC!s+$t!sLH!%QiC!s+$!%QcC!s+$!%Q]=pB212xi3=4HfrapB013=i3>4Q19!s4%>!t|Ci3?4HSJ!sT%?!t87!sT1@4Hms!sT%@!uZCi3A2R!sR%A!u:EB2C2pB213B!s8$fi3C2C1!s8$C!s8%!sp$B!s+$C!uN=i3D2C!sX$3DQ5[Q8SQ8TO2S:?f0!xt%3Df0!+b#$25Q8N!$xp$!$sJ%6Q8R!s/$!#5\$!$t?%!$jj%!sO$!#V\$25f!s6%S:@!s6&1!s6&AO!$kN&:BQ2lQ:A!sG&0!$zf&!s}+!'8+%!s]$C!s[%Q:C!t1,3!tA%:@O!$kc+hF!$i@>i3E2b2!u\$Ei3F2b1!s2$F!uJ&:BpB113E!s+$Ff0Q8JQ8Kf1!uN-Q8J!${z%!$q9'!u+%!sG+5\Q6Xp+01B!v2'!$nu-DfV!vI/?!#;e$8MO2!+fK'p!$um%3O1!$ow,8U!ss&!#o@'!s=%V!wg&!'7e%S:DQ5g!sC'X!v\&E!v\'EQ6!$ld'2>]!$ldC!+:S&!tD%:!#[9$?!s+$>f0Q6f!t{%1O3!uB&EQ6f!$5{:!#oj=7K!#iubYQ2^!&1?+S:F!#p,}!&{/&S:G!#p$1!#hd8:FQ68!&{^W!#f^:?f0Q60!#pM$!y^$f2Q5IO2f6O!#pTG!s+$Vf0Q2yQ8`O1!x+&J!#yn$:Hp!$qF12fe!&0{0!#4$3C!#3<,!{Q%!$}q%!zs7Z!{h&yQ8[O1S:I!z{'J!s:$]!sp,^!{$&K!sH'LQ:K!sK$_O1!~T,h!#:o&M!{3MJ!{31p!$~v$!~L%!}A-GfY!+ph$!{9,!$>9A50!$mT,jO3S:N!#s5&:O!sS&!s/~!s/~!s/~!$>G~2Mf4Q9MO4f4!#|\1!sN'67!$>,/:P!$miG!&>oV]!$>F+14O2S:!$:H&O6S:R!#4c|!t6+!#wIG!t6::G!$>HG!vNu!'ha':SO6S:!$=`D!wJLHQ1IO1!$$x'S:!$=4+!$=l@?!$q70:V!$=a]!uGE!vZ::U!$q7J!t~&!$q7':W!t~_S!s_+:V!$q7[:VQ:W!#<+D3sQ:R!'gf2!$?8_B012Y!'g/9SQ1>f0!#8T$!$>B&:XQ!$2\$5!#uu&f7O2Q!$pN,7O3Q!+]$0Q!+]S,8!$>w/!+\a/Q4B!$?d'Q2vQ2lf!+^O&7!s^0O!$>VP!$>PC!s+$Y!$pe'HQ6jO2Q:HQ1Wf\Q!$4P&K!#;H$\p+01Jf2f[fefmfnfrfv!$>U0!#>N8!#<y,21100!#LN$!#KD$!sR%!#G++@Q86!#G+1BfT!#G+$g03iIp!#xg&Fp!%BU&Jp!%9='p!#y7&!%CM$fPf}!%2]9L!$@u$K!%2Z1^fZ!#zE&eQ!%,a&CfuO!%,a5!#zh'!#Fs&!$tB&!ti,Bf`fhfifmfq!#zf1yf0OB!#`#,!#iu5H!$t=%!'%G2!'1B3!'1H12Q1xO!'RG1O1S:YQ!'&Q':Y!'&Q+:Z!t3,O3!,`c$FaS:[!%0V%!uC+D!$bh%Fp,1tQ8xO3p!w:1O8!#i-0!$r=&J!#Zc8!}8$!$t[88O!ue4!u5$O3S:!zE$!'&9-!tx'L!wB,!tx&G!tx$6l!tx%!y9-!tx5!%Bu6!to%!#nkIK!#iQ%!'&F%:]!#y41Rf0!%F85GfY!%Jr%s!%Eq%K!u<+!{R$JQ6i!%J`/r!sA$f[!%Eq?!#ayC1!,>D$:^!#iuJ!wc-:]!wc-!wU%J!wU6Np!$J[&G!wU&I!yO%P!wU%!|4,D!wU5!tg7!w=8L!w=&!''r3!tg%K!tg11p!%?#&!#LA$!tg&J!y>%u!tg%!#3e,!tg2!v\+!'+%$:_!ts3!yBJO!u'&!'+/7V!y?8Kf]!%LQ173!%L?,!uJ$Jp!$x\&NQ6l!yL/7!uO$Mf_!yLb!,@#$:`O!#uZU!ug&!uo$!',G3!wt%M!wt14p!%Cf0!wt&M!wt%z!wt%!#QW,!y]3nQ!tx5!t%&5p!%'C'!t-$Q8wp!%Dq0!ss3pQ!%&Q2!x[9!%#U2!x95Ofa!x9%70!x+&!tW$!&eB+RQ6r!~R0~!sA$fc!x+C!%#Z;:[!$sX$Up!%Gg'!vk&P!vk$99!vk%!v'%!v$$!uv3v!$~v3g03jff9p!$G/&!$6J+W!uA+Pf!z],!%0y+Lf1!#=,9Y!tO+X!#=01kfafg!#=24Pp!%OE$!#=5CR!#=5'!tv,Ofmfufvfzf~!#=51op!~]$E!~/Ff;Q!#<1$!$}'11g03lAS:afdO1f!'$24]f!xm'!%/{%!td'SQ6x!#<y+mVS:b!#4g$Y!u4,fdO5!}Y5f=!#v0J!uNG<!}L&V!#6Y3afe!uI8^!uI+!z#$P!t~+TQ6z!~7+!uD&Z!uq+Sfe!uD57p!u>E!#6mIX!#3|%W!#6m6_!}Z8Tff!#6m198!#6m,X!uP+V!t#%99O5S:!$7\-8!sD$fh!#6p[!%$k4!#=2=!x3<>!x3&X!x36g!x38`!x3+!%3V$p!x='VQ73!x33\!uz+Ufg!x36:!u:?!u,>?!u,&!'1e12Q:afh!u,8af0Q:c!tl+!~H$]!u<+Vfh!tl27[!$BA5!tl,!yqJ\!yq&!&kz7c!yq8Xfj!yq3n!yq-\!u&+!$Va$Q7S!#8Z-!$;b$Zfl!yn];!ynK!w^6A!w^&[!w^14Q:afj!w^8c!ye+!#5{$p!|M'YQ91!ye-4p!$@[&!%%9%j!ww26nQ2!ye8!tt5B!tt&\!tt15Q:afkO1!&e&%!tt/df!wF'[p!{8'!tV$ZQ6~!tt-5p!$@$&!%'4$fk!tt3p!$BL5!#DGK`!ye&_!ye7g!ye8\fn!#?4%o!u8&`!u=+^!sr%98!#D:/!yX$^fp!#D:ab!$:k[D!we&!&oc17Q:afmO1!&eG%!uq14!uS&!%6S%!|7']Q7X!we-!tg$cp!$Ks'fn!we3vQ!$A04!$;O,1hf5!t8&!v|$Z!sr+^Q7Z!t8-9p+01d!t`+]fo!#3f2k!$@L5!xu9!$Lm2!xS5`fr!xS%9!%t%&d!tq+!s5$cQ9n!#3,/l!sA$ft!#DaC!$LV;!t]$jf7!t?&ap!$s30Q7]!v,-<p!$><&a!t~'!v,2p!$?k5!sc&=p+01h!uB+afs!sc3r!$>t3!vh:!$I+1!vh5dfv!|=&w!uO&!tG$!yJ$f!u;$Q7!vh07!}G$ffx!vhD!$I1::bf?p!$??&!w~$cfu!uX3QQ!$=>2!tm&g!v6+e!tW$Q9uO5Q1L!+0J$T?S:dQ!'cC-+01i!'c='+01hO8!sQ%UJS:eQ!$<,$!sH%!sD$4!sD%VTS:!uv$hO1!s8%]BS:g!sV'g00=VS:hp,1p!'}h+!,XT&!'dM$!-BR&3niS:!$@1%1O2!%>|+>g040HS:jQ1>Q!sH-!se%!yb%5u!'eU-+01i!s>$g00Z;S:k!u3+g00<1S:l!z@&!s?%Q!to'!sx,9!#b&&;!sz&!'3Y$aQ1:O1S:mO3O1S:n!sL,!}:$1O1Q!sB%!wX->!#55$!s$'!uI%Q!uD%!$Bq$iO!{;$gO3fsQ!w^5k!w^/j!w^$Q!wY+l!wY'k!wY$Q!wT%k!&M{$!wO+lQ!wJG!v{&k!wE2Q!w@/k!w@D!vz0!tm$Q!w61l!w68!vk2n!vkJ!v%-m!v%'l!v%/l!v%2m!v%Ol!v%?l!v%Dm!um/m!v%6m!v%Go!v%F!yl6m!yl,0!vC,o!vC'n!vC/o!vC120!vCOo!vC?o!vCC20!v/-20!vC5!t[-!vC=22!vCH!uf&20!uf21!ufN20!uf>!sC%!uf@1!uR/1!uf61!ufG3!ufD!y%521!y%0!v$$2!v$24!v$O3!v$?3!v$D4!ul/4!v$64!v$G6!v$Dg01MWS:oQ4KQ1WQ1E!,Pr'O2S:p!vG64!vG+Q4KQ:pQ:o!%Iv'24O2S:q!#[f$24Q1c!w286!si,!sS+5!sS%!ss/5O2S:r!$t6$25!t,&!su68!su-!sU'6!sg&!sw+!+#~'p+02:!uY$2!$K+%?!$K+-sO3S:tO2S:uQ1WQ:tQ1]!tD8:!tD-!sQ$!t//;!t/0!&7v,S:vO3!sy%!ua-1MO2S:w!$vq%M!tA;<!tA-!sS'N!ss,!sV,g041Zp+02>!sX%D!-@t,!s%$!-@u+!#tw$xO3S:y!zk2g043:S:z!so,:!$QC&!sK04ZS:{!t<7b!t,'|!s]76:S:}!t&-!sK5!um&>!um+S:~!sn57ZS;0!sN1!sK598S;1!tr16O1S;2!sS7:TS;3!ul3!sH0;lS;4!sH1!#6L-O2Q:~Q!vo4Q!vj%?!vj;Q!ve%?!v-<!vN%?!vNB?!u~;Q!vF%!sF>1!sF,!v96Q!v4%?!v48Q!v/%?!v/<o!v%6@!sT+S;5!v+9@!v+B@!v+B@!yT,;6!v/9@!v/B@!v/B@!v/?@!v/8Q;6Q!uh;A!uhBA!uhBA!xnBA!ueBA!ueBA!ue?A!ue9!xl3!u_$B!u?+S;7!ub9B!ubBB!xL-8!ue9B!ueBB!ueBB!ue?B!ue6Q;8Q!uF;C!uFBC!x&BC!uCBC!uCBC!uC?C!uC7!x$3!u=$D!x$-9!u@9D!w`-:!uC9D!uCBD!uCBD!uC?D!uC4Q;:Q!t|;E!w>BE!tyBE!tyBE!ty?E!ty5!w<2!ts%F!vq-;!tv9F!tvBF!tvBF!tv?F!tv2Q;;Q!tW;G!tWBG!tWBG!tW?G!tW3!vM2!tQ%H!vM-<!tT9H!tTBH!tT?H!tT0!wv6!tO,Q!tO;I!tOBI!tO?I!tO1!u{3!t/$J!t/+S;=!t29J!t2?!sC,!uY8J!uY-!t,:K!t,?K!t,/!u73!se$L!sH+S;>!sh6L!t,9!tm%L!tm-!sc7M!sc+g01N4S;?!-FC$NPS;@p,1tg01OjO3S;AQ1SQ!s:+QDO3S;B!t@6N!t@-AQ;!$EC%!ua$Q2nO3S;C!%q#-2K!%=D,!s6&qO3O2S;D!t+6O!t+-C!t+3rO3S;E!s90tO3S;F!so6P!so+S;GQ;E!sr0!-FI,S;H!xD$!#NR&PO!%rf%2!-FO';I!t-6Q!t--JQ;H!t-$!s^$N!#M'%!+5\-;KO2S;L!$E;-2Pp+01cO3O1S;M!t06R!t0-NQ;Lf<i3G3H!';8$3GQ;Mf<!s1%f}O6i3H3H2!$g}$HQ;I!#Pw/QO2S;O!tn&!'q%%;PQ;NQ!s<+!$-j$S;Q!u?,P!u?&!+6{-;RO2S;S!u?0Rp+01e!u?%T!u?6T!u?-UQ;Sf>!tt'T!s1'p+01@O6i3I3H23!s:$I!uR&0O5!sJ,oO6S;Vi3J3H20!s=$JQ;FQ;V!s2%p+02;O6i3K3H!'?F%KQ;DQ;?!xp$FQ!xy+;!vB$!x$+;LQ;M!v-$L!y?0O!z{$S;W!s90qO3S;X!u`6S!z|-Wf=!u>%Q;X!s1'f3O6S;Y!x/+Q!s2'f}!$oj%!x%';OQ!wg+!wZ%;SQ;TQ!v_$!tq0Q!tq&Z!s90!tq$[!tq6U!tq-Zf?i3L3H!-o]$3LQ;[f?!s1%f5O6S;\!wo+Q!s2'!wp&!wiB]!wb-]!wb0!w[%p+02>O6S;^pB012\Q;BQ!s2'p,2HtO6i3M3H18!sV$M!s@$^!t7'2\i3N3H1!tD%N!s=+^i3O3H1!uD%O!te+Ni3P3H1!ym%P!s=+Oi3Q3H1!|]%Q!s=+Pi3R3H1!yt%R!s=+Qi3S3H1!|o%S!s=+Ri3T2H!z%%Tf;O5i3U2H!u+%Ui3V2H7!s2$Vp+01LO5i3W2H!u{%Wi3X2H!sm%Xp+01NO5i3Y2H!u6%Yi3Z2H!u'%Z!sE+[2H!u#%[i3\2H!t]%\p+01PO5i3]2H!u/%!w;$2f!-/^%5i3^3_!sT&^i3_2HL!s2$_!$xO10!$x{4`3_!sz&`!sSC!s+$|!sL'1!sL4!zM5!#r'$!zM$g04=Ep!%3p&dp!#tv&h!%J3%\f0!#bL%!+]c8!#uR%kp!#w<&!sn$jQ9jO5!+]}%;_O2Q1WQ;_!+]}5!tk2!su&!t[6O5!u&+O2!t_El!sc+j!tn$Q9l!t_,`!t_&`!t_L!sk$ep!#y{&iQ9h!t_-!$+bIo!$+b%n!$+b526!#{K7kf}O!&oV52!%YT-;aO2O1f7!#{P+;ap+01mp!&rR$!$+j^21!$+jN!wX@!#zm%!wb'mQ7~!wX,b!wX&b!wXLm!wS+!#u8%7s!wX0>Q1YQ5Vg04>]S;c!#do%0!#do%;c!tv2!+F4$S;!%]@%;d!tW&i3a1!%'<$!vr$e!$t#%;eQ1[!tX%!%4R$k!uY+oQ7vO5S;f!t9%g04?k!sM:!sH$6O6i3b2Hi!t4$!'YC$!vj%!+i468p!+i4+;g!t{&g!vT8>Q1_Q5!|7%Tp!#o`%t!$}S$>Q9Ai3c1z!tC$cQ;eQ1T!uF&1!wj+o!u-$!%GW%!'C],S;h!$&W$f1O3g04AES;i!sa8;h!sM&7!#9z%!uV/!+jw09!sw'S;jO2Q1?Q;j!#D:%!uN0!uH/!x=$!{y&5!tn/kO3S;l!sO$S!$b<'0O!#7~$c!+~'%;lO2Q1TQ!wq%Q;kO3Q!u>%!wr:Q;kO7O6!sz,AQ1T!wY%!sd$O3f?!~,&:fGf9!|m%!+hBJHf:!+hB,2;fH!#3`:!%?<2!#3>3!%<B$F!#3A7<!vF/mO2!/CC/Q;mp!#o|%1H!#3AB!%?,6!~g$!uhKJf<!uh/>fK!%3B$3V!&<@$!%A+$GO2Q3V!#6bH2;!%=g%:!#6b6B!vJ1f!v=1:v!v'$C!v',:!sq$9p!$\l$!#6F_!$NnKi3d1p!ze$dQ6w!uv$!,Us$6!%$3-!&,O$!%&W$!sF%!''V'H!sU%!+Y^,p!&}]$@O!+YN2a!$=5$2;!vK$S;!s@,TQ!+YQ'!+rm4!/Jw'!/Jc2;o!$f8$;p!s]:!$i3'y!s`1O1S;q!sb&r!+Zf1!&\S+!xoH?!xo&>!xo7F!|;225Q3Vf4!&C['Q2nQ2rO4S;s!sB%!vr&N!vD$O2!sO-p!sO&t!s:-qQ2tO4S;u!u91!s41!}I6!'2e-;!zD%!'/E,;!uF$=p!&Zx$!zD`A!zDMe4HmsupB113e!+\O&p!$g#$@O3S;w!wA&!yK0;p!wu,!#7N%@!s+$!x%H@!x%&?!x%7!+yF72!+yF-;x!vX$F!vX-!s}$<f2Q1@!xI&!%MJEB!vCK!}\$;!&N/+LQ1>Q:bfV!w1$!yI$p+02:!#K}';fE!x/$O6Q:bfU!uj$!sH$p!%MD$@O5!st,M!vW$!,+@8p+02M!,+C$!&UZ&2Jf4f8!,+>&!uJ&!&Tr&2E!&9;$?!vU&!+m;,!vH$O!,'t%;!,'t0!'kn/!xp$f?!,&I+;RO3O3!'l'RW!'l'&1}O3S;y!xP,[!xP8!&aC-;zO2O1S;{!'l--;zfAfE!'l-,!'kZ~!'kZN!xa%p!$tT$@f2O6!x=?L!x=2If4Q1@!x>;D!x>1!&mR-;|!xA/Q1@!xBC!#B^%<!#B&,!+o9,!xRF!x3/Z!x38!+aR-;}!x3%~!x30}fAQ1@!x4~!x4[!}G,N!vJ$!{l$0Q1T!#3o$Q;xO3!#E-%;f<!wy$!#DP&!vw&E!vw-B!vw1g04B[fXfTfFp+02!sI$=p+02<f9f2!$jX82Ep+0!#4X$D!$jX0p!&]]$!wk-!}63Y!#=-%;o!$~`+;o!,;_+!$iO10Q6af!&gQ1!#v`$!tw$!uV$!#6W&!&mk-!&tJ%2>!&ap4dQ!+hw3<0!#6],!&tA?fZQ;pfV!ts4W!s:&!ts1!vF$>!ts<!&o`%2?!ts8!&eX<!#?oJD!#:l%C!#:l6K!|58!'QO-<1O2O1fJ!|2,<!$+c$!uG0!#:mEF!#TpN!w:6\Q;p!+nx20!+o4+!w:1G!tq5!w:7A!w:73!%$17!t_5]Q;p!+r<21!+rP+!t_+!#w0$!t=$!t_;!&s=&2B!t_$!+P7$!xNJH!xN&G!xN7O!xN2;|!x<$N!#5H,|!y;&!x<QJ!$_r[_Q;pf!$fL13!+wm+!vU+!#v>$!tk5!vU/4!#?=/!x60nQ28f!$ah9Q!&rT+2L!sf$!t0<!&r8%2F!t05pQ!+Nj4!wzJ!%+r%2K!wz7S!wz3K!wz$!/=F+Q;K!xg&!wzQN!wzN!#>=&N!yq&!v=9!#>F'I!v=5vQ28f!&-i7!v}-!&qN%2J!sf47kQ!+M,2!v{JP!v{&O!v{7W!#5G7!,+%-<2!w5$!/=2+Q<2!wz&!w5QR!|1O!v,%!&qN%2L!v,5pQ28f!&'I5fBf=fefWp+02M!tn+f]!&qG&!uW%T!#H74!&o@02N!&o@82!/F|$!sH%!&[1&S<!sJ%!#^t'@O2S<4!s4'cO2S<5O2S<!$?7$VQ<4Q!-#~$2nO2S<7O2S<8Q!&o/$;sQ;sO3S<9O2S<:O!#?U&1!&WNV9!%IX+9T!%H=BS<;Q1>Q9A!&>[-!u|06]Q9\!wy%!w8+CS<!'O`$!#}Y$lO!%+8078Q<6Q<:!s/$4Q<5!uE&!%a|3!%Td$!uG,!%`OE!%P]'<=!uP;Q<4!/it%Fi3f7!-{-%pB213fS<>!t[m!&hy'!tX=5!tX'!tM%!&ZD$<8Q<9!v;'7Q<>Q2Dg02GSg02H!xq$?O4Q2D!y1%O2!,#f%1VQ!z3%!yj%!yT/!#Xo&!zH'!s:2!{'';tQ!#X_@!$6+&e!&S<$2N!~O05!&S2/!v`D!%W09<=!vzD!&G/0!v|<!|d/!&F-$!w41S<@!tya!xrF!&QN+!sS@8a!uKN!#3J$!&=y$WQ2n!uS8!uP~!uP%!%Xo'!sSA3{Q48Q!'Fx,!uPFr!uP&r!'DJ%!w}3A!uS&<;Q!#3o&Op+01k!#3o0fAfPfOfR!&I{KWfg!#;W6!#S/%;~!,>2-;}!#</%!#;81!&IF`!+_~7!#Ye&;{!+rg-;zp!#=`$!tO2!&I=\2U!#>U%T!tS7!,AR72!,AR-<!+2%$!+rq,<Bp!$55$!#>UPW!#LvQ!vq<BQ6Wfj!uD7!+vy72!+vy-<CO2O1S<D!+rx-<!sM$R!xd5!&HHNf!&@J%!&HE/2!+vt72!+vt-<E!t`%F!+rn-<Ep!#B|$!t`3!&GYS2Y!xm&X!vO,S<G!tp,!+t]72!+t]-<H!tp%I!+rC-<H!yr&!tp1S<J!xvC[!xv7S<K!xy;!w66E!+]j+!&Gr'<JQ!&G=>!+`_&!&G:0a!+qT62!'<c-<L!us%M!+qW-<Lp!#_;$!we3!&FpK2]!w]&!+}B,S<N!th,d!w]8!/YF-<O!th%P!+q>-<O!xb&!th/S<Q!}UE_!w]9RO!#R:FHQ6W!+F]&!&Fp0df4Q!tM$!&FD0e!&FD7!&Pi-<S!uU%T!+p]-<Sp!|M%!w?3!&EmJa!w=&!+{6,S<U!tf,h!w=8!&M%-<V!tf%W!+p;-<V!xB&!#5iPc!w:9X!w:;!tq$g!&Ep7!+t5-<Y!tq%Z!+pH-<Yp!z,%!tq2!&E8/!&DpKe!vf&!&Y5,S<[!vf,!&Y872!&Y8-<\!ts%]!+So-<\!wk&!vfQg!vf9^!vf:!&Dp%!&DGK!&Vt%2!&Vt-<_!uc,o!uc8!+jP-<`!uc%a!+o?-<`!v`&!ucQ!&W58<b!uc5!&DABg!uN&f!}o&x!}o/!+tY72!+W[-<!,$G$!&Ll,<cp!zI%!uH8!&D%;i!#>X@!&D%9f!u4&!&^,$S<d!&D%1m!&D%7!&^0-<e!u7$!+o',<ep+02b!u73S<f!u:&!&Cx;!-;l5S<gO2S<h!&Cx'<d!u6-1L!$+'%!u6'iQ7}!$+n$!sT&i!#6]'~Q;pfz!sN&jQ7}fY!sK'j!sK+RQ6W!sK&!&Dp'O6!&Dt$<fQ<h!&Dt/<g!&DtEi!&Dt-S<k!sQ&!sC$!'0_$S<lQ!s>+:_Q<kp!&8p$f0O2Q<lf!+k~%O6Q7uQ:>O6!&EX~!&EX~!&EXNg4HfrtpB013gi3h4Q19!s4%h!t|Ci3i4HSJ!sT%i!t87!sT1j4Hms!sT%j!uZCi3k2R!sR%k!u:CpB2132i3l5LATCH!s5$li3m4HSGu!s4$m!{&$f1!$>V%ei3n2E!$MA$n!,J'&;wO!,J'&!$,}0r!$,}'g04D1fUfQf!}U$!$&m,!t-%6fE!#w,9Bp!%+,&A!#w,4UQ!&7f&!#}{%!#S92!&xmE!-m99;O6S<m!&0`Y!'sdN1]!&-e+<n!&1=D!&zO,!#UWY48!0N1,<n!&'K&!&z/V5K!&&n+<oQ!#b2$1Wf1!$Fi%Q7OQ1!-j6%f3O2Q1Wf3!$G,2!s+/!&y}4!#et$;!%gT&2;p+01Nf3p!%i3&W!'2C1<!#@k,!#JB2V!#}0&q!#}0,q!#}0+!,sV&!sU&0Q6af!'l/5!$3=$:!$2^%@g00LOS<p!v3%g04EHS<q!sI,O2S<rO3g00NaS<s!vZ&<rO3!#}f7;!#w]628fX!#</?!#}i@WQ;rfS!uT4WfS!uT6B!w-,Q1@Q!uO'Q!uJ%!s?%O2S<tO3Q!uE,t!uE2!#y|&<!uE:!'jZ$<u!uH=!#E|IA!#>a%@!#C?+!#>^+H!$?26!$>n%Pp+02=!#dk8!#?;5!-'n-<!$>>$!-%z,<!$;[$p!%oA$!$>>_C!#Y:Q!x[3YQ;r!$,;5W!$,;=p!$@E%!x[3!s?%O2S<w!x[0w!x[:!$,b$<!0HL,!ti1ZQ;r!$,121!$,15!$|E$!sx$p!'t-$!ti4!s?%O2S<x!ti0x!ti1!$#c'!$,X429!$,X7!z5JE!z5&D!z57L!z5>Tp+02A!z5L!+RQ-<!+rk$!-+V,<yp!$4A%1V!z5bG!z5O!xD0\Q;r!$-;23!$-;5!$|#$p!#6?%1T!xD6!s?%O2S<z!xD0z!xD24!$,%/!#3d/nQ!,VZ2O!$%L1Ip!#5<%1U!tQ6!s?%O2S<{!tQ0{!tQ2!$%s&C!$%s628f`!#~\8!ysH!+Ss%2H!ys7P!ys>Xp+02E!ysL!+SX-<!$/d$!+%},<|p!$34%1Z!ysbK!ysN!$&|&!$/E$p!%xx$!wm4!s?%O2S<}!wm0}!wm1!$'K'!$-b5v!$-b7!$'E3G!$'E6!-{;2!xGJM!xG&L!xG7T!xG>\!y,$!xGL!-1K-<~!xG$!+%$,<~!v~'1^!xGbO!#3<N!vv%=!$/};7p!$/=4!-t#$!u{$2Jp!'Sn$Q25Q6Bf!$|P'!uA,!y<,!$V4$0!vN7S=0!yI/=0O3O!/3;$gf!&^#&!t>%O2S=1g04FZ!tM/O6Q6Bf=p+02Q!s>,!tL5Q=1!tM92!tM02!zp$!$\5$^!uD$!$\71!s;&!$\9&!sJ'!$\;'_p+02L!$\=4`p+02M!$Ku$Bp+02Vp!#vn&b!vJ6!t{:3!t{03!|m%!{SH!+-]%2U!{S7]!$[+9!{FI!,fD-=4O2O1S=5!/+[$!{I%=4p+02Tp!'6N$!{I`X!{IKpB113i!$Y~-ap+02NO3S=6!wKD;!#Gv/;t!zS$+01[fCfhf!z?$PQ1@!$]k$f`f0f7Q1?Q;z!ug$O2S=7p+02GQ<B!#Rv'!&Rh2!'`s>9L!-$919MO4S=8!#SIB7N!&ZW_9OQ3uQ!0AK+=9!&Y,Y!t4F!$3&'!,wzD!'vWD!-%2D!-TwE:Q7N!&XU+S=:O!'phu?!'_>%S=;!zY%f4f3O3S=<Q4CQ!/>|$7!#;A$4Hf9O2Q8u!}_$!$:P$C!-`V%!||&=O2Q1?Q==f!$mp%1!#Tv4000S=>!s;2!&WeC!#UE'!0T0$S=!'e6&f!&Wb'f!sE$!#[e'Zf2f4fKp!$~6&op+02YO<S=@!#Uk/2!uE-T!si&1tQ<BO3S=A!uG&A!%:3&=BQ!/41%]!t$$!$=Y$=CQ26!vq'VQ:JQ:LQ:IQ!&p,&!/3_&!&44'Q:M!/3W=!1/;&=!/18&:L!u|$!&nz%S=E!&AH$f!u'$u!'kuB!#^%D!#]eD!'kQO<m!#[~S!z_5<oQ8q!z6$<f5O2Q8r!ye8!'kG:!yD%U!yD&F!yD&h!yD'2U!s5$fMp!%,=%21!&uG0O!'p7$fO4S=!+{o&26Q=CO3S=H!/4b&6Q2!0d</p+02T!$D?9TO!$D?&T!yd+IO2S=J!sM$!sP,1gO2S=K!&FL%g!u9&LO2S=M!sQ&!$DF+pO2S=NO2S=OQ!$=p%t!#@o+!$ol0g!tU&S=P!$=lDS=Q!$=o&!#A6$!$m#$!}:&!{N$!u0%!+8V$!tM4Q5]!#VE$T!#Ep8!t'/3;!+yl0!t%'=I!t%3=0!tc2!$H\1S!wC:SO2S=RQ=?O2S=S!~S%=S!t+3;tO3S=!v@$UO2!$9F4U!y?%!$F73=SQ=U!s/$RQ=?!s^&9YQ9Zf0Q=F!sa-!'yR5Q9[Q9]f0!t{,UO2S=V!s\;!$D=$=OQ=T!$D=%=NQ<>Q!$D--t!$D-'!#GD$S!uz&g04G;!s2%1O6p!,u4$O6!y6&f!#4|%W!'2:$212f!$CY%R!#5C&!$v6%5ei3o3L15pB213o!x2$<Q!$Ap~!$Ap&!'kTH8b!$ApTpO!$?F$p!$Ap8!$?F6!v5$n!x~'S=X!wh%fQfSfRfU!$?IHE!$:,B!$9c7!wW2!#~v?!&;N6!|O&!$?tQF!$:G,1}O3S=Y!t},!$:J%!$:$7!#:M'!t},!-qZ6!#J\I!&OM%2!&OM62!-1R%!#Ij?!vTG!#IX$Z!#eHQ!vY<H!$9j,!u#1!$<0%!$;f7!#:S%!u#H!-nZ6!w#,!ti>I!$:~+S=Z!$?h1a!tl&!$:_6p!'a9$!tl5!'`O56!-'2=!xeJ!&NA%2!&NA62c!$--7!-/O-=!0sC$!'gq,=[!yd$p+01k!u=0S=\!y/C^!y/O!w;6K!$;9-!#Py%!tD+!'`^5!-o46!#jf6LQ6Wfq!x;&]!$@>1d!$@>$!$>27p+01l!x;7!'`<6!-o13!#cFK!&Lg%2!&Lg62g!z'&!$9p6p!%Gh$!tn+S=^!}uE!&L%\NQ6Wfs!wf&!$?y/gf4Q!tJ-!'_k5!-o94O!$@J,h!$@J$!$>@7p!%BO$!wK5!'_E56!-,f5!wIH!'qO%2c!wI7!'qL72!'qL-=_!#YK$`f!'d\,=_!xK$p!'[\$!#6_Mf!whO!tp$j!$@O7!-3W-=!%M$$i!tm-ap+02!tr$2!tm7!'_=5!-q94!sR&!'_15!1']2!wO9!$>25!$=h7p!'\;$!tt/!$=56!$?r-!t^0QQ<!-0GT!xj$!y/&!#?t$S=b!y2132!y28!%J7-=c!y2%dfq!wC-c!yY$p!%Bu$!y2Nm!#WA$e!y5E!$@9Bj!uP&i!uP&f!$@<03!-2z72!-2z-=g!uP%hfp!uP-!uK$fp!%7e%!uP4!$@A;l!uP%i!uP=!$@D9i!u?&!$[Y$S=j!$@D030!$@D7!,m'-=!/\o$=l!,lh-=kp+02ep!']s$!#;P/m!uB&!$@I;k!uB%n!uB1S=oO2S=p!$@L'=j!u>-1O!$@L%!u>'q!$@L%K!sT'q!sT/BQ;rf}!sQ&rQ7}f\!sN'r!#7X'XQ6W!sK&Q7}fT!$@O-=mQ=p!$@O/=o!$@O13\Q!$@O3l!$@O/=s!sQ&8EQ!s2+:`Q=sp+01H!$@C%8Efr!$@C'3\fM!s3+!$@H~!$@H~!$@HKpB013ii3p2E!{+$3!-`e'=6O1!#i]Du!#i]/uO3O7Q!#i1U!#hgf!#gp9=9!#gF,!#eiw=;Q=<!'>=+!#dYTQ!#cg3=BQ=GQ!#]L4!#Y[%!#\C4qO2S=tO2S=uQ!#Xk%uQ!#[V4!#d7,!#eS$O2S=vQ26Q=DQ!#c'&!#\c$!x&<!'O7$!+Fk+qQ!'R\+=!0EP&!s/~!s/~!s/~!'R\~!+T@+:P!#rK$!+iCE!'NjWYQ!01g/6S=x!}MC!$G_^!'R#]!#]0E!u>+!'RQ~!'RQ6!0Br$!%$r+=yO6S=z!#vx_!0Cn%!0<4'={!su+!+hR_!teE!#6v:{!+hRS!tQ;y!uA0!slC!+hv,=x!'P`-!#8Iu:!&$k%f1!,BI2VQ6^f6!#KH$6:f8!+ha$4D!+hX2!+hL,9O!+hL<!+h6$!sP%8!sP0!s+V!#wbLV!#o1%|!#qD%iQ1]O2S=}p+02Wp!#hv&!#\E$f7fNp!%rA%22p!$U,&;p!$G2%2C!'P`0O!#qg'Q!#qd+v!0#E+!#qa6U!#mD0=VQ=F!#TZ'!#qG,h!#qq&1h!#qq%!sU$!#;c-!#nV5!#<M-!sR/;uO3S=~O2S>0!#m|6V!uh$O!#m|4MQ>0!s/$KQ=L!#xGg!+dPP5!#w{c9`Q9aQ6^!yY@!yM,=|Q!y3%!y%%!x},!+d-1!/tF&!sQ%,1tQ=4O3S>1O2!x[+1gQ>1O3S>2eQ>!/tL/p+02\O2S>!/tO%p+02^O1O1S>!/tR%>!/tR%!s@&!#Mc+O2S>!/tUA>3Q>!/tU&>3O2Q>!/tU4!t@-!/tXV!te'>!/t[A!sN$!u=-!/ta&!tM'!/td%p+02ZO4Q>5Q4`p+02_O!/tj+!s6&O2!'o>G!0c:+!+Xk$3lO2S>!0fs&!s/+!0kn-!#D6%z!sY1!0iR&>8!#A22!#@R2!'kp1!+d-%K!$4//4Q9LO!/v6cY!'g=,bO2S>!#>@'!#?KX68!t?A>9!%>>/!t6F!#Bs[!$62'!$4|D!#Bp[3r!%82Aq!ueR!+ezWxQ!,,#F7H!smD!tz1O!+wB0!#>q{!#=Z$0!,oo$Vf5Q1?f4!#:B'!sC$2!sC$!#>I'8rQ1VQ8uQ1?f5!sP'!%HV'7!#;X/f:Q1?f7!%KF'Q1?f6!$d^$!#>Zn!$%,%Y!#6k$!$6G'Z!#7p$[O3S>:O2Q>:p!#nf%!#qi%f3f6f9fPp!%~h%28!/8x/!/|7%!s+$h!$%l%uQ=~!$%l&t!$%l2u!$%l'=P!$%9,!$%F@qQ2tO5ep!$%?-=7!sN&Qp!+R/$!sN+!v8&+01\fDfif[p!%:i&!sG$faf1f8f0!$&%~!$&%'c!$&%Hc!$&%TqO!$&%$q!%Ds~!%Ds=~!uPH3~!%DsTt!uP&t!%Ds7Q=XfRfTfSfV!$+&:!$%gT!yO$!$%g:!#rRGfGQ!-x_9!$%cI!tQ+!2'B,!$':A!%=y5!$$oA!t3+!%<y<!uZ7=Z!uI2!$$?H!t<+!$&,<!/+K?!w4>JQ!-yx+!$&&0!/4?72!/4?->;O2O1f!+jz,>;p!#M4%1j!u07!$&I57!#mm<!$&I9!%>85!#~bA!tT'S><Q!%=;<!wn/]!$$u'><Q!$$u;!$#@6O!$$u5MQ6Wfr!w'&!$$r/e!$$r%!%=O6p!-~/$!vd5!$$r5!+X\4!|{;!%=W5!#}sA!tL%S>=O3Q!%<]<!ug0OQ6W!-Xu&!$#v0hf4Q!sp$!$#v;!#~h4O!$#v,i!%AB7!//1->!-h`$h!zT->!zx$p!+Sx$!vn5!$$=5!+Xg2!vl<!%=]4!%=;7p!&L5$!#3@/!%<`:!st%k!#~w$!$$GA!u@2!#~X5!2&c4Q!#~X;28f!%Q/5!#7[>=j!#|d1!/'h%!#wWA!#5#D!#wH2O!$&E:!$#:8!2%-2!$#:I!+jy%2!+jy63!+jy72!+jy->?!z9$r!z9-?!{[$p!%'B$!upH!#ws$!+jrI!$#17=b!#~o1!$%A%!$$wA!ti2!#~M5!$$k>!#~A-=f!#~#11!#~#$!$#vA!#7M+@Q!#}];!$#m2S>AO2S>B!#}Q+f!#|{-P!#}Q%!$&&%>C!#}Q%L!sT&>C!sT/CQ;rf~!sQ&DQ7}f]!sN'D!#53'YQ6W!sK&Q7}fU!#}Q->@Q>B!#}Q/>A!%>z2;Q!#}Q3m!#}Q/>E!%>z/!2K\$>FQ!s>+8zQ>Ep!-LQ$f0O2Q>Ffs!#}P'7;fN!#}]~!#}]~!#}]Ti3q4R30BpB213!uX$3!&V[$!/0A@2!/0A0!sd$!s^%gp!%?cGp!%?[Gp!%?SGp!%?MI013!%mw$n!uR@J!uR1!#HCE!~c&v!}B&!$L`'>!#G?,A!$w<=I!%pb3p!+$M%26!%pdF!#6V/:!/Bt$!&;w,:sp!&8T%1K!$o''S>H!$o-X<!#6Y6S>I!#9W6e!v[9!v6?!&T{$6!uw$O2Q!tt<!t?;!&Wz$!&Uc&g04G]!s7/!~&&|i3r3HBu!x}$r!yw+!zk6!+?\$!%Ex$s5Hl15!%F/$s!s+$1i3t4HTL!/4|$t!t&$~!suCi3u3HTL!sg$u!s9$li3v4Hfr!t^%v!s+$m!|QCi3w4HSI!sZ%w!}#He!|YCi3x2m!sx%x!#3gBi3y2R!sR%y!#3mDz4Hfrd!sT$zi3{3HSU!s3${!u]E|4Hms!sa%|!u7E}2R!sR%}!tcE~5Hcas!#Zo$~Q!+hw2i401s!z=%40!#3'/!xq$40i413P!&zd$41i423_!&rx$42!uKD433_!&sA$43!#5\Bi443_!&s[$44!#61G^!sLH`!sLG!&s4+!sL7!|++li453IHn!v7$5i464HAGm!u%$6i473HB!s3%7!|'D483R!0]_$48!t%$;!#3K8!0~U/!3,]$T!#SS$Q4!&lD&Cf!$U',Q1!0wx2_!0wx05OO1!#Rg-5Nfbf1f0f_f^!0w^@8@O!-xF%ef`f4fd!0wL08@!0wLc!1%,;eQ5W!0~v%O2!#cC,20Q5R!#\[,fbf\!/f3$fXO:g04I9Q5Q!sG<O6!uT+fbO2O1!t%,i492R1!wg$9i4:3Bcn!xI$:i4;2Bk!s2$;!{gE<2Bc!sR$<!sRE=3Bpl!sS$=!sS?!tl%>3Bc!|;%>i4?3Bc1!s3$?!t5E@3Bc!s3$4@!sSEA3Bm!uo%A!}wEB3Bmx!sS$B!|]E012!/Ig$!2tf$J!s+$K!s+$L!s+$!'&K$N!s+$!2u+S!s+$P!s+$!2tw%i4C2I!t@$4!#nT$=f0!#F\%=i4D2m!v_%Do").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma sc_post : forall regs (regs0 : bvmap 5 word) m Y,
  BRm m Y -> SK regs -> FRM regs0 m ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_scan_tree + 0x1d8)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22
    /\ (forall r : reg, reg_in r (2 :: SCL)%bv = false -> getr R r = getr regs r).
Proof using HLb HUB Hcf Hdl Hl15 Hmc Hret Ht.
  intros regs regs0 m Y HB HSK (C56 & C48 & C40 & C32 & C24 & C16 & C8). open_br HB. skd HSK.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22.
  runsv_open 20%nat NoDirs [RVal (EVar 52); RVal (EVar 53); RVal (EVar 54); RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58)]
        [(2, EVar 40)]
        constr:([S; 0; 0; 0; 0; 0; 0; 0; SP; mc; T; 0; 0; 0; 0; 0; 0; 0; 0; 0;
                 bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19);
                 bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22)]) NoVals Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  rewrite K1 in Hms.
  exists R. split; [exact Hms|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem scan_tree_run : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_scan_tree) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (scan_tree X t mc)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r SC_CLOB6u = false -> getr R r = getr regs r).
Proof using HBR0 HFS HLb HUB Hcf Hdl Hl15 Hmc Hret Ht Hty.
  intros regs P10 P11 P12 P2 P1.
  destruct (sc_pre regs P10 P11 P12 P2 P1) as (R1 & m1 & Hms1 & HB1 & HF1 & HSH1 & Hfr1).
  assert (HTL : arr_len (tree_dl X t) = tsize t).
  { destruct HBR0 as (_ & _ & HL & _). apply (tree_lens_dl X t) in HL. exact HL. }
  set (X1 := set_Len X t (mc + 1) 65535) in *.
  assert (EL : forall i, i <> mc + 1 -> Len X1 t i = Len X t i).
  { intros i Hi. subst X1. rewrite Len_set_Len by (rewrite HTL; lia). replace (mc + 1 =? i) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  assert (Hdl1 : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X1 t) i < 65536).
  { intros i Hi. subst X1. unfold set_Len, set_Dad. rewrite tree_dl_set_tree_dl. rewrite arr_get_set.
    destruct (_ && _); [rewrite wrap16_mod'; change (2 ^ 16) with 65536; apply Z.mod_pos_bound; lia | apply Hdl; exact Hi]. }
  assert (Hl151 : forall i, 0 <= i <= mc -> 0 <= Len X1 t i <= 15) by (intros i Hi; rewrite EL by lia; apply Hl15; exact Hi).
  assert (Hty1 : forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X1) i < 65536).
  { intros i Hi. subst X1. unfold set_Len, set_Dad. destruct Ht as [-> | ->]; apply Hty; exact Hi. }
  assert (HB0 : BND (-1) (Len X t 0) 0 (fst scnts0) (snd scnts0)).
  { pose proof (Hl15 0 ltac:(lia)) as L0. unfold BND, cnts, scnts0.
    destruct (Z.eqb_spec (Len X t 0) 0); cbn [fst snd]; [repeat split; lia|].
    replace (Len X t 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  assert (HSI1 : SI m1 m1 X1) by (split; [exact HB1 | apply agree_out_refl]).
  destruct (sc_loop m1 (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 m1 X1 (-1) (Len X t 0) 0 (fst scnts0) (snd scnts0)
              HSI1 HSH1 ltac:(lia) HB0 ltac:(symmetry; apply EL; lia) Hdl1 Hl151 Hty1) as (R2 & m2 & Hms2 & HSI2 & HSK2 & Hfr2).
  destruct HSI2 as [HB2 HAG2].
  pose proof (FRM_agree regs m1 m2 HF1 HAG2) as HF2.
  destruct (sc_post R2 regs m2 _ HB2 HSK2 HF2) as (R3 & Hms3 & E2 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & Hfr3).
  exists R3, m2. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
  split.
  { unfold scan_tree. unfold scnts0 in HB2. replace (mc + 1 - 0) with (mc + 1) in HB2 by lia. subst X1.
    destruct (Len X t 0 =? 0); exact HB2. }
  split; [rewrite E2; symmetry; exact P2|].
  apply (frame_fix R3 regs 2%bv); [rewrite E2; symmetry; exact P2|].
  apply (frame_fix R3 regs 8%bv); [exact E8|]. apply (frame_fix R3 regs 9%bv); [exact E9|].
  apply (frame_fix R3 regs 18%bv); [exact E18|]. apply (frame_fix R3 regs 19%bv); [exact E19|].
  apply (frame_fix R3 regs 20%bv); [exact E20|]. apply (frame_fix R3 regs 21%bv); [exact E21|].
  apply (frame_fix R3 regs 22%bv); [exact E22|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.

Theorem scan_tree_run6u_ok : scan_tree_run6u.
Proof using .
  unfold scan_tree_run6u, A6U_SCAN_TREE'.
  intros F mem0 mem S p PBL X ra regs sp t mc HL HFS Hret HB Ht Hmc Hl15 Hdl Hty Hcf HU P10 P11 P12 P2 P1.
  replace (zw AddrU.f_scan_tree) with ((waddr! AddrU.f_scan_tree) : word) by (apply bv_eq; reflexivity).
  exact (scan_tree_run F mem0 mem S p PBL X ra sp t mc HL HFS Hret HB Ht Hmc Hl15 Hdl Hty Hcf HU regs P10 P11 P12 P2 P1).
Qed.
End FXG.
