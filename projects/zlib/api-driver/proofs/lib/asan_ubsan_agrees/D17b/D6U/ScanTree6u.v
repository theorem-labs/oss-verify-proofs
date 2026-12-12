                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u
  CompressBlk6u_1 TrSmall6u TrStored6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ScanTree6u () := KReplay.lz_vm "#$r4C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3addC:!vL[ZlibSpec6zmodel9TreeModel4tof!u5`7BitsLib3BRH!xV83and00!uN<2le!wa@1!tk_8DSLayout8dsl_SIZE!v~=pow!t9h=p_pending_buf!{a9or00!t;_6MemRel;sub_franges!|r:x!}449Datatypes6option00I!}<[6CatSim6msteps00!z_\4D17b3D6U6Segs6u8s6u_segs!#3#emkst!tgl7s6u_rom!|Ag2BR!~0l<DeflateState7set_LenC<!ulc:ScanTree6u3FXG4Walk3FRM!t$y2SH!~j@3!vMy3LenC!|3;3fstI!tc?0!v&y6scnts0!tf=snd!~8<4bool!#3i`9!#:5$Tac6reg_inK!t;<list02C;!u}r9SC_CLOB6uK!u^A2!}Cg6BR_out!#8Qg;dsl_scalars!swh:dsl_arrays!#>Bu9tree_len!t{i9dsl_pendA!#;%e9!s7$!w`c!ss&6mappedC!#@57notK!#;pB!z$a!w7$em9!x7%_dl!uIf5cells!u/<3nat!#F\3!sE21!yiv5tsize!t#l6ZIface7arr_get!#;|y!{m$!w\a!xR3fcK!tz~id!#;Yz!t-%fc!#And:TreesApi6u:call_frame!#HU<sub!#@EyHtt!tE=mul!sC<6modulo!v&e7Tr!v#$6ubt_S8!sws1!#M{=t!t;m7ubt_pb1!sxm8ubt_win!#ORip_window!tom9ubt_strm!tpi6p!ss$!tnv8!#Om7!#Wo$0I4!y5&9micromega:ZM!s1';!yJ%!tV$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!#EnA1I!sFA!u`76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKi!#JI>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#AY<!v>%!t[F3!t[I5!wo<8B!uq&!sH6!{d-CZ!sT$Checker_sound!#cE72eq!|+?bool01!t:A=!t:0C!{6<4find!xmF3!#5Id?CompressBlk6u_18pb_small!#A?k;LmatchModel2pb!#JL78eq_ind_rC3!#gC$7tactics<f_equal_help!y$I!yrF4!#AIx<mod2_of_mod8!u^87and_in!#MI86or_indI!#F`~d00!#Gh~id01!t-~_id02!#cId9u64_range!#nJ@;bv_unsigned!#J6x;set_!#M>&!t0k!#OD-s!#ODm!s~&6wrap16!#5z9x!#5z3!#nu,!#Gx<8eqb_spec!#<G;7reflect!#ob=3eqb!#=/<prod00K!sFA!u3-5Lists7ListDef6Forall02I!#Vc^!#a;$8sidecond!#nta!st'c_denot!#b}h3mkE!#dT<app!#d4iNoVals!#QRyscF!v+jF0'K!x`o1K!$$#?5Instr;branch_!sX$2!tN_!#{T,4expr0;!stp!tjq1!w0p3!stf6region!thr5!vTp>!yhT!zBU3!u$p!stq9!stp8!stp=C!sti2e!#J,F6!#J,t9pb_read4m!#G|D5!#Bxd3rdn!#mLC1!$7B:?!s<26BvBase=bytes_le_to_Z!#JcC!#Y'%4!ug>3Pol!#S4E!sp&5!sOK7!xRF7!wNE7!#]K75False!#At=4lxor!#B:<lt!#Ny85proj2!#fk<ltb_geK!#Rv?!#\p/3!#BaB1!#Ake9scs!#Aln=!tj%_of_rev!szi7pins_okI!#4@n!$%8,!v|13nth!sB,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#nh<;le_preorder!#I;;:comparison!#IA=!sL/2!#7$jv!xDj8vb_goals!u[<3nat!$7b]!#Yv>8pb!#RW%!#R,w=ds_bl_!#uC&!w@i3vf1!wAjf!wA&!}Vjrg!su$!#Oxe!#E>&!#Ovf7flat_ok!sqf6sok_ok!#<^J>Riscv!sE+8store!tXb!w5,>symex_!s{+!#9H4;Zify!#4W+w_iff_rev!#;V2Peano2le!#lT7!sk/5mkre!#zg=of_na!#{L34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#dr8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!sK69SatDivModCZ_mod_nonneg!s,&!w9<>pow_pos!sNC:pow!sJC6to!x,$!vMBeq!wb$!#40h!#39%!#40i;!{y&ound!$D1ysC!#RYe9sym_state01!#6+fsentry00K!srm!tfg!u]-!#7of3run!y>j!uZ$!ti%!#`j;6length!$H'=N00!#jO@5bv_eq!#:bfregs!#:bj_reg!#>1jchanged!stjsr_pi!$Cm`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Nid!vF+_log!#WO[7CatExec6wbytes!#W/RZ_to_le_!sc%!uD^!$M<&;BR_st_other!uKdD!~_%_!ttt@!$^V,_mono!#:Jx!v'&dl_a!$Kdf4cel!$J1f@cell_write!wo&!utxB!t5-same_at!$&I;tra!#3|g6s!$Iv$!#5dg:!$W~$_su!#\W86eq_sym!#\X@lt!sb<ind".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
  ltac2:(KReplay.run1z (kr_t_ScanTree6u ()) [] "#6Fip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s~$!tK$CO1S1Dg005nS1Eg006JS1FQ15Q1DO2dO3S1GO2g006mS1Hp,1SO1O3Q!t1$Q1@f1Q!t#$Q1BQ11!sz&IO1S1JQ1EQ!sp&J!sp$O2Q1Hg0087S1Kp,1Sg008TS1Lp,1tO1O2S1MO1S1N!t-/2!t--!v,%1!v0+OO1S1PO1S1Q!t;-Q!t;,p,2mc!t~13!sv1!sp&R!sf-R!um&S!si'sp!si14!si-3O1!sa-!s7%!tN&p,2raO3p,3HLbg009lp,1Fp,1Sp,1pp,3PBLO4g00;4S1TQ1Tg00;OS1Ug00;kS1V!w3$2S1WQ1UQ!vP+<IS1XO2S1Yg00=WS1ZQ1R!wE'!s%/!uQ&[O1S1\O1S1]O1S1^O1S1_O2S1`O2O2S1aQ!tK$!t2$Vg00>4S1bp,1p!wX%c!tK%Q!s:'!u-&2S1dQ1`O2S1eO2S1f!u6%?GS1g!sX$Y!sX+O2!s7$d!uE'hO2S1i!sV&aS1jp,1F!uV&!xU-!zW$k!u:%lO2!s@$!{d$mO3!t~$!s^:!y;+1!s2-I!sn%nO1!s$%S1o!s1'O2Q1R!syA1Q!sU1BQ!}C%pO3!sZ+!v=13O2!v|%qO2S1rO2S1sg00A0S1tQ1>!s%$t!}[%AJS1uQ!~[&8!tk%vO1S1wpB1000S1xQ1x!vM%AlS1yg00C5S1zg00DGS1{p,2fxf9!zS$<!v#7!s251!s+'!w'$|!tC%}!v9'~!ub+!s$+S20Q1EO3S21p,3memg00ENS22O5Q!tP'1!tP@!wW%!t%83!t%&4f0Q22O5S25!wV$g00F_S26Q1z!uM@!uV8OO1S27O1S28!t<19O1S2:!tR3;!yX9!sO5!uV=29!sR1O1S2=!~Q%4mem0!~X1f0g00Gfp,1Xp,1t!z3$2mc!#3J+S2>!~47!s%2^!t</?!s3/@O1O4S2AO;S2B!vl%IDS2Cf9f0O2!s7%J^S2Df1!~W%L7S2E!tK$g00LU!th,VO3S2F!sK%MoS2Gg00NLS2HQ2Hg00NjS2IO3S2Jg00PGS2KQ!sA$Q!s<%LO7S2M!{G$5O1S2NQ1?g00PdS2Og00QDS2P!v'$RQS2QQ2N!#6\&R!y,&RQ!s=0m!s=&S!s=1!vH%!x_$TO1S2U!sM&V!sM42Q!sH%WO1S2X!sM&Y!st6!sM%ZO1S2[!sM&\!sM4kO1S2]!sE&^!sE4|O1S2_!sE&`g00S1S2aO3!s$/S2bO2g00TLS2cO3S2d!#:M,f!xy$eQ1@f;f1O2O3!~u%i201rpB1120!#3r$O2i212m1pB0121O2i221R!s3$2O2f0Q1aQ1sQ1TQ1fQ1rQ!#46/!#3h%Q1y!|z$!~/&=Q!~L'!}M$Q!}M&Q!ye$Q2Cf=!y`&Q2MQ2NQ!u-+!t}%?!t}/!tx1!tr'!tm/!td%TQ1iQ1q!tmGA!tmCA!tm@C!tmQiQ1qg00TlQ1zQ2;Q2<Q!~<>!tf%!|Q%4HBR0O<!}$%V7!sf1!sM&!sa&1XO8S2!#<:%WHQ1z!sH0XO4S2g!sD%XXS2h!s:$1!s7%Z5!sU/p!sU'!#<W%[D!tz03memO3S2j!sD%\QS2k!t9,Q1XO3S2l!vZ$!s>&!#;$3S2m!#:_$][S2n!vy$w!t-&f0O1g00^4S2oQ1vO1S2pO3O1Q!sN,3memf1O1Q!s@%!{:'31x!wQ$3S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2w!xH&fQ2w!yCGF!yCCF!yC@H!yCP!td&TQ2gQ2v!tmGJ!tmCJ!tm@L!tmQ!td%TQ!yW+2u!tsGN!tsCN!ts@P!tsQ!tj/TQ2iQ2t!tsGR!tsCR!ts@T!tsQ!td%TQ2jQ2s!tmGV!tmCV!tm@X!tmQ!td%TQ2lQ2!#8AGZ!tmCZ!tm@\!tmQ!td%TQ2mQ2!#8AG^!tmC^!tm@`!tmQmQ2qg00^V!#7-3p,1tfEO6g00_dS2x!sG+Q1KQ1MQ1RO2S2yQ1pg00`mS2zQ2zg00aLS2{!#B}$|g00akS2}!#R[$g00cDS2~!#B1$d\!t4'O2S30O2O7g00f:!tW4g00gHS31fFO6Q!tV1!#7o$LQ31!#K{$pQ2|Q2}!s6$Q!t7'h!|t$Q31!u|$7p,3Hcfg00jF!#8}$!#8`+!#8L/p,2spQ1BQ1;O1S32O7S3!#MX$TQ1UQ32!#S<$2S34Q1U!sT&`O2S35O2S36Q!#N''g00k^S37!sJ%32O2S38Q32O3S39!x7$!#9v&!s=+:!sd$!#Pt&38O2!t2'!#Pp%3;O2S3<!sJ'd!sJ$S3=!tY,!#R>+3>O2S3?O2S3@O2S3AO2S3B!zJGe!zJCe!zJ@g!zJP36Q3!s~$39Q3A!tmGi!tmCi!tm@k!tmQ!td%TQ3:Q3@!tmGm!tmCm!tm@o!tmQ!td%TQ3<Q3?!tmGq!tmCq!tm@s!tmQ<Q3?g00l;Q!|Q+!#V{-!#Qx+S3CQ!#^m,3D!sQ$!s7&!#QO0!#Rj,2ZO1S3EO!#QR03FO2S3GO2S3H!tC'K!ss+g00mUS3IQ1pQ!#4R&O2O2!tg0!s%&}!s~1JO2S3K!sy&!sb'!#N_&2!#Qu08O1S3L!sf1MO2S3NQ1?!#4Q$n2S3O!u[-RO2S3P!#QL$3QO2S3!s8$SO2g00nR!#HV,HUBO3!sn%Q3O!#4u$mO2S3T!sd$g00oc!sU3g0114S3UQ!#_e&g011P!s{4!sG$!#3N,g012b!sL9g0145!sN-5C!sN<6WS3V!sQ-7c!uD<Q!sO'!uI&W!uI$!#7f$Q!#72$!#3:%!{SE}!{SC}!{S?p+01@!#4{~fxp+01B!tsB!sJ$!tvCD!#5+~!tv%F!tvFF!tvCH!#55~!tv%J!tvFJ!tvCL!#5>Tp,3Hdl!|L$Eg0197S3X!#[v&Qg019SS3Yg01:?S3Zg01:kS3[!~h$1;TS3\!sO$|O2S3]Q!s?$Q!s:&zQ2{!#5l$^!s9'{O2S3_O3S3`!~8$<=S3a!|h$<iS3bQ3YO1O3S3cg01=IS3d!s8$g01=iS3e!tC%>GS3fQ2Hf2O2S3gf1g01>eS3hQ2HO1O4S3ig01?CS3j!s8$g01?aS3kg01@ES3l!s;'A0S3mg01AOS3nQ3ng01AoS3og01BOS3pQ!sQ&Q3mQ!sG$Q!sB$C3S3q!sB;WS3r!tt%DBS3sQ2HQ1VO2S3tg01DeS3ug01ELS3v!sA$!#oU%2S3wO4g01EoS3xO7S3yQ!t29Q!t,'FOS3z!w2$wQ!t6&!#c,'3{O3S3|g01G2S3}Q!t;&3O2S3~O4Q3xO7O7Q2oQ3nO1Q!u`9!tO@Q3tQ3uQ3t!st&S40!sVE}Q!tL+S41O7O8S42g01GY!s_,oO2S43g01H;f0f2g01HmS44Q2Og01IGS45O2S46Q1?!s9&gf0f2O2Q45O3dg01JS!w:%f1O3O4S47i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#`B$7i284__x!|A%8!{{&!#=0%Vf1O2S48Q3UQ1Kf1!wG-49f!}+$!sQ+!xs%4:!#9N$!s_%;O2!}\-7!s+$8f0!#hB$!#=;&p,3HmcO3i297__arith!tv$9i2:;liafast_de!uB%:S4<!tC/2~!wA$0!#=0$4=O2S4>Q3UQ4=!#jQ3!s%5;!#@+0!#>J%4?O1S4@O2S4AO2p,4Hl15!#3B$Q3Xp-0!tA$!~#%Q!}u&Q!}e%!ul$BQ!}L&Q3k!yF9!zL]!yt,Cg01K2S4D!s[7f3O6S4EO7S4F!{kC40Q4CO7O8Q43Q47!y[%!yO%!yF%!y>';4__p!yL%;!u|&!y>+0O2S4G!uv%!s=$4:Q48!xm6;f0Q3UQ2>!#Cg,S4I!y%$!xx'S4J!xp%!xa%!x^0FO2S4KQ1UQ2F!xP$\O1S4LO2S4MO2g01KV!x}%f!#|+%2Hg01M1!y:&2S4NQ2FO3S4OeQ4Og01NIS4PQ1=!#|e+!s3$?Q1=f0Q1HQ1K!#Om%2S4QO1S4RO3i2<1b!v%$<g01NgS4!}K%=!sW$!so%Q4QQ44!s=%!u~%Q1HO2S4T!y`%!y]7!yS/!x}@~g01ODS4UQ3z!uZ%OkS4V!sB%!#6,%!u%%WO3S4XQ!s-%Y!yV&!xZA!u&$?Q2Hf0!ut$7f0!ss&Z!s-&[O3!xC%!~+$spO1!wx08!#=A%NQ2RO2p+01JO6!#=^%!s@'1SO2Q4RO3g01PN!#V7%!y%%fJg01R1S4\!xe%!$&0$2S4]Q4IQ3QQ!s/%4\Q!$$5-!~O4!#Ip'n!~B5^O2S4_!#Uv$4`Q3QQ1WQ4`!sz$cQ1e!s8$!s/$4\Q34Q35Q3Q!s/&4\Q3HQ3S!s8$!s/$4\Q4>Q4A!tj$!s/$4\Q4KQ4M!s8$!s/$4\Q3DQ3G!s\$!s/$4\Q3KQ3R!s8$!s/$4\Q3N!s5$Q!s/%g01RNS4aQ1?g01RjS4bp,1tg01TJO3S4cQ1?Q!s:+UjO3S4d!tB$cQ4aQ1UQ4_!#Vx-4eQ1h!sF$e!sF,38O2S4fQ3;!s@$fQ4aQ3=Q3>!tU$=f4i2=3H19!y3$=Q3>f4!s1%fcO6S4gi2>3H18!s:$>Q3;Q4g!s2%!sF%hi2?3H17!s:$?Q1hQ4h!s2%p+01SO6S4ii2@3H15!s=$@Q4dQ4i!s2%p,2HtO6i2A3H1!z]%Ai2B2H!t=%Bf0O!s\&i2C2H!t3%Cf6O5i2D3H1!tx%Di2E3H13!s3$Ef5O5i2F3H1!#;<$Fi2G3H1!#51$Gf>O5i2H3H10!s7$Hi2I2H!us%If=!t=&B!t7&SO5i2J2H!ti%Ji2K2H!sH%Kf_O5i2L2H!tR%Li2M2H!tQ%Mp+01FO5i2N2H!tS%Ni2O2H!tR%Op+01HO5i2P2H!tT%Pi2Q1H!s1$Q!#5~%5O4!#NX+!#a6&4jQ1VO3f0!sA1!$0}'!#=T%kO2S4l!#QH%1WJS4m!}O&Q!#{9-!$3%&m!$3d$4nO2S4oO1!#77'g01XVS4pQ1<Q4oO2S4qO2Q3UQ4q!tC&!#36$rO2O2Q!t3+R!t3&2U!t3,2U!t3&sO2S4t!t3-Q!t-&tO2S4u!t-&uQ!s{3S!s{'X!s{-X!s{&vO2S4w!s{6wO2S4x!s{&x!s{4T!s{'[!s{-[!s{&yO2S4z!s{6zO2S4{!s{&{!s{4U!s{']!s{-]!s{&|O2S4}!s{6}O2S4~!s{&~!s{4V!s{'_!s{-_!s{%50O2S51!s{551O2S52!s{%52!s{4W!$$Q/!$4@%53!t0,53!$9/%S54!t,64O2S55!t,&5!t,'1>Q1xQ2O!#P/4[!#P/0S56!#V/'2Q24f1!s=&7O3Q!$0r$!#{\Cf2g01Y@!#iR&g01Zb!#Dc%2>g01\:Q!$,X%O1O4O3S58O;S59!#QE%]f!uS$:Q2Df5Q1V!sS'Q2F!s4$JQ2LO7S5;!#Qc/1@f8f!vz$<!vh&a!#Ql$S5=!#Qo-g01]QS5>!#SCFb!#SCEbf!xX$?Q!#SF=d!tX'@!#SI>i2R2R'!s4$Rf7Q5>!th>a!th2!wy'8Q!$5u'!ty5a!#U>'Df8!vw<!vt3:f1O2!u?&c!#U_Bf6g01]kS5A!u&5`!z$3B!u,+7Q24f6!u,/!z$J6Q2AO;S5C!u\,`f6O2S5D!u_&7!yX>E!ub39!yX%F!ue&b!s5%G!uh1S5HO2S5IO2S5JO2f4Q5AQ5CQ5Jf3Q5Ce!s5$DQ5If2!s1$EQ5Hf1f0O4!s$,i2S3Hfr!vS$Si2T3HS!#9a$Ti2U2HF!s2$Ui2V2H!#;>$Vi2W3Hms!s3$W!s+$<i2X1M!s1$X!s+$!~EA!$<d$20!#3P&<Q20O2dO3Q1=eS5K!ye72!s\'3!s\-!#4-$S5L!s_%M!#3%%O3Q59Q5:Q!}O%1?Q2OQ2Pf0!$5C&!$70&4n!s/'s!s/'v!s/'y!s/'|!s/&50Q!$5^2O2Q2cO3S5NQ!~91!#^QIbQ!uc91Q5M!|J6!~9/5NQ!}zA!}t%!#ND,!s+;12<!s+$X!s+$2g01^F!z]%O!s3$hS5O!#?7%!s<%3S5Pg01_K!sL'S5QO2Q5QQ2OQ5OQ5P!xl35BQ57O3S5RQ!#6Z'b!#6Z$S!#6Z:GQ!#`2%Og01_hS5T!s7%O2S5Uf7g01`HS5V!sL&!#:B%1Q12Q!#lM$S5W!s,%X!#lx&!$J}$5YO4S5ZQ!sa0[O1S5[Q1pO4S5\n010!s#$20000S5]O3Q!$>b'5]O3!#4I1!#86'f!#4C4S5^!x{Jg!#815S5_!#692g!#84$`!#3[%1!vY@Q5Uf;Q5ZQ!uK5a!uK0a!uK4!#9%'i!uK7b!z,k!v;?5B!u{&c!u{3`!u{%d!u{L4!u{9e!u{0e!u{7!#6r4fO!#h@9i2Y3FIN!sN$Yf1!{o0!{a%!{UE5ZO3S5g!td-!s7$hO7Q!y`;!y:/!y-?5gQ5hO7S5iQ!x-mg01`hS5jg01aIS5kg01bWS5l!$+G'g01ccS5mp+01^g01dm!uO$QQ2Hp,!#70%H!t{$!s/^38!sx'2mc!sC'M!t&i!s//3bQ2HO1!#8T1!s$<S5ng01eJS5oO3S5pg01fWS5q!$8w$g01h1S5rO4S5sO3S5tg01i;S5uQ2cg01jIg01k;S5v!#N|&g01lIS5wQ2z!s%~!s%?|O1S5xO1S5yO1S5zO1S5{O1S5!s?$}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO2S6Rg01mWS6SQ1VO1O4S6TQ2QQ!{0$neg0203S6UQ6QQ1RQ1pO3S6VQ6UQ5wQ!sv%WQ1m!$2G$6XO2S6Y!se'21?!s]&2|g022MQ2{Q!t6'2S6ZO4S6[!sT%Q5uQ45g023[S6\Q6ZQ!t_-]!sJ,2cg024MS6^g025?S6_!tW$!uJ$`!sZ$!#U>%1S6aO2S6bQ6`O4S6c!sj/Q6\Q6_Q6_g026MQ6`Q1RO2Q!v/%d!sm$pO1S6eO2S6f!tY/g!sm2g027[S6hQ6hg028iS6iQ6f!sp$Q6iQ6b!ug,O2Q!ta%j!sw/k!sw1^Q!u=&!sE&lQ3bQ5kO1O3S6mO3S6nO3S6oO3S6!wR$qO3S6rO3S6sf=!#fr&2:7S6tQ5sQ6!uN$!s1%!w@,uO3eQ!#4R,!sE$TO4eS6vQ5j!t^$tQ6YQ6r!#lg/!s%&QQ3YQ3Z!#x\/5xO2S6w!s:']Q3^O3O3Q3!ui$x!s[:yO2S6y!s[-_!s[-z!#gH&!s:%!#n'&e!sR$gf!#n6&3O2S6{O4S6|!#n;Z!#nRV!#h4$CO2S6}Q3uQ3w!#n]&6~!saBw!sV$!sg%FO2!s^'70O7S71Q!#o=95O6S72!#x#-!u[8g02;AS73!uIV!#yg$!#j`&4^O2S74O3S75Q3uQ!#k#%!#yc$!#D}%2S76!#j|$77!#j|&!t2@76!#r%078!uG-!u'^!u1+wO3S79!#{z&pO2S7:O3S7;!tF$!sM$77!sE'mO2S7<O3S7=!u4H!sf+4WO3!sw-!t>+RO2S7>O3S7?!#|w'O8S7@!#shB!s+$8i2Z4__x!#dV$Z!s+$;!}101!$C7'C!#Ub$Uf1!yZ$S7AO2f3O2!$Az&Kf1!x0&BQ37f3!#bj$7C!s[%3f!$8j%!sS&Q1Kf!se$S7D!vT$!#oa%4!s]&E!vJ$!sb$Q1KQ7E!s>$!s1$D!ul&F!#B+$!#Ab1!#{>%!s+$Z!s+$;f0Q3S!$C]%!#oZ%p,1Sf\f^O6!#pX-!tl,!#4o%QO2S7G!tn+!s<&WO2S7H!to2H!to,G!to$O!u>$I!#5M4YO4S7Je!#5M,[Q6qg02;eS7K!sR,2y!$;a+30Q1VQ2yfmQ4<!#u#+2!#{a5i!#u&H7?Q!#t}&Q7?g02=AS7L!s4$:Q3tO3O3!#tlG!y^%!yD'?!s+$!xL$0f!}d$!#jH%7N!v9$NQ!$>n$1V!v?$3!wy/f0!we0O2!wa/S7OO:Q1tQ3d!$[u$7PQ7P!zZ$?Q1uQ7PO1S7Qg02=dS7R!$LT,HQ2yO1Q2|O4g02>jS7SQ7Pf0O2S7T!#zT+2?LS7Uf0O1Q!#D]$Q2{!#T&$7VO3O2i2[2b!#Yy$[O2S7WeQ1tQ!tT/7QQ!tG2!yI&mp+01_Q5p!t$&O1Q5rO4S7X!#=M$!yD$!tp%Q!ta,Q!t\&6tQ7XQ6ZO2O3!#JT%!tO$Y!yp5[O4S7Z!yp/]Q6p!yE0!#;\0g02@IS7!s1&A2!sH$E!#6h'\Q3]O3S7!$6E&!sO$Q7\Q3^O3Q3_O3S7^!#<+%Q3c!#;z4!$5X$f!s632!s65g!#^Z$S7_!#<AC!#6-?!#8{$\O2S7`!{G$!$2p'7a!#:fA!#~BBQ4UQ7`!su+b!su,!s^E!tU-cO8!#7BH!|b/f1!zJ&d!s6'f2O3S7e!s5&2!sE&f!#5f:f0Q2FQ4Nf3fBO4!#5K0!z+%V!si&g!sz&!#5D&ZO2Q6uO3S7h!z05]O4!z,/cQ6o!$&Mf!#;0+3~Q3{O3S7i!$&&LUf0Q1Kf0!#w%,7jO2!v,%!$5#%!$%y0Q1U!ue'`O2S7k!s4'bO2O2!um5cO4eS7l!up-gQ6n!#F8'!s%+Q!#FA+!#FD3!#E\'!#FB&g02ASS7m!s1%B<Q!#?6'n!}#/oO3S7p!}++!$@1'7q!#F07!|w03!#F@%4O2S7rO4S7sO4S7t!}&a!$<9$!#Ed'7u!|wD!#G<l!#G1$76!tK+v!#FL:6O6S7wO7!sF;7O6S7!si$y!u6[!tw?4W!{;$!#4N$[O2S7z!u&+{!tb;8O6S7|O7S7}!tbZ4C!t&;9O6S7~O7S80!t&'g02BeS81!xrV!#G;,!#?+$3~g02CIS82!s:$>!%9o&!#xH$3S83O3!s]'wQ76O3S84O3S85Q7:O3!#63/O6S86O8!s$%!#69F!#FM$i2\4__x!$+?$\!#F[$i2]4__p!#<6$]i2^4__p!#F}$^i2_4__p!sV%_!}~<4;!#G</3O2S87f5O2S88f6O2S89!sD'2f5O2f8O2S8!$bq$UQ1V!sX%;f:O2S8<!#Aj-Q3If4!$+m&RO2S8=O2Q1Kf5!s~%>O2S8?!#Ee%VO3g02ClS8@!#ayE!#G=4\!#GC$!s+$]!s+$^!s+$_f0Q4IQ35Q3SQ3G!#G^4p,2mcfZf\fj!$/B%<!#6J/!$wh$!#97+f!#97%O1S8A!#6J4gO4S8B!#9<-kQ6mQ4PQ2OQ2c!s+$n!#C+'DIS8CQ8C!s=$H!#82+Q1V!#h918D!sJ%g02DgS8EQ2>!#pJ$8F!s[>GO2!#9,+!w'$O!$2D$<S8H!tc8Q!t^%1VQ8D!sc<!#;[%!#H{3!#7>$!#6}'!}1X{!|:2!|/;!z$'!ur+O3Q!yR'f0!x1%i2`7!$I<%!s7$`!u]61V!u]6eQ8Fg02EDS8I!sW$OQ8F!#wR$8J!$,|%2!z~$K!t@%Q8KQ8J!s2%g02E_S8L!wi'Q!$I2>!$I$D!$Gl-!#:WBuQ!#?@'S8M!#3dG!#S#&4H!$0L&9O2S8N!||4;Q!$GA14O6!yM7!z27eS8OQ8E!~v+!#k-$!~n%MO2S8P!#>Z$8Q!s6&RQ!w?,R!w?&S!to$MQ8QO2S8T!to%S8UQ8TQ8S!s5'VQ8LQ!sn+W!#_f:g02F?Q3_!#_9,_Q3]!#?o%!#?q/8X!wt+!#^a\!x$F!#>4'8YQ!#]?0!#RX?9!#E5,!#:P,76Q83O3S8ZQ79O3Q7:!#Ra'S8[!#9oN!y=02!#Y>'UQ1Vf2!#Y+&!#Y%$f2O2S8\!#8N+3!xS%8\O2!xP$O2!#X'C!$NO%!#7K1!$?\$!z>C2O!s2$R!#5i;!z]9S8]e!#873j!#87,^!#874kO4S8_!#87-!#h:'!~Om4C!}zIS8`!}},48!}r5S8a!}u2S8bQ1UQ6uQ7k!#J36lO4eg02Fk!uU%O2O6S8cO6!s$/g02GLS8d!s`0!#kV$6TQ6sO3O4S8eeQ8eg02HYS8f!st$!t9-7XO3S8!#m,&6l!s/'!#lF&!#mH'!#n@'!#o5'!#ob'!#pA&Q6T!#l]+O!{c$h!#vK,8if0O4Q!t}/7XQ8iO4S8jeQ8jQ5AQ!$P6-`!$?g&D!%?u$8kO2S8lQ!%U+-T!sX9J!sX&mO2S8nQ1NO3S8o!sU<Q!sU&pO2S8q!%T6-S8r!s\52RO2S8sQ4RO3S8tQ3XO2S8uO2S8v!$RQ$_Q5AQ8oQ8vp+01^!s4$rQ8up+01]!s4$tQ3XfAQ1E!$7/&!t5,!uY$!#[2+`!#[248wQ5wQ6FO1S8xO2!v%18n!se&8wQ6Q!sD4q!sD-`!sD4s!sD-_Q6WQ6SQ32O1O2S8y!sT&3X!$#d&S8zeQ8zeg02ImQ8w!v=&QQ5T!#Ab$K;S8{O2S8|!$1#%8{Q1DQ8xO4Q2QQ!s=0JQ6Q!s=6QQ6`!s=6RQ8yO4Q3bQ8|!#}h+S8}O3S8~eS90Q8~!yh$TQ1WQ3U!$U}7!s%~!s%H4?O1!s$AS9!sGB!s$CS92O1S93O2S94O2S95!#K7%!$f-&Q!sB%6O2S97Q1TQ!s+%!sH/1BQ3LO1S98O2S99O2S9:!sJ34@O2S9;O2S9<!sf4RO2S9=O2S9>!t&69!tu$?O2S9!sk$A!sJ612Q92!uF%BO2S9CO2S9D!sO&!#Ap$3!tl$EQ3UQ38!uL&FO2S9G!sv']!xv$!%Ql&!wN+!%S@$W!vT1HO2S9IO2S9J!t401MO2S9K!th$M!t4&LO2S9M!u+32[O2S9NO2S9OQ1TQ!t}+!w@,!t3$PO2S9Q!uj79O1S9!vZ$SO2S9!sG$!v|6!uB2P!u=/UO2S9VO2S9W!sd,!s2%!sj0DO2S9XO2S9Y!ue/g02LIS9ZQ2HQ2{Q5oQ1VO4S9!uQ$\Q3UQ9[Q!wX%]O2S9^!sc/Q!s^&!$v$$!sc,_O2S9`!sc$_!sc&aO2S9b!sc7|!s^,cO2S9d!s^$c!s^&eO2S9f!s^65x!s^,gO2S9h!s^$g!s^&iO2S9j!s^7y!s^,kO2S9l!s^$k!s^&mO2S9n!s^7z!s^,oO2S9p!s^$o!s^&qO2S9r!s^7!vs-sO2S9t!s^$s!s^&uO2S9v!#9X$9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AQ5AQ1WQ94!#Q5%8`Q8af0Q4`p,1Sp+01ZO3!#@q-!#Bfa!#\r:E!#H_A5Q3uQ!#[o/^O1O3S:B!#HN&:C!#ITJ3~Q3}!#{d%!~I$:D!#Rx&!#OCN1Tf1!#Hr%0!#zu$:EQ!%iF$Q3Uf1!t&$!#Dd4f0Q1W!v{:O4S:FQ5AQ97Q:@Q5AQ4:Q96g02LeS:G!tD$Ug02MS!s1+NHO3S:H!z'%:IQ44g02Nmg02OSO2S:JO4S:K!sz'?Q!s2&:Q:>!t-'9Q:IQ!sO%L!sC$<Q:=!sC';!sC,M!sC$>Q:<!sC'=!sC,N!sC$AQ:;!sC'@!sC,O!sC$DQ::!sC'C!sC,P!sC$GQ:9!s/$EQ9F!y{y!#eSF!$+3':QQ4EO7S:R!#V$N4X!y`YQ!#aA$!~B$Sf!~D$!#;G'7f1!$%$$:U!yf:35p,2spfm!}a~!}aL!#qQ$!}N-VO7S:W!vdI4XQ3}Q!}F`f0!$rc$:XO2S:YQ3UQ:U!}B=34!vZ8O4S:Z!zN$JQ:8!zt$]Q9IQ8b!#qy;3c!$&@7!v{Q!#kO84O6S:[!s[;72!#XpX!$7Y-M!$7Y+:\Q7wO7!%0>0!u<P7x!#7tAi!#rm0:]!#7aWH!u&-^!#lfO;!s+$]!s+$^!s+$!#l:61Tf2Q1Tf!#Ma$Uf1!vE$f4!#M=$Q1Tf6Q3UQ49f!}T$_!#8F$2!tg$!#j|?!#jp9]!$y-&H!%/r,2mcf_!#ZI%8!z`1!z]$MQ:7!s/$KQ9L!zZ/!zTW41!#w>p6~Q:[O7Q72O7S:`!#eJO9!xJ+a!xJX!u{0U!%-R&:!#Ee,3C!#_Q&f4O2S:!&#K$VQ7D!x-If0!#of$!$8A0]f_!$8A2!#~2=!#~/1wQ3`!#}N4:d!#}NF6{O4S:eO4S:f!$Dcp72Q70O7!~u$S:g!~t{z!#9/1hO7S:i!t<[|Q:CO7S:j!#fqL!#9p,S:k!#yBR!#3`M!#>2%Tf3Q7A!z='l!#3X$1Uf3!#Du%S:mQ1Tf8!#E<%2Q4^O2!sB+n!{=$Kf3!se%o!#;&0!#x&B!#4281WQ34!{<$D!$@\5_fm!#F3$:!#475OQ:6!#Cd&N!#Cd&!#C~&5Q!#Cm%QQ:4!sL'P!sL0TQ:3!s@'S!s@0<Q:2Q!#ET%WQ:1!sL'V!#Dr+p!sO'0!sO,9~Q!s>&YQ9}!s['X!t%0^Q9|!s/$\Q9]Q!#H0&Q:HQ9[O4!sN,bQ9{!s/$`Q9a!sN1_!sN/fQ9z!s/$dQ9e!sN1c!sN/jQ9y!s/$hQ9i!sN1g!sN/nQ9x!s/$lQ9m!sN1k!sN/rQ9w!s/$pQ9q!sN1o!sN/vQ3X!s/$tQ9u!sN1s!sN'!#cD+!s$;S:q!s?9!#Ri-g02P9S:r!#cw%a!#cw4:sQ6FO2S:t!%#6$:t!{%$O2!#SX/:rQ:sQ6GO2S:!%+Z%:u!sO>HO2S:v!sO&v!sO>IO2S:w!sO&wQ98!sO;JO2S:!%,$%:xQ4@!sO;KO2S:y!sO&y!$Hq%!sO7LO2S:z!sO&zQ9?!sO;MO2S:!%,N%:{Q9B!sO;NO2S:|!sO&|!ul>OO2S:}!sO&}!#A{$!sO8PO2S:!%,t%:~!sx=2zQ6PO1S;0O2S;1!sW%;1Q2[!sW=;0O1S;2O2S;3!sW&3!uS=2zQ;2O1S;4O2S;!%,S%;5!u2=2zQ;4O1S;6O2S;7!sW&7Q9R!sW>6O1S;8O2S;9!sW&9!xY=2zQ;8O1S;:O2S;;!sW&;Q9U!sW>:O1S;<O2S;=!sW&=!t0A<O1S;>O2S;?!sW&?!t0A>O1S;@O2S;A!sW&AQ1D!sW>@O1S;BO2S;C!sW&C!wNABO1S;DO2S;E!sW&E!sWADO1S;FO2S;G!sW&G!sWAFO1S;HO2S;I!sW&I!sWAHO1S;JO2S;K!sW&K!sWAJO1S;LO2S;M!sW&M!sWALO1S;NO2S;O!sW&O!sW'!#pE+!s$QS;PeQ;Peg02QC!t6$QQ5Tg02RRS;QQ2!uw$RQ5VQ!s4$Q6FQ93O4S;SQ2QQ!s@0G!s@&T!s@4H!s@&U!s@4IQ98O4S;V!s@4JQ4@O4S;W!s@4KQ1RO4S;X!s@4LQ9?O4S;Y!s@4!vw$4S;Z!s@4N!tj&[!s@4OQ9HO4S;\!s@4P!sZ&]!s@3;0Q2[O4S;^!s@42!tP&_!s@44!t6&`!s@46Q9!u`$a!s@48!v<&b!s@4:Q9UO4S;c!s@4<!sZ&d!s@4>!sZ&e!s@4@Q1DO4S;f!s@4B!uF&g!s@4D!s@&h!s@4F!s@&i!s@4H!s@&j!s@4J!s@&k!s@4L!s@&l!s@4N!s@&mQ3bQ;RO1S;nO3!s$WS;oO2S;peQ;pQ5AQ!$/E,!$Y2+f0O3S;!%E6%;q!#6J%S;!&?7$!%02$!s^6!#nw$!sc%s!sc&s!sc+t!sc%S;u!~:$!#{8$S1S;vQ30f0O2Q;repB0123Q5AQ!sM$!us$vg02TO!#@n$!sN%t!sN'!#B0$!t^2g02V3S;w!#AV%c!#AV4;x!u[+!#?;%;y!tv&!uX9;wQ;x!uW1!#?K%;z!s_1!#4e$S;{eQ;{eg02W>!tV&b!tV4!xU32{!{7$!s=4!#ro%!sB$!xf&2S;|eS;}Q;|Q5Ag02XMS;~!$+Y+;xQ5Vg02Y[S<0Q2OQ6XQ2cO4S<1O4S<2Q1TQ!sV4Q!sQ&V!sQ&3O4S<4!sQ@UQ6dQ1B!&Mf$<5Q1mO3S<6!sg&7O4S<8!sgCW!#w90[O1S<9O1S<:O1O1S<;!$x~$<<Q45O4S<=O4S<>!s|OPO1S<?!st%@Q<;O3S<A!st&BO4S<C!stFlQ<@O3S<D!s_&EO4S<F!tUI:O1S<GQ1lO3S<H!sg&IO4S<J!sgH<?O1S<KQ<GO3S<L!sg&MO4S<N!sgE9RQ<KO3S<O!s_&PO4S<Q!tHFmQ9RO3S<R!s_&SO4S<T!s_?<6!sQ&UO4S<V!#w1$<WO2S<!s0$YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`Q5A!}-&!%aG$1mO2S<aO2S<bQ1UQ4QQ4rO2S<c!#kOa!#nAP!$?V$4XQ7<O3S<d!#Ww&<e!$:UI<f!tx&!#nA'1KQ:U!uV&gO2S<h!$:k5<i!#nH,oO3S<j!#U|-S<k!u}c!#mZJY!#xz0!u}$l!u}+m!#mkO:Y!uz$!uw$32O2S<n!xD&o!#me?!uw$p!#Xu11!vo-6tQ;x!$rG$<q!vz&!s~$s!t?&<q!$rM$!t<%tO2eg02ZgS<u!s_$XO2eQ2O!tu$K!{<'1O3g02\2S<v!{^02G!sH-S<wO4Q!sm%<wO2!$Bk,101eQ<2eS<xQ5AQ<4Q<_!{M,2yO2S<y!tn&1M!$U|$!tn%z!#hI~!#hI$!#gfQ!$zK&S<{!#gfc:bQ!#gD+F!#gD^_fa!#gDL!#fv,!#fQD!#enD!#dzD!#d[K;Q3uQ!|c-|!#d[~HQ:lQ:mQ:n!}B'o!z9,!#cw~fafop+01\!#cw3!~$6QO2S<}!#[;'!}z%}!tw,O2S<~e!}-&6VO2S=0!}x53O3Q!}s<3O3S=1!}s+=1!}s3S=2eQ<4e!}s$8Q<^!#:B/8PQ<5O2S=3O2S=4!tr&8PQ1m!}~'=5!$mxA!$lq,!$lBD!$kmD!$j#D!$heD!$h'+!#;eL85!#y;%!v/%6O3S=!%1c&S=8!$g/T!s+$\!{<;S=9!vp<4;Q89Q8:Q8<!wq-?!th&:!%HL?!{N7!$eK;S=;!$eNH_!{^$!$eN5S=<!y55!uF32!$t5<3]Q7oO3!#u74==!#u72!s+$7rf2Q!&4R+=>!$st;!vJ$?O4S=@O4S=A!#uVY7x!$&$X!$[%$6Q!%-\+!$q;$7O2S=BO3S=C!%5r%!$&L$JO2S=!#sq'=EQ7|O7S=FO7S=G!#uGZ~Q:hO7S=H!sgZ!$,R9:O6S=I!uwG3wQ74O3S=J!#wo0=KO7S=L!teq;O6S=M!$,>F=!tW,NO7S=O!#35I!#3/&7<!x&%!#;5+=P!#3#Zi2a4__x!%x_$a!#35:i2b4__p!sL%b!|{B1Tf5!#:-&Kf2!%4l$f!#kt$3JO2f6O2O2S=Q!#yA&f5!$57$=RO2S=SQ1Tf:!sd&3!$?n$=T!#y[&=UQ1Tf<Q!#y`%!$`3+S=Vf6O2S=WO2S=X!#9B&?!#9B+!#4eWa!#4k:!s+$b!$/L$!#=J%RQ3!&/~%!&N]+!#4z3!#=X&!#4}%>S=Y!#=aDdO2S=Z!#7$%[!#=d'=Z!uT,O2S=\!#=d&<!v$$]!#=d47!#=d>7O3S=^!#=d+^!#=d4_eQ<8!#=d$>Q<]Q!$W`%!#Q',<;O2S=`O2Q<cO2S=!'/-$UQ!#W5$2S=b!$kx$g02]<S=c!tZ,1HQ=`O1S=dQ5}O4Q45O3S=eO2S=f!$IC%2!$>5m:QQ:VO7S=!#E},!#6iV!#RB0!#=[%!u{$hO3S=!$px'=jQ<m!$>@D!|P%Q:SQ:XO2S=k!w#0:U!t&&lO2S=mQ<o!$>D0!&4[%foO2S=n!#;q0oQ5AQ=bQ=e!vl&!$w@B!un@=hQ3uQ4W!uU&!uK;Q=b!$vf&!s+$`S=pg02^<S=q!xi,=`Q5}!#W;l=j!#VXI=r!#VX+=m!#VB5=sQ!#V41=t!#V4~!#V4,!yi%=i!#Y,$=u!#8@/!uVKv!#V42=l!#5g5!uf-wQ!#U{0S=x!uf%g02_QS=yg02`<S=z!#e5'5}!#4>%!$p[&mO2S={g02`VS=|!#ec%=zg02a;S=}!$OL$a[S=~!sj+!sb'!&?3%!#7z'>0!y-$m!s?'mO2S>1O<!zya3{Q3uQ7<!zyD{!zy'!%><%`S>2Q1=!}H&=`!&+r$f0O2S>!#~u%>3!w+$`Q=}Q5}O1S>4O2S>5O2O2S>6fOf1g02b=S>7!sm3!ug$8O2S>9!sp$8Q>5O2S>!&DM%!s<+!t-%!%M`$O2S>;g02bdS><Q>9Q>:!sO32Hf!&6_$3Q1mO1S>=O2S>>O2g02cMS>?Q>9O1Q=|Q!#=U$3U!sY/!s4$Q2HQ>?Q3Uf1!uc%@O1i2c1y!sK$c!sQ%S>A!u&$8!ws&!uA%BQ>5Q>>g02ckS>CQ!#Hg2HQ1K!t>/!s191!%m~&!t%$g02d!#lP$Hg02e4!$yK$0O2O4O2i2d1m!s]$di2e1n!s1$eS>D!w[$`!tk&=`O2Q>4Q>=g02eXS>E!#mK&!s%$=}Q=}!tZ:;!&Fr&=}f0O!%nS&3S>F!zj&>1O<S>GOBO<O6f0O4S>HQ!wl$f=S>I!&bA1>!%+X&!&c%+!#8=&!sE$K!sE'W!#@P0S>LQ>IQ1MQ4kO2S>MQ9!sQ'!s7%N!s4'l!s_3OQ>Ip!&f5'>PQ1WQ!t6,T!sU3Qg02fnS>RQ1RQ1_O2S>SQ9=!tt'!$JD$!s1$`!sa3!#:X'RO2S>U!#3M$gVS>V!sr%f1O3pB0000i2f2H!#EV$fS>WQ!sS$!sd'!s~/!sF$XQ!t\%3!{g$Y!t\,32!t\+!#Cy2S>Z!s|&!tL%32!tL,!tF'[!tF0!#5z1fS>\!tF&!#4P,]!v%-!$~o'3!wN+!tP1^!tP0!sV&!tU5_!sM'N!tM1`!x`&!vm%aQ9KQ>U!t{'j!t;3b!sT$!&lO/>!#aj&!&oT+!sh,3P!sh3d!{u&!#6l3i!$]Gv=iQ!%ex-!#7jAwQ3}Q=u!#;V&7S>e!#CN_4X!tLT!&Pz'O7S>f!#N:H!#5K&!#M5%Q4Z!#CW$>gf!yO%f1Q1KQ>g!}S&h!#82$i!sX&:Uf!{H%f2Q<n!sB%j!y;-!#L5%f0!#9J%>O2S>k!#DB$<O3S>l!#:o$i2g7__sat2!$[k$gi2h!s7&!u1%hi2i!s7&!u<%ii2j!s7&!#gU$ji2k!s7&!uj%ki2l!s7&!$U-$li2m!s7&!#?4$mi2n!s7%3!#<G$ni2o!s7&!%Pj$oi2p!s7&!%]a$pi2q!s7&!tx%qi2r3Hx!sf%rO2i2s2Hx!v{$!%\X$3O8!$C@2Q!#n|$!w/%mO2Q<t!#<B$!#KS&Q!#KN1>mO1g02h:S>nQ37Q32!sc$O1!#K]%!w?%oe!#Mb2<<O4S>p!#N64=!#N6>=O3S>q!#N6'>q!#N63>reQ<>!#N6$CQ<\!#N66@O2S>s!#94$=`!#Oz&>t!#N>&@!uv&u!ui:sO1S>v!#N9,>wO2S>x!#N9^!#Mrw!u_$yO3S>!%Ot'>{!#3aF!#Gd+!#NDG!#N95!tI$|O2S>}!w,$l!w,&!}8/Q!#N61>~Q5AQ>uQ>w!#N6f>yQ3uQ=h!#F;B>u!#N61?0Q!#N1->s!#N1o>{!#KYI?1!#N1+>}!#4i3;S?2!#N12?3!#N1~!#N13>z!#N1$?4!#N1V?5!#N12>|!#N1??6!#N12?7Q!#K-->sQ!#J|0>sQ>4O2S?8!~A$?9fOf1Q!#Jo'>s!#HJ$?:!#I~%?!s4$;!#5I$!s<+!so%!#Je'?<Q><Q?:Q?;!sJ3>=O2S?=O2Q>?Q?:!#JK?!#I{'>BQ?8Q?=Q!#Ik^>D!tN$s!#Jq&s!#I+&Q!#H-/?>Q?<Q>JQ>LQ>MQ>OQ>PQ>QQ>SQ>TQ>WQ>XQ>YQ>ZQ>[Q>\Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ!#@|~!#@|5>z!#?VS?4!#?V+??!}1,!#?a]@O2S?@!#?a/?@!#?a$?A!y-%BQ!#?H6Q!#?0&!s+$g!s+$!&u+$i!s+$!}x%k!s+$!sP%m!s+$!#5r$o!s+$!{\%q!s+$r!#M^%!#=ZC!u$$!%{g$Q>m!&Yf'TQ!#:w:?CO1Q!#=]$<;!sf$!#=]0?D!#=]4AO4S?E!#=]4B!#=]>BO3S?F!#=]'?F!#=]3?GeQ<!&Qg$<FQ<[!#=]51lO2S?H!uV&s!#=]&?I!sO'l!uy&J!ud:HO1S?K!#=],?LO2S?M!#=]~!#=]V!u_%NO3S?O!#=]&?P!|BG!#=]c!tI%QO2S?R!w,$|!#=]E?SQ5AQ?JQ?L!#=]f?NQ3uQ>y!#=]B?J!#=]2T!#=]/?H!#=]o?P!#;,JU!#=]+?R!#:u6V!#=]3W!#=]~!#=]3?O!#=]%X!#=]WY!#=]2?Q!#=]@Z!#=]3[!#=]/?H!#=]1?H!#=]%\!~A%]!#=]0?!#_%%?^!#=]&\O2S?_!#=]%^!#=9+?H!#=],`Q><Q?^Q?_!sJ3!#=]$a!#=]%^!#=]L\Q?a!#=]b?HQ?!#`M%Q?H!#=]9bQ?`!#=]~!#=]u?O!#=]TX!#=],c!#=]f!#5#$d!#=]0d!#=]%e!y-%f!#=]~!#=]S!u$%g!#;,$?C!#=],!#:w;g!#=]+@!sf$!#=]1h!#=]4DO4S?i!#=]4E!#=]>EO3S?j!#=]+j!#=]4keQ<F!#=]$JQ<Z!#T<6GO2S?l!uV&H!#=]'m!sO&!$QK$2S?n!ud:lO1S?o!#=]-pO2S?q!#T<~!#T<W!u_$rO3S?s!#=]'t!|BG!#T<d!tI$uO2S?v!w,$Q!#=]FwQ5AQ?nQ?p!#=]grQ3uQ?N!#=]Cn!#=]2x!#=]0l!#=]pt!#;,Jy!#=],v!#:u6z!#=]3{!#=]~!#=]4s!#=]%|!#=]W}!#=]3u!#=]@~!#=]2@0!#=]0l!#=]2l!#=]$@1!~A$@2!#=]1l!#=]$@!#<F$8Q@1O2S@4!#5D$!s<+!so%!#=]'@5Q><Q@3Q@4!sJ3>=O2S@6!#=]$@3!#=]K@1Q@6!#=]clQ?l!#=]&l!#=]8@7Q@5!#=]~!#=]vs!#=]T|!#=]+@8!#T<gGO2S@9!#=]/@9!#=]$@:!y-%;!#T<~!#T<T!u$$<!#;,%g!#=]-!#:w9@<!#=]'1l!sf$!#=]0@=!#=]4HO4S@>!#=]4I!#=]>IO3S@?!#=]'@?!#=]3@@eQ<J!#=]$NQ<Y!#=]6KO2S@A!uV&!#fl&S@B!#=]&K!uy&C!ud:AO1S@D!#=],@EO2S@F!#=]~!#=]W!u_$GO3S@H!#=]&@I!|BG!#=]d!tI$JO2S@K!w,$u!#=]E@LQ5AQ@CQ@E!#=]f@GQ3uQ?r!#=]B@C!#=]1@M!#=]/@A!#=]o@I!#;,I@N!#=]+@K!#:u5@O!#=]2@P!#=]~!#=]3@H!#=]$@Q!#=]V@R!#=]2@J!#=]?@S!#=]3T!#=]/@A!#=]1@A!#=]%U!~A%V!#=]0@A!#=]%W!#=]&UO2S@X!#=]%W!#=9+@A!#=],YQ><Q@WQ@X!sJ3!#=]$Z!#=]%W!#=]LUQ@Z!#=]b@AQ@A!#=]%@A!#=]9[Q@Y!#=]~!#=]u@H!#=]S@Q!#=],\!#=]gKO2S@]!#=]0]!#=]%^!y-%_!#=]~!#=]T!u$$`!#;,$@<!#=],!#:w;`!#T<+G!sf$!#=]1a!#=]4LO4S@b!#=]4M!#=]>MO3S@c!#=]+c!#=]4deQ<N!#=]$QQ<X!#=]59RO2S@e!uV&A!#=]'!%vP$U!$}?%2S@g!ud:eO1S@h!#=]-iO2S@j!#=]~!#=]V!u_%kO3S@!$Zz'@m!|BG!#=]c!tI%nO2S@o!w,$J!#=]FpQ5AQ@gQ@i!#=]gkQ3uQ@G!#=]Cg!#=]2q!#=]0e!#=]p!$}8IS@!$P],@!$|}5S@!$P]3@!$P]~!$P]4@l!#=]%!$P]W@!$P]3@n!#=]@!$P]3@x!#=]0e!#=]2e!#=]%y!~A%z!#=]1e!#=]%{!#=]&yO2S@|!#5D%{!#=9,e!#=],}Q><Q@{Q@|!sJ3!#=]$~!#=]%{!#=]LyQ@~!#=]ceQ@e!#=]&e!#=]8A0Q@}!#=]~!#=]vl!#=]T!$CP,A1!#=]f9RO2SA2!#=]/A2!#=]$A!#;+$A4!#=]~!#=]S!u$%5!#;,%`!#=]-!#:w9A5!#=]+K!%Ud$!#=]/A6!#=]4OO4SA7!#=]4P!#=]>PO3SA8!#=]'A8!#=]3A9eQ<Q!#=]$TQ<W!#=]%!%90$@e!#=J&A!&`b'm!uf&;!uQ9<aO1SA<!#=J,A=O2SA>!#=J~oQ<e!{AG!#<\W<h!v%$n!#<FEA?Q5AQA;QA=!#<Ff7<Q3uQ@k!#<FBA;!#<F1A@!#<F/<aQ5}Q!%;>~!%;>/!#:Q$<d!#:Q$AA!#:QVAB!#:Q2<g!#:Q?AC!#:Q2AD!#:Q/<a!#:Q1<a!#:Q$AE!{H%F!#:Q0<a!#:Q$AG!#9o%AEO2SAH!~8%!s<+!so%!#:Q'AIQ><QAGQAH!sJ3>!{n$J!#:Q$AG!#:QKAEQAJ!#:Qb<aQ<a!#:Q%<a!#:Q9KQAI!#:Q~!#:Qu<d!#:QSAA!#:Q,L!#~FgmO2SAM!#:Q0M!s=&N!y-%O!#:Q~!#:QG!%CW$A!'oR+TQ!#7k;r!#:>'9R!{C%!#:>0P!#:>4RO4SAQ!#:>4S!#:>>SO3SAR!#:>+R!#:>4SeQ<T!#:>$VQ3!#Pu&=4Q=5O2SA!#<|&!%SS$2SAU!uI9=3O1SAV!'3@$!#:6$WO2SAX!#5k'!%3IG!'GA%|O2Q!'$#'SAY!sM:}O2SA!s:2{O2SA[!s:1zO2SA\!'3@&m!s+$n!&h?%_O3SA]O3SA!'I&,A_!t@:~O2SA`!s:&AZQA]!s[-a!s[&AY!}T'O3SAb!%^$$!}_+!%4cD!'%+r7vQ7xO7Q=F!&7PD!'E]V!%2f$!'GI$7zQ4W!'=F+!#<n@!$Ib0O7SAc!upZ7{!%5k$Ad!sg[~Q=K!&:g[4CQ=N!+DeD=8Q=PO7O8SAeO!%?c`!%3Z6!|r;!'#L'87f6!#4H$1U!%2F$!%3K$4O!%3K&SAff7!#4m$gQ1UQ=TQ37f6!$mh$A!$4G$f6f!%xr+UQ32f7O2SAhQ1Uf7!%3y$Ai!sE$f;!t7&5!%3v$Aj!sE&k!tT,Vf5O2SAlQ!%4%$!,9M,f8O2SAmO2SAnQ!#J2-!&oD$6!&tq%Kf7f!$UH$Ao!%2%$ApO2SAq!#97%Ao!#@g+SA!%4_@!s+/!#9;'!s+$!%4kA!%K$%R!%BL'!%4Y=_fafc!%4]1!#:D,:Q5AQAUQAW!#Fbf=6Q!$}kGAU!#Fb2s!#Fb/=3Q2|Q!%DFI!%Cm,!#5DD!%A?D!%@xD!%?[D!%>LP=7Q7>!%>L2At!}htB012_!s+$bSAu!vtCQQ=SQ=UQ!%<u'=:!$tn$Av!#I,0!{3b!s+$!%<x%SAwQ!%<90!zT&=yQ!%-l,2|O!%-l0!te$xQ!%-g,Q=!$gC$!%-]4>0Q2|Q1R!%-M&!sb$y!%-Mi>!{`Dxf!%-M2Az!%-M,3!#LF1=3Q=}!'j'$A{O2SA|!#4'$}fz!#LN-=3!#LN%~!#LN&|O2SB!+-y%!s<+!sw%!'TS'B1Q><QA~QB0!sJ3!#K:-RO1SB!sV$3O2g02hZQA~QA~Q44p-0QA~O2Q1?!s1%QA~O3eO3!#L}J|QB3!#L}b=3Q=3!%+>&3!t[$!s1%Q=3O3eQA{QB2Q!%,4M>F!y9&AyO<!#Mj,B4QB1!#MjBR!':c'B5Q9=Q>UQ!%#p$8=!|C1SB6!%#p0R!%#k3B7!%%B/!sh0!sF$8!#O&F!#G5<!#G83A`QA!'R7'!sB3!%T$,7oO3SB9!%Sz3O!'Rh3!s+-=?f4!%S`%6O2SB:O4!%T8/B;f1Q6{O4!#Pjv!%P[%!%N=$Z!s5'~!%SZ&8O2SB<!u7$=6O3SB=!#QAS!sy%B=Q7>!#Ei'O7SB>!#CmC!t&@!'K'$!tt%P!&VZ+B?!s}C!&S=r!tu@!'KU$B!#>8&SB@Q7|O7!wq^B<Q!%X-&!%W{+BAQ7~O7!#Ga_I!sd\8Y!u/G76Q3{O3!%U{/!+fcb~!zLT75!tI+O8SBB!#Ixbi2t4__x!sL%t!s+$!#J-H!#YU-!#Gr$2!#Gr'0!#J'%<5O2SBC!#Yj/BC!#:G,D!#6B$f6!#;b$!'9E$SBEQ!#l/'3Cf7O2f9!#K8-7!#K8%6O2SBF!#K;%f:!#Jm,1Vf4O2SBGf!+f--f7O2SB!&Z?$Kf7!%8x,BIf!&H_+Uf6f!&CM$f7Q1Kf6Q4^!u#%!#Ikit!#Ad4f0Q4`!#Iq$!%?j,!%8n&!&`//!%3D%@O2SBJp,1Sf>fkfnfpp+01k!#J&%?!#BK,!#]H_i2u!%2A%!yk%ui2v!s7&!yv%v!s+$!#]j;=\Q1TQ!#[7;[!$F0+m!yE$!#]Z0BK!#]Z46O4SBL!#]Z4U!#]Z>UO3SBM!#]Z'BM!#]Z3BNeQ<Ve!&QG;g02i@!t+1QQ5T!t/%O2SBOQ<1Q2QQBOQ<3!s/'7!s/'=!s/'B!s/'E!s/'I!s/'M!s/'P!s/'S!s/'UQ3bQBOO!+2W9SBPO4SBQeQBQg02jOSBRp,2fxQ1zg02kaSBSQ!+0O$;NO1O1SBTQ2QQ!'Oc%!s/$45!s83!s/83bQ2!tV-SBU!s,%VQ2QQ1uQ8{O1Q7SQ8{!'eA$3b!s<'O1O3SBWQ8}Q;oQBPp+01dQ5nQ5o!&8R-Q20!+?n-g02m:SBXQ6SQ23O1SBYQ2QQ8{Q5w!#JU%!s4+!+{V%1SBZ!s<&6W!sE,5xO1SB[!s7-yO1SB\!sQ'SQ2UO1SB]!s7-EQ5WO1SB^O1SB_!s?0!+Cq$!'1j&SB`O1SBa!t+-}O1SBb!sZ,5X!t{,vQ5YQ8x!#Bl$8{Q6Q!s/'`!s/'!u9+!+,L$!s4'_Q8x!+0u%2?O1SBcO1!sm,!s>$3EO1SBd!sZ,e!sc,6i!sw+!'j$$SQ5Y!sh1!+W6'SBe!tR85wQ6;O1SBf!s7-<O1SBg!s7-=!sV0>!s40?!s40@!s40A!u-,!w-+!&;<$Bh!u}53J!#7g$i!s?'hQBiQBe!v1212Q2Z!sk%jO1Q3b!zP%3!s$MSBk!s=9lQ2Qg02nISBmg02oUSBnQ6dQ<5Q2|QBe!&@K$BmQBn!&96%5}QBg!s=29R!s=$f!s=2<KQ5}!v5$:O1!sB3G!sB'9!sB41l!sB'8!s^5@!sB&5~!sB5;!tU$bO4Q3bQBm!vB5SBoQ;BQ!&Bn$!&P/'!&Ov'!&Oe'!&OT'!&OC'!&O2'!&Ny'!&Nh'!&NW'!&NF'!&N5'!&M|'!&Mk'!&MZ'!&MI'!&M8'!&M#'!&Ln'!&L]'!&LL'!&L;'!&L&'!&Kq'!&K`'!&KO'!&K>';m!s/&!&Ep-9B!&Ep<!sB8|!s=85x!s=9y!s=9z!s=9!t]95!tA:}!s=9~!s=860!s=9!u\962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=%!&SJZ!s$cSBpQ2QQ<0Q6X!s/'V!s/&<6!s/'<!s/'A!s/'D!s/'H!s/'L!s/'O!s/'R!sn,3bQ<0!#5'6q!s/'rQ!#C^'<0O2SBsQ!&I?$!t`%6X!#5q%s!#@]$tQBq!sX&!s%%8{Q2HO2SBuQ;QO2SBvQ8{O2SBwQ5VQ!s4$!s/$uQ;QQ5V!sV%!+Ht$O4!#{@$6Z!t2&w!t2%xO9SByQ8iQ44Q5Tg030aSBzQ3d!'X8$2SB!sz%!s9+Q!sU$O4SB|!#^v$B{g0320SB}Q1zQBSQBTQ45QBVQBWg0337Q20!#Bw$g034ISB~Q2HQ5nO2QBPO5SC0Q!'YN&8QB|O3dQ46g034iSC1Q16f0O!s,$!+rC&?Q16f2O1f1f0!+1w'4pf3!,8Z$p!+;F%3SC!#Mk%!sI,!$>T$!s/$0O2!sc%16f3O1f!%aL%1000SC3QC2!sB&4O1!t$$!sB&g035Gf2!tJ%f0n20!#Ia&12!s-%0i2w2b!#Ky$wi2x2b!'o>$!%WR$eSC4Q!uM4C!+7C$w!s+$!,k9$eSC5f0Q1<Q21Q1HQ20O1SC6!#c:%20!#c:'!+t>$2!uO%Q1<QC6O2O3d!#gS%QSC7f4f3!u&&L!+Y\,Tg035kSC8!&Y$%e!&ZX4C9g0376SC:QByO1SC;!w:%T!+hI0g038@SC<g039NQ8}g03:\O2SC=QC;O2!+gp&C>Q!+lq'!wQ$SC?!'\e%!,Yv%SC!+fu/!tr%;eSCA!#M5+C9QByO4!+bB4!,[I1SC!+o_+0Q!'[?$!uF$<oSCC!uF&DO2O1g03>7SCEQC9!sf%g03?DSCF!sK&GO3!+h}%!#TZ&!+^Q$!vj/Q!ve+f!ve6HQ!vX0!v#+!uv+h!uv'I!uv2Q!uq0H!uq:f!uq3J!uq5HQ!ud%QCEQCH!sx'!uR9!+fTIh!tE3K!+cZ$CLQ!+cZ1hf0O2SCMQ!+`O<XQ5YO7SCN!+f$8j!yG%O!+c71CP!u-%O!+`{0!,LQ$!w`2h!w`6Q!w`=COO3SCR!wW@Q!wW/CK!w<5Q!w</Q!w<;!tu0i!tu6SQC;!,=O$!tu1!v=+!,aX%SCT!t~@S!yW:!,b~1SCU!+qf,!uA&S!uA/S!uA9!yOJl!t=3V!yO&W!yO3l!yO%X!u@$!y1:n!y1%Y!y13Z!y1>!w4+k!w46[QC;f3!w451@f6f1O2QCYO3SC\!w1?!t+%l!t+6]!yJ0V!w/+4!w/']!w//]!w/;!ti47!ti$!v1%!,eh%SC^!trEm!tr6_!y>:!,gO1SC`!u5+5!u5'_!u5/_!u57!y<I!#ZK0O5SCa!y<&b!y<220!y<%c!y<>22f!+rI4Cd!y9>!v}/!,$:&21!vw'e!vwD20!vw6f!xk0a!v\+8!v\'f!v\/f!v\9!t;71!t;6g!x4921!vw3h!tV+9!tV'g!tV/g!tV5!x2J4!t93i!x2&j!x234!x2%k!x2?6!x27l!~E?!vF43!vF6m!w[0i!v'+<Q!'tY,24!s`6n!vD/n!vD7!v/35!v/3o!t=+=Q1H!#bg$Cpg03@MSCqQ!s%7!sf&=dg03AUSCrQ5}!#D+%!vF%5Q2S!v4&3Q>vQ!sH8V!sH+?K!sH9Y!sH,o!sH9\!sH+@D!sH9^!sH,h!sH9`!sH+A<!sH8!'zf$5!-E/%Cs!sV,VQCrQ2|!+SO,Ct!wB+SCu!$'}+!xI%!w22!xI+5!xI6vQBY!xI+v!w9&Bo!xI>6!,8<9>QCpQ!x9C!up66!x4D6!x4D6!x4D6!x4D6!x4D6!x4D6Q!w~2!wn,!~+%ef0O1SCwQCuQC4Q!#Ll'4QCp!#Ld&3!#Ld24!#Ld+pO!#Ld0x!#7`&LQCpO3SCyQ!,Wt$CpQ1=!x'58!x':@f0!x&W8!x&D8!x&D8!x&D8!x&D8!x&D8!x&D8!x&?012<f1Q24f0O6SCz!vx57!vx:?!xK$!vyU7!vyD7!vyD7!vyD7!vyD7!vyD7!vyD7!vy=SC{!-ED%!,BEJ!vS%p,1XO;SC|g03BRSC}!sbKHLb!sh,Q=`!t}69!wA&SC~O2SD0f0!$Ad&rQ=s!&{~+p+01F!'kK14PQ;QQ5}Q;Q!$Ce&`!&AC'SD1!$Ci%012!&Pw&=vQ=w!&z&+!s{71UQ>!$]$$SD2eQB~Q1vQD0O2SD3g03CbSD4Q5}Q!t~%5O6!tU1!-3}&=`O2SD6Q1UQD!+j0%!tZ2!$,m$!$bsT!$VnV!+w9/w!+w%$D7!$1@K!'qt,O7SD!%Kj+!tZ]!$3m$D7Q=hO3SD9!tZI!s[%9!&bW'!te-!$dZP!wm$:EQ:UO2Q1!&Jm%O2SD!+sM&7BQ!+u&$2!$Tx$D;!&4d$D!%Kj%1KQD<Q1mO!#I{$!$lo4!,q3$!-9j$fy!y{3!t2$4_!&Iu$!z1$!y:%SD=O2eQ1gQD6Q!s2%D3Q!y};d!y}&>!y}%!,b\,!z&8!z,6!+IXD!xQX9Q3uQ!+}z+78O7SD?!yMa!+Io,7!yM'@!yMO@!yM]!s+$Z!ve,!y:&MQD;!yV%2!yV'A!sB&!+J4$7C!yL&B!yL,B!$g=$DC!yO;!s+$Z!yU+3PBL!xH+fx!+ln2gQ!xm%>5!xm0!yN:!-h[$!#5}+!#<]$eg03E8SDD!sD$38Q32Q=`Q>4fg!${kH!wD?!&FN$=!+lqNQ4ZQ>g!v:$!,o^:Q1UQ38!{f$e!tre!&]k$!,qiNUQ>hQ4[!trD>5Q4QO2eO8!wW'ODSDE!#<oJ!#@G/D0O3!#<z%DFQ!#<uO!#A7A:!#A7,SDGp,1XQ>s!sO9V!{O%HO2SDI!#=E'?1Q?2!#=E0G!#=EC>s!#=E,J!#=E,SDK!s~'5Q?6!#=H0G!#=H4?8!#=H%L!#=H'IO2SDMQ!#=C$!t|%N!#=C:>sO2SDOQ1UQDJ!#=Co!#;rp>yO3SDP!#5KNP!#;rc!#;Y1D!&4i$SDQ!#5%+Q!#;OKz!#;O:!&JO&?8!#;O&R!#;O&OQ!s2%DMQ!x1;d!x1&S!x1%!#;Ow!#:^p!x9%T!x9OT!#:^l!#:E5!xB$U!xB,!'El%DV!#:EWy!#:E5S!}`&!#:E1!xD7!#:E$!~},!#:E%Q!#:@/>sQ>4fh!#:@j!&O''!#:@J?@!#:@F>s!#:@g!&Iz$!#:@P?A!#:@F?8!#:@+!wR%ODSDW!#:@MQDGQ>vQDI!#:=+X!#:=S!#:@A;!#TQC;!#TQ,SDYp,1XQ?H!sO9Y!#:b$ZO2SD[!#:b+UQ?V!#:b0H!#:bC?!&kF+SD\!#:b/]!s~'YQ?Z!#:b0H!#:b5!sc%SD^!#:b'[O2SD_!#:b&!t|$`!#:b:?HO2SDaQ1UQD\!#:b~!#:ba?NO3SDb!#5ONb!#:bu1lO2SDc!#5F+c!#:bK{!#:b:!&GT&?!wF&SDd!#:b&aQ!s2%D_Q!x1;d!x1&e!x1%!#:b~!#:bi!x9%f!x9Of!#:b~!xB%g!xB,!&i2%Dh!#:bWz!#:b5e!}`&!#:b1!xD7!#:b$!~},!#:b7?HQ>4fi!#:bj!&L0'!#:bKd!#:bF?H!#:bhX!#:bUe!#:bG\!#:b+!wR%ODSDi!#:bOYQ?KQD[!#:b+j!#:bV!#:eA<!#:eC<!#h8C<!#h8,SDk!#;/$l!sO9!&IH$D!|#$m!#;/+yQ?z!#;/0I!#;/Dl!#;/,n!#;//!,C}&?}Q?~!#;/0I!#;/4@!#eo$SDp!#;/'!}\$q!#;/&!t|$r!#;/;!sE$sQ1UQDn!#;/~!#;/brO3SDt!#5tNt!#NkvGO2SDu!#5k+u!#;/K|!#;/;!&D~%@!#iP%SDv!#;/&sQ!s2%DqQ!x1;d!x1&w!x1%!#;/~!#;/j!x9$x!x9Ox!#Nk~!xB%y!xB,y!#;/%z!#;/W{!#;/5w!}`&!#;/1!xD7!#;/%l!#;/@lQ>4fj!#;/ks!#;/Q@9!#;/Gl!#;/h|!#;/T@:!#;/F@1!#;/+!wR%ODSD{!#;/OkQ?oQDm!#;/+|!#;/Y!#;2A=!#;2C=!#;2C=!#|DC=!#|D,SD}p,1XQ@A!sO9!&%j$D~O2SE!#y`+@NQ@O!#;T0J!#;TC@A!#;T+E!#y`-SE!,@P%Q@RQ@S!#;T0J!#;T5U!#;T$E3!#;T&E0O2SE4!#;T&!t|$!#y^;@AO2SE6Q1UQE1!#;T~!#;Ta@GO3SE7!#6AME7!#;TvKO2SE8!#68'E8!#;TK}!#;T:!&Bu&@U!#;T%E9!#;T%E6Q!s2%E4Q!x1;d!x1&!x{$E1!#;T~!#;Ti!x9%;!x9O;!#;T~!xB%!#}-+E!#}-$SE=!#;TW|!#;T4E!}`'!#;T0!xD8!#;T$!~},!#;T7@AQ>4fk!#;Tj!&GQ'!#;TK]!#;TF@A!#;Tg!&BH$!#;TQ^!#;TGU!#;T'!wR&ODSE>!#;TO}Q@DQE!#vX+E?!#;T\!#;WA>!#;WC>!#;WC>!#;WC>!$8uC>!$8u,SE@!#;y$e!sO9!'h{$EAO2SEB!#;y+rQ@!$6[1K!#;yDe!#;y,C!#;y/D!s~'vQ@!$6^1K!#;y5y!#;y%E!#;y'BO2SEF!#;y%!t|%G!#;y;eO2SE!y}$EC!#;y~!#;ybkO3SEI!#6fNI!#;yu9RO2SEJ!#6]+J!#;yK~!#;y;!&A9&y!#;y&K!#;y&HQ!s2%EFQ!x1;d!x1&L!x1%!#;y~!#;yj!x9$M!x9OM!#;y~!xB%N!xB,N!#;y%O!#;yW}!#;y5L!}`&!#;y1!xD7!#;y%e!#;y@eQ>4fl!#;ykl!#;yQA2!#;yGe!#;yh!$3VUA3!#;yGy!#;y+!wR%ODSEP!#;yNE@Q@hQEB!#;y+Q!#;y_!#;|A?!#;|C?!#;|C?!#;|C?!#;|C?!$MsC?!$Ms,SERp,1XQ<a!sO8!$Mz$SESO2SET!#<F'<fQ!+H{-p+01L!#<FC<a!#<F,U!#<F/!/4w%QABQAC!#<F0L!#<F4AE!#<F%W!#<F'TO2SEX!#<F&!t|$Y!#<F:<aO2SEZQ1UQEU!#<F~!#<Fa7<O3SE[!#73N[!#yxvmO2SE\!#7&+\!#<FJp+01@!#<I:<a!sx%AE!#<I&]!#<I&ZQ!s2%EXQ!x4;d!x4&^!x4%!#<I~!#<I`!-G%P=!#ym~!x7%_!x7,_!s9&`!#<;W~!#<;5^!}U&!#<;1!x67!#<;$!~r,!#<;7<aQ>4fm!#<;j!+Wq'!#<;KM!#<;F<a!#<;g!&BN$!#<;QN!#<;FAE!#<;+!wR%ODSEa!#<;ORQA<QET!#<;+bg03FM!#;j4!#;mA@!#;mC@!#;mC@!#;mC@!#;mC@!#;mC@!$bbC@!$bb,SEcp,1XQ2>!%0m'=3!#;w'!#9HZ!%j9<!,F00!%iz9M!sM$!$[yPTQ4GQ3UQ7j!~u%Q1TQ8NQ:_!#8<8!%cN0!/GV&!z@1!#70L!|-?=7!-O3+!s+%84!+GV+7iO3O3!%r--!#64V1!-4V00!,{-,<5O2!s@&8\!-OH%7j!v@%RO!-OM1!#68&!&1[4!v:1O8SEd!}>Pc!$ic'58O;SEefSfI!}<8!}?BA!$h`&Ef!z~%g!}E9A!$Ri&EhO2SEiO3SEj!}N9A!$?X&EkO2SElO3SEm!}W9A!$'z&EnO2SEoO3SEp!}`9A!#ow&EqO2SErO3SEs!}i9A!#[O'tO2SEuO3SEv!}r9A!#FZ'wO2SExO3SEy!vz'SEzQ45f9f0Q5Ag03GoSE{Q1zQEz!+;A%EfO5SE|Q1TQ!s@+!'lP$EhO5SE}!s@0!'V3$EkO5SE~!s@1l!s@$nO5SF0!s@0!'%Q$EqO5SF1!s@1e!s@$tO5SF2!s=,!&V'$EwO5SF3O2SF4O2SF5O2SF6O2SF7O2SF8g03I7SF9!s[$y!uD+Q=3QCtQ!s>&v!s>,<aQEx!s>'s!s>,@eQEu!s>'p!s>-AQEr!s>'m!s>,?lQEo!s>'j!s>-HQEl!s>'g!s>,>sQEig03JKSF:!{-'`!sF,!#<]c=iQ4U!$`>O!~z$>gQ>gO!/Py>!ti&!$r75NO3SF;!sR/SF!-;|&!$qi5!sU$=!t%0D2eSF>O8QF<QF!&`$&?1Q?2Q!t#3?!#BN+!$\T0Q!sz3LeSF@!#M`&iO2SFA!#M`&hO2SFB!#HR7>5!$W3$FCQ!$W3$=!}1$!#HL2!we>!#G|V!$cH$!$Qz+!sS@!$P[$!xQ+!xSH!uR%hQ?@!#GO$?AQ>gO!#YKBgQ!u}%?!$f%$O2eQFAQFBO6O=!wr1UQ?V!wr4D!wr-!$Md/!wr4^eSFE!wr'lO2SF!#gt'kO2SFGO6SFH!wu9?HO2SFI!wu$\!wu~!wu4!$C5+!wuAX!wu^d!wu&e!wuJ!u}$?\!wu,FQFG!wu5yQ?z!wu4J!wu-!$>R/!wu4peSFK!wu'oO2SFL!wu'nO2SFMO6SFN!wu:!xM$!$f+$n!wu~!wu5s!wuI|!wu]@9!#jw%:!wuJ!u}$@1!wu,LQFM!wu4@NQ@O!wu4P!v~,!$-s0!wu3E3eSFQ!wu'rO2SFR!wu'qO2SFSO6SFT!wu9@AO2SFUQ!$%U$!wu~!wu3!#|D+!#f&@Q!wu^]!wu&^!wuJ!u}$@U!wu,RQFS!wu5rQ@s!wu4V!wu-!#vo/!wu4EeSFW!wu'uO2SF!#a9'tO2SFYO6SFZ!wu:eO2SF[!wu$C!wu~!wu5l!wuIu!wu]A2!#_B%3!wuJ!u}$@y!wu,XQFY!wu4<fQ<i!wu4\!wu-!#fF/!wu4WeSF]!wu'xO2SF^!wu'wO2SF_O6SF`!wu9<aO2SFa!wu$U!wu~!wu4!#[z+!#Z[E!wuZM!wu&N!wuJ!u}$AE!wu,^QF_O6O=SFb!wx0=9Q!+wYJ}p+01@p+01N!+w_7Fc!w_&2|Q!#lA'=3!#lA+Fd!#lA-F!w^'AuQAw!+k<S!t[-+02:!&]c71UQA!+#/$SFf!#lx&C!~W$gQD4!%Kd0FhO6SFi!u:1!ys'=3O2SFjQ1UQFd!ys0SF!&|j+!&mzD!&lx'6y!&l-/Fl!sP4[!+zx2!&mS'6wO3!/7M%!sf+m!{B'O3O3SFn!#\0+!&N'$!+zu+=?f3!&M},FoO4SFp!#\UY!&J;\!+v0+Fq!&m9$!&J;\=B!+{\34O2SFr!v?%!&JQ-FsQ7|O7O7SFt!#^[+!%7Wl!#km%6Q74!tI%!-0<'!s^B~Q!-Zi-O7SF!&q@[!03k@Q3|Q3}QFr!t9-v!#o-_!#5]$!#_]-!-ob%wQ!-oE,76Q=BO!&SY'F!&L,I!sb$FwQ7>O3SFx!#6B1O8O8SFy!&L5Z!s+$!,<;6!#`}+TQ88Q1TQAf!+{'%Fz!~u&=T!%A',!&EO$F{!sW$;Q=WO2SF|!sP&DCQ=:!#7h%vQDBO!#pZ-!s+/!#aT1!s+$!&dY5f0!&Ij%!#5u=!#Uy&@p+01B!#5u%:SF}!#8z3j!#5~%!#5+$SF~eQFgQFhO6O=Q5AQE}QF7!#Yv&y!#]Z'!#[V2!s>+!#[V1!s>+!#[V1!s>,!#[V0!s>+!#[V1!s>,!#[V$:QEg!+Dy%!s>%!#=|F!z&@>zQ4U!%%4O?Q2HQ?@Q?@!#[6@F?QF@O8!s-%QFDQ!#T/7?!$mv$SG0!yK$\Q>s!#@S~!#@S%!#XQ$!#T/O!vA+!#@SL?A!#T/-?@!#@SE!u}%?!u}'!#T//!vf%JQ!#Rx7?!$]U$SG1!vf$n!vf~!vf5!#RxN!vfY!#Rx,!vfI!u}$@1!vf,!#Rx+!vf%PQ!#Qi7?!$Lg$SG!t=$E1!vf~!vf4!#QiO!vfZ!#Qi+!vfI!sT%U!vf,!#Qi+!vf%VQ!#PZ7?!$;T$SG3!vf$C!vf~!vf5!#PZN!vfY!#PZ,!vfI!u}$@y!vf,!#PZ+!vf%\Q!#OK7?!$&#$SG4!vf$U!vf~!vf4!#OKO!vfZ!#OK+!vfI!u}$AE!vf,!#OK'G5!vi'cQ!#LA7?8!#LA$G6Q!#LA$!vi/SG7!#LA>!#J{,!#JVD!#H4D!#FfD!#Eua!x/%!#EFI!#E8$!x/-O8O8SG8!#E8|FzQF{Q!#DZ+V!#DZ/UO!#DZaQ!#Cx4!xc%A|!xc&SG9!#Cx2~QF6!#Cx+!#z:&!#Cx2!s>+!#Cx1!s>+!#Cx1!s>,!#Cx0!s>+!#Cx%:QEj!+J|%!s>%!#C`c?OQ4U!%22O!#C`$dQ?d!#C`ADQFEO8!s-%!#?x<\!#?x%:!xQ$nQ?H!#4h~!#4h&X!#?xS!vA+!#4hMe!#?x/d!#4hF!$wh&!u}%!#?x/!vf%!#?x:\!#?x%;Q!#?x$!vf~!vf3!#?xO!vfZ!#?x,!vfH!u}$@U!vf,!#?x+!vf%!#?x:\!#?x%<!vf$C!vf~!vf5!#?xN!vfY!#?x-!vfH!u}$@y!vf,!#?x+!vf%!#?x:\!#?x%=!vf$U!vf~!vf4!#?xO!vfZ!#?x,!vfH!u}$AE!vf,!#?x+>!vi'!#?x:\!#?x%?Q!#?x$!vi/SG@!#?x~!#?x~!#?x7X!#?xS!x/-!#?x$A!#?x~!#?x0h!#?x/g!#?xv!xc$A|!xc&SGB!#?x1F0QF5!#?x,!$:r%!#?x3!s>'!#?x2!s>'!#?x2!s>+!#?x$:QEm!+M#%!s>%!#?`dsQ4U!%6cO?Q2HQ@9Q@9!#?`AJQFKO8!s-%!#;x;@1!#;x%CQ!#;x%l!#4P~!#4P&|!#;xTs!#4PS@:!#;x-@9!#4PF!u}$@U!u}&!#;x/!vf%!#;x9@1!#;x%DQ!#;x%!vf~!vf3!#;xO!vfX!#;x,!vfI!u}$@y!vf,!#;x+!vf%!#;x9@1!#;x%EQ!#;x%!vf~!vf2!#;xP!vfY!#;x+!vfI!u}$AE!vf,!#;x+F!vi'!#;x9@1!#;x%GQ!#;x%!vi-SGH!#;x~!#;x~!#;x7|!#;xTs!#;x1I!#;x~!#;x0z!#;x/y!#;xv!xc$A|!xc&SGJ!#;x21QF4!#;x+!$OR&!#;x2!s>+!#;x1!s>+!#;x%:QEp!+K&%!s>%!#;`c@HQ4U!%6oO!#;`$]Q@]!#;`APQFQO8!s-%!#7x<U!#7x%K!#7x%@A!#48~!#48%!#;3$!#7xO!vA+!#48M^!#7x/]!#48FK!#7x%!u}%!#7x/!vf%!#7x:U!#7x%!%,[$U!vf~!vf4!#7xO!vfZ!#7x,!vfHL!#7x%!vf+!#7x+M!vi'!#7x:U!#7x%N!#7x%!vi/SGO!#7x~!#7x~!#7x6!x/%!#7xO!x/-!#7x$P!#7x~!#7x/E=!#7x-E<!#7xvN!#7x%!xc%SGQ!#7x22QF3!#7x,!$`2%!#7x3!s>'!#7x%:QEs!+E,%!s>%!#7`dlQ4U!%2VO?Q2HQA2QA2!#7`AVQFWO8!s-%!#3x<y!#3x%R!#3x&e!#3x~!#3x&!$C3T!vA+!#3xLA3!#3x-A2!#3xFR!#3x&e!#3x3S!vi'!#3x:y!#3x%T!#3x&!vi-SGU!#3x~!#3x~!#3x7u!#3xTl!#3x1V!#3x~!#3x0O!#3x/N!#3xvT!#3x&!,8_$GW!#3x-!#3o'!$ld&!#3o&:QEv!+>3%!s>%!#3Wc<dQ4U!%%rO!#3W$MQAM!#3WA\QF]O8SGX!s1%!{o<AE!{o&Y!{o&<a!{o/Z!{o~!{o~!{o9!#4K$!{oP!wb+!{o'[!{o~!{o2`!{o0_!{owY!{o&!xc%SG\!{o-!'_t-!&zm%AQEzO2SG]e!+hh&!''-&IQ8mO2SG^!/q0$G_!sD3pO2SG`!/pw/Ga!sK3kO2Q1HQ1V!sF%b!sF2!&v2$4L!&v2$GcO2SGd!sW$!1CY$BcO2O1SGeO3SGf!sc89!26q%GgO2SGhQ1HQBdO1SGiO3SGj!sZ98!sZ&kO2SGl!t?$pO1SGmO3SGn!sZ81BQ14O1!s_&oO2SGpQ1H!'^1$GqO3SGr!s_8<5!sZ&sO2SGt!t;$!2;i'!1hi-!1hu1!s%~!s%62@O1!s$ySGuO1SGv!s6,wO1SGxO3SGy!vP85!2:X%G!zY${!vP1!vG$Gu!t-/|O1SG}O3SG~!x%;<:!x%'H0O2SH1!s{3!tn-H2O1SH3O3SH4!xy<1Q<9O1!s{+5O2SH6!zx-3JO2SH7O1SH8O3SH9!sp<2Q1\!sp-:O2SH;Q1HQ8CQH7!$Z5+O1SH<O3SH=!sq<]!sl+>O2SH?!{s$jO1SH@O3SH!~?32RO2SHBQ1HQ38O1SHCO3SHD!t&93!t&+EO2SHF!2P8%SHGO2SHHO2SHIO2SH!un$KO2SHLO2SHMO2SHNO2SHOO2SHPO2SHQO2SH!tJ$SO2SHTO2SHU!x$<9!tG+VO2SHW!#3V,HX!s\;27!s\+YO2SHZ!}a$FO1SH[O3SH\!v%3^O2SH]!t&/^!sI3!tM$_Q1HQ5XO1SH`O3SH!#5H22!t=$b!sL$YO1SHcO3SHd!sI0\O2SHe!t`$!'gP'HfO3SHgO2SHhO2SHiO2SHjO2SHkO2Q5AQG_QHTQ!1WQ%!%0d%8mO!+ZZ$?!1WT%N!%Ca%<p+02?QG^fAQ8!->_$OQ2PQ8mQ2QQ2NQ!2Ew'Go!s/'!15V&Gz!sJ'!0{|$NQ8k!s/&H!2EH&H!sA'Gc!s/'g!s/'!sS'!2Eu'!2EW'!2EA'H!17,&H5!s/':!s/'>Q3bQ2NO!'h&GSH!'5m&6SHm!vE$aQHS!vE3p!vE2!#:Q+!vL,>QG`fAQ8p!vL-pQ!t-/n!t-$bQHRg03L4SHo!z6,GQ2NeSHpO2SH!0&|&!'1'$A!'1'4Hrg03LRSHsQBlQHp!t/$1!}=$!1y$%ZQ1RQ5!%8-$HtO1SHufEQHpO1SHvQ44Q1=QHuO2SHw!1YO'HqQHuO3SHx!uu&Hu!uk1!{@&!ui%SHyQ!1]K0QHtQ1VQ4Tf}O8Q1@fJQ8kO2f0O6SHzi2y1ApB212y!u}$fQHQQ!ux%!#=H$6tQHrQ!uI%Gc!uI&GefEQGcO1SH{!u,&GeO2SH|O6QGf!tw&Ge!tw/Ge!tr'QH|!uR&Ge!s=$e!te%Gc!te'}!t`-jQHP!t`'h!t`4g!t`'ifEQGgO1SH~!t`'iO2SI0O6QGj!t`'i!t`0i!t`+I0!t`'i!s=$!t`'g!t`&I1!t`-nQHO!t`'l!t`4k!t`'mfEQGkO1SI2!t`'mO2SI3O6QGn!t`'m!t`0m!x6+I4QI!2`v&Gm!s@$!tc'!x+'I5!tc-rQHN!tc'p!tc4o!tc'qfEQGoO1SI6!tc'qO2SI7O6QGr!tc'q!tc0q!vE,7!t`'q!s=$!t`'o!t`'8!t`-yQHM!t`'t!t`4s!|+,B^O1SI9fEQGsO1SI:!th&I9O2SI;!{p+GtQI9O3SI<!tv&I9!tv0x!tv+!'7%,I9QGx!'7%%GwO!'7%0I9!'7%'GxO!'7%-!tA&!sd$!u^,s!u^'=!u^-~QHL!u^'{!u^4z!u^-`O1SI>fEQGzO1SI?!u^'>O2SI@!u^,{QI>O3SIA!u^'>!u^0}!u^8>QG}!u^'|!u^3>!u^,}!u^8>!s}$!u^'z!u^'B!u^,H4QHK!u^&H1!u^3H0!u^-hO1SICfEQH0O1SID!u^'CO2SIE!#50+1QICO3SIF!u^'C!u^/H3!u^8CQH!+F;&H2!u^3C!u^+H3!u^8C!s}$!u^&H0!u^'G!u^-9QHJ!u^'6!u^45!u^&H8fEQH5O1SIH!#7`&8O2SIIO6QH9!#7R&8!uH08!|X,I!u{'8!s=$!t`'5!t`'J!t`-=QHI!t`';!t`4:!t`'<fEQH:O1SIK!t`'<O2SILO6QH=!t`'<!t`0<!t`,L!t`'<!s=$!t`':!t`'M!t`-AQHH!t`'?!t`4>!t`'@fEQH>O1SIN!t`'@O2SIOO6QH!{D'H@!t`0@!t`,O!t`'@!s=$!t`'>!t`'P!t`-DQHG!t`'B!t`32R!t`'CfEQ2RO1SIQ!t`'!zT$RO6QHD!t`'!zF1C!t`,R!t`'C!s=$!t`&2R!t`'S!t`&!#@70HE!#@7/!2qC&!#@2'<QHFfAQHE!#@2+HE!#@2-IT!+6:8!#UJ%5AQHXQHk!uv'W!wX4V!}T,1VO1fEQHVO1SIU!u{&!#?+&2SIVO6QHX!u8'!s>%QHyQIV!ur&!s:'!#?`'eSIW!wa&V!v#'X!wa-\QHj!ti'Z!ti4Y!ti,7!tb$YfEQHYO1SIZ!#3?&YO2SI[!#3?+ZQIYO3SI\!#3?&Y!ww0[!#<4+]!#AD24NQ2FQ!1wS-2!%$R,7^!+N_1!#^v'!%\VE!#];>!0x+%!#]h&SI^!#^_'I^!%\KP?Q2Hf0f1O3Q7e!#\J4!0wg'fO!%Xu1!#5Z&Y!v@$SI_!|_'!v}$`f0!/5&%!w|%^QHi!w|']!|_4^!yg42^O1SIaQ!yW%^!yW6!y;&2^!y;'b!t=-aQHh!t='_!t=4!z~'H`fEQ2!y=$c!}v'`O2SIdO6QHa!}v'`!x}0`!}v,!#No&H`!s=$!}v'VO2SIe!uw2dQHgQ!#J',4vQ2NeSIfO2SIg!tq3If!v0-KQ!0X}%EQ1VQ7!0d6,!0Y,45!wD$hO1SIifEQIfO1SIj!{`'iO2SIk!{`+IgQIiO3SIl!{`'!#FP/Hc!ua+!{]2IhQ5YQ4TQ4P!y^$F!ya+!t|2f0!t{EmQ5YO3i2z1z!t<$zSIn!t#&1VQIn!#=5%5YO2Q2FfUO6Q4NfdO!0h$&!t[$O3e!#KV&2!s|$o!wF-!xw&e!xw4\!xw'ffEQ2\O1SIp!xw'!w_$qO6QHg!xw'f!v<0f!xw,q!xw'f!s=$!xw'\!zY'r!tW%!#6e/2DfI!'rY;eQ2NQ2dfCf1g03M\f1QHlQ2bQ46f0O5O2i2{2H!1ec${!s+$0SIsO8i2|3HBR!t=$|i2}4HBR!#K3$!#Ls$|!s2LW!s+$Qi2~4__rc!s4$~!t8$Wi304HinvpB0130!'EX$n211!xJ$1012!xS&!sT$Q!s+$S!sLCi312HR!sx$1!sxH2!sL'0!sL-123000i321epB2132i334Hsok!s4$3i343Hfb!s3$4i353Hv!s3%5i365Hpins!s5$6i374Hsc!vX$37i384Hsc0!s4$8!1YR9!1\i,!1\]$5iQ!1[H<!/[L$Yi392CZ!ul$9f0O1Q2nQ5PO1!t+$!1[UP\O3SIt!1[U,!s7$u!1[UeItQIuO7SIv!1[Um!0ee,!1SM%!0aT,!1RJ,!1Q:%!1RE-IwQ6pO3SIxO3SIyO3SIzQ!1NN1Iy!#to<QQ3YQ6z!s/'x!#=5+O!+dn9!/9O%!18N24Q7rO4O4SI{!+di%SI!&$RC!0vjWvQ2HQ<9O2SI}!1$12I~!#v=B!%>#WtQ3uQI}!#?H&J0!01`$J!+c]Z71!%?\$!#wo'@O!/B,d!xL5!#@^$3Q!0y]/SJ2Q1TQBGf5O2SJ!0<j$TQ87!00#$3FO2SJ4O2f7O!,%C05!'SI$J!,Jo$f5!,%C&!sI$!1D^$4!sz%6!1H<'A!&~:$!#wh$!s6%!1H1&J6!+nY$J7O2!|A@!#x%<!/PW/4MQ2Fp,!/Ki33fCf\f^!/Kh0Q7IeQ!1I72IxQ!1I2E!|Y'!w,,!/Tu-!|88:eO4f1!%Fv,J8!|$C!{/\J0!0>K$J9!sg+42!yrV!0v907f!yV-:!yF$;f4O2SJ;!s3%Q3UQ=Vf2!xZ%!0^a+f3O2SJ<!#}LM;f0!x:+!2K{,f3fC!%?/%7!x81OO:Q7WeQ7YeQ!1G`/Iw!1G`'!uC-!0>O4!%LO$!1\6$SJ=O3!#Ko:!1FWD!#5#97aO6SJ!+q4C!1Ef-!#4lr!1Ft+J?!0Db$!t9'!u&;cO6SJ!#4GR!yM-7d!yJ-AQ7eQJ;QJ!xwG!xq+!1Fk%fC!/[Y12nQ7gO1e!s/$hO1!0xW3Iw!1FS5!1CsE!$,h5!1Br4!#;N?5Q=?O4!~N$7sO4SJB!~I~Q7!x?$C!yoD!,AOu|O7Q7~O7SJD!#;LZ{Q=IO7SJE!sgZ4CQ=MO7SJ!1#b+!1?J+O!,3vy!yEB!#<b$4!#<b2GQ1TQAlf6O2SJHQJ!0nM&!+s5$5O2SJIf9O2SJJf:O2SJK!sW$hf<O2SJL!sd&>O2SJM!#Pk+Ao!1?/+Q!1?&E!#<EH!/K&E!%`?+!#<f:!%`E$3fC!1?L/@!}}08AeQ!1>u>8HQ8OQ!15m$8UQ8VQ!151,!wB3!14_,!#EOD!}&E!#Cb[8Y!#Cb08[!#CbwJ2Q!#CB$BG!#C0$UQ:o!&8%+5!&8%$:oO!1413!#B:R4I!#<~-!#B:2!xG&9!xG/O4O6Q8]eQ8^eQ8_eQ!10Q2Q!10L:IzO3O4SJNeQJNQ!10G$!106OIwQ!1/e/JO!1/e6JOO4SJPeQJPQ!1%%'95Q:AQ!0m5-!0lE:!0l4-!0k{-!0kj-!0kY-!0kH-!0c{K!#E9:!#Djf!#DK,!#7YQw!s@<!/aP;:\!%c|%!0cu\~!&D>0!0bk$O!/p^h!#7{@J:QJ;!0V6%Tf!,@2%f3!0c/$8O!#Fn&f:!#G#%!,Ox%Uf4!0c+6!}1C!/ZvA!0cD'!#AS$!0cJ06fF!0cN'!%p&/!0cNB!z#~!z#F!0d@u7wO7!#AP%Q!yJ,a!yJh!y8;!,1v1!#SF%f8O2SJRQ1UQ1VQJ6!y#af0!#<a-!#7006fFf]f_!#RD1!#F^C!0d#3I{!/mY34Q6{O4O4SJS!#<E~!#<EA!#3}<!0dh$|O7SJT!t'C!/lj[=I!0ct$JU!yh,k!#E?a!#E9W!#>6'1Tf7QJ4!y{'V!#44$=RO2SJW!/hc$1UQ1Kf4!0c\/JXQ3UQ8>!0cS<!#>^O!#4Y7!/~r,!#Z5;6fF!0cu+>!#4^1!0^=;!0O;%Q!0F7%!0A/&Q<2Q<`Q!00c1<yQ!00E0!#5@~!#5@f!#4],!00b$!#4]~!#4E+7!#4E|8fHf_fa!#4E]!#3{~!#3{+!#3@f!~y-!01e&!~y~!~y<JVQJWQJ!/sx'>!02%A!~M~!~M-8fH!02K+!~M3<~eQ=0eQ!00k6=4Q!00B6!#ZG@!#Ykf!#YLf!#XiD!#XJD!#X',!00F+O!,d{zJY!w+BJGQ!#Wf$JKQJLQJMQAq!ynD!ytC!,dzBJZ!#VsN!#3{%!00q'!#Vs/SJ[!yd8!ua62!,kW/!#a3-!00F$!#A\/6QB:!#A\$\f1Q=@O4SJ]!#a1~!#A$$^!sgZ7~!#@x;E!#_|%_O7SJ`!t-Z=M!,yN$Ja!sgZ!0-T9<O6SJbQ=KO7SJc!t&q=O6Q=NO7SJ!,{S+!0-H+!}%bt!}/Ai3:4__p!sp$3:!zZH!#bH$5!#bH2e!#KL%!,Va$SJff7O2SJgQ1Tf!1zs&1Kf4!,VO%5!#Qg$!,VL'SJh!#Dk$AiO2SJiQ1Tf>QAkO2SJjQ1Tf@QAmO2SJkQAr!~Wjt!~]ApB113:!&BC3!~c/!,y+=!#9p-!~o&BSJl!#9y1=\eQ=]eQ!0,$6=aQ=fQ!0$>-=pQ!/~m4=tQ=!-P\&!/vX$Q>HQ>;!-9pd!#F60!${n1!#45%!13w6:e!#4@$m!#46B!/hz-!#9|9>!#4XZ?!1r50>fO8O8SJn!#z0a>i!#Ly,UQ7Cf4!#Yo&!'+>$3!$0k'!zJ,SJo!zS@!#t#+!/hs'fEfUO7SJ!-Bb-!-:nz>oeQ>peQ!/e56>tQ>xQ!/`K-!/_#7?3Q!/ZM'!/Z#%!/W4i!zC@!yyE!/Uw,!xjd?BQ!x7CQ!ww~!ww,?DeQ?EeQ!/SO6?IQ?MQ!/Ne-!/MA7?WQ!/Hg'!/HA%!/ENi!wwcc!wwnf!ww~!wwPheQ?ieQ!/Ai6?mQ?qQ!/=#-!/;[7?{Q!/7%'!/6[%!/3hi!wwb!/2S,!wwd@;!ww~!wwO@=eQ@>eQ!/0'6@BQ@FQ!/'A-!/%u7@PQ!-}C'!-|u%!-z&i!wwc\!wwn_!ww~!wwPaeQ@beQ!-vE6@fQ@jQ!-q[-!-p77@tQ!-k]'!-k7%!-hDi!wwb!-g/,!wwdA4!ww~!wwOA6eQA7eQ!-d_6A:QA>Q!-a4-!-_h:!-]''!-\]%!-Yji!wwcL!wwnO!ww~!wwPPeQAQeQ!-V@6ATQ!-UP3!#PL8!-S8'!s/&!-SJ'_Q!-S@3!#Wof!#WPD!$9[v~O7QJ_!$#_D!-R^D!-R?[=M!-R?0!-Q8-!#VR{!xjAJeQJg!$9:+JIf!3f1,Kf5Q!-,8'SJqf;!$Ne,AjQ37f!3e2$!$O,$8!#V@%!#{A%!--5%Uf9!1vh&1Tf?!t#&7!#t8-Q1TQ!-,o$BI!--G1!$45+8!-0-'9!#WE&r!-%j$!$Ox&JrQ1!0[z+!#W7I!#WCgf!-Q1+!#W1M!-Q;5B!#3;,!-Q;,!-Oo7!#cDZ!}y~!}y-!#aeD!#aFD!#`dD!#`,,!-P%+!#`,~2bpB013:SJs!w>H!|n&hQJiQJjQJk!zj&Ap!$WY%t!#qEH!z_b!s+$!#^|%SJuQ!#^30Q!-N'$!-MU%!-IFFB5QB6QB7Q!-H:Q!#9w9!-hR960O2Q!-Gv+!sJ91O2!-Hl,!$bR<B;!0u$6!s607!-HV%7O2!$#K%!|7B!-FDD!#^k_~!#:LD!-Fo~!-Fo8B@!-D[$!sE;AQ=M!$=7]4CQJb!sd-!-C&-!~7ci3;4__x!sL$3;!~E<!zkDBD!#k8%7!#k80!#k5+8!-BS%3!s4'!s0&!/e2%!$8''9O2f=!#<_-9!#kR%8!#kR+>!#;W&Jff@!#;a,!t/+Kf9Q!-f0+!#<-,f8!sJ&f9Q1Kf8!-BhR!#4%S3;!#4/:!-C$-!#e,$!-C-B!-B|'GfW!-C$4C!#4n,!#H+du!s+$!-Bj>BKeQBLeQ!-@vBQ!-?+$Q!-?#+!,ye%2!->I3!->9%JvQ!-=lSQBXQ!-=_9!-=R4!-=J'!-=B'!-=:'!-=&'!-<h'!-<`/[O1Q!-7^9JwQ!-4x$BpQBrQ!,~G$BxO9SJxQJOQ44Q!,}+3!s@$O4SJyO!,}+%Q!,}#1!v&%!,|\/Jy!,|\$Q!,xr<QC8QC9QC:QJxO1SJz!,xO7QC<QC=QJz!|-$2cO3SJ{Q!,ws3!,nJ09QJx!,_\+!,wS6QCC!tE&|O2!,Z$%!,wI%QCF!sA&}!,wDICHQ!u40J{Q!,vlC!to/!,vQ7!tg-!,vQ&!t_:!$zn8!,v$-!,ut?[Q1pO7SJ~Q!,uHHCQ!ud5!,tyB!ud/!,ty7!ud-Q!ud;!tN'SQJz!,t`,J{Q!,tIC!tN/!,t-7!tN-S!tN9!w+:!,s],!,sQ$J~Q!,r}BC[QJz!,rd,J{Q!,rP@C]!u80!,r77!u8-]!u8;!t<+!,qr?C_!t<0!,q>7!t<-_!t<7!vL:!,pm,!,pa$J~Q!,p8BJ{Q!,oy@Cf!t~0!,o`7!t~-f!t~9!sz2g!sz0!,o+7!sz-g!sz5!ux:!,n[,!,nO$J~Q!,m~KCm!td0!,me4Cn!td/n!td6!,d5%xQCyQCzQ!,[P+C|QDEQDFQDWQDXQDiQDjQD{QD|QE>QE?QEPQEQQEaQEbQEdQ!'qO%!'m_-QE|QF8!%~9+!'kB2!'I20JYQ!$7|PVff!'I<5!$8&0K0Q!%}4'!'Hq'JsQJu!$,TZVff!'H{8!#UK0Ff!%xC'SK1!tS-k!$KF;!#M\1Fm!s/'l!#L~-SK2!#M%1J\f1QFoO4SK3!#Uj~!#Uj&!#K/PFq!#Lp$!sE;sQ=IO7O7SK4!tG+Fy!#UUw!#U7C1TQJJ!s+$q!#]3%K5!#^f+!3Ql+!1%c$K6QAn!%-l-QJ5!,U,$K7!#]Y$Ap!#]l$JtQK!%-SB!#HnM!$N+4!#H_,!'A{A!z~0!'B#&>SK!2F#/Q!'AlQ!''g'K0Q!{S/!''@0!w@9!{5-!z}~!z}-!y~-G8!y~~!y~>K5Q!yS9@O2SK9!yS59!yS{Q!xg2!'&[Q!&pV'!xg3@!xg~!xggA!xg~!xgV1lO2SK:!xg5:!xg~!xg1!&oJP!&aE'!xg3H!xg~!xggI!~P~!~PWGO2SK;!xg5;!xg~!xg1!&`9P!&V4'!xg3O!xg~!xggP!xg~!xgWKO2SK<!xg5<!xg~!xg1!&U$P!&N{'!xg3U!xg~!xggV!xg~!xgV9RO2SK=!xg5=!xg~!xg1!&MoG!&Kj'!x^3Z!x^~!x^g[!#=q~!#=qUmO2SK>!x^5>!x^~!x^1!&J^;!&JQ%!&=O$!&<w$!&<D$!&<#-!&;u%[O1SK?O3SK@!sB-bQGmO3SKAQHgO2SKBO2SKCO2SKDO2SKE!&;>-!&8'-!&7/,!%gf&q!%gf/Jw!&6S+HuQHvQHwO6QHxQHz!uN$!&4qBJw!&4q-QH{Q!&4_&!&3xIJw!&3x-QH~Q!&3f&!&3#IJw!&3#-QI2Q!&2m&!&2'IJw!&2'-QI6Q!&1q&!&12IJw!&12+I9QI:QI;O6QI<Q!&/;IJw!&/;+I>QI?QI@O6QIAQ!&,DIJw!&,D+ICQIDQIEO6QIFQ!&'MIJw!&'M-QIHQ!&';&!&&TIJw!&&T-QIKQ!&&B&!&%[IJw!&%[-QINQ!&%I&!&$bIJw!&$b-QIQQ!&$P&!&#i'!%~rGKE!t-'W!to4!%~r1QIU!%x&%XQ!%}u1KD!sl'Z!sl4!%}u&IYQIZQI[O6Q!%}M-!%}7B!#5u,!$'j&J=!%}:\!%fJWw!3^62!#90AI!#^,[y!%XC0I^!#9nQ!$D{,!%Ws'!%e6%f4O3!#8\E!%W|/Wfffg!%W|0O8QI_eQ!%~l5KC!xs']!zi4!%~l1Q!%~e,!%~C-K@QKB!sl'_!sl4!zO'K?Q!%~<'K?O2SKFO6QK@!yl&K!&,|$!%xC%K?!%xC'KF!#9Y%K?!s=$eQ!%~22KA!%~2+!%}y1Jw!%}y+IiQIjQIkO6Q!%|w-I4!%|d51p!%|d8ImQ1p!ti&zg03NmQ2!3_o$!5$]%KGQ45!x;&!#;c$!sF$!%vC$Q45O3Q3U!-sP%KH!x=%Q>@!sO,!-x>%!-Pr'SKIQKH!sF,3!52]'!sF%g03OI!t,%!-x&8!tz$d!s+$e!tg&KI!yL$d!s+$ef!%hO$!36wbJ@!|NC!3Y~-1!|0J!32?'!&/f$!$0n448!v/$BE!|/:!|%+fXfh!+q/0!&08%QO!4vy$OQ45QKGO3g03Oi!s6&2O!%Xa+8D!&%S$!xp+<!&%i%1pO2QKG!zT+Q!&%o31p!&%o$!&%eDJw!&%e-QIpQ!&%S&!&$lN!#}Q$eQIs!3,O%!&#wL!&$'5!s+$!&#{%p!&#smp!&#mgpB21!1Y9$!1Y-$!/Mq$!/Mf$3!w2$3!yz$!&#9LIv!&#9Dp!&#3'n10212<1!}2$2111321!|f$2!&rS%!%MI$!4gj?56!4r`7[f!5F}A]f1O!5F}Ie!tT$Yi3<3U2!vM%<i3=3U2!&&]$=i3>3U2!vm%>i3?3U1!|7$3?i3@3U1!y_$3@i3A2U!s?%Ai3B2U!s>%Bi3C4HT2'!s4$Ci3D3HT!t5%Di3E3P!s@&Ei3F2E!t4%Fi3G2V!s2%Gi3H2R!s2%Hi3I3_!5%v$3Ii3J3_!5%p$3J!xu+0!yC9i3K3Hmf!sS$K!yJ7!sS1L3HF!sS%L!sSEM2_H!sR$M!sR?2!sR$N6USTRM!v:%Ni3O!s6%!w1%Oi3P5UWIN!s5%Pi3Q4UPB!s4%Qi3R3US!s3%Ri3S3US!sm%Si3T4Htt!vg%Ti3U3HfP!t`$Ui3V3HfS!s3$V!vCC!vi2!}T?M!v5EW4Hsp'!sT$W!sT=i3X4Hcf!u2%Xi3Y3BLc!s3$Yi3Z3TDl!s3$Z!xb'[2M!uQ%[!tPE\2M!up%\!uJH!upl]3HTL!sS$]!sSE^3Har!sS$^!sSE_3Hsc!sS$_!#5u<i3`1a!vT$`!u$%i3a2HD!s2$a!t2Eb4HPB!w~%b!sTEc3HS!sS%c!xS?d3HL!xR%di3e2P!}z%ei3f2P2!s2$fi3g3P!56l$3gi3h3P!56l$3hi3i3P!56h$3ii3j4regs!s4$jo").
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
  intros regs m Y n pl c k mx mn HB HSH Hn Hc Hk Hmx Hmn HdlY Hcase. open_br HB. shd HSH. skd HSK.
  pose proof (HdlY (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (tree_dl Y t) (n + 1) = Len Y t (n + 1)) by (unfold Len; apply pb_small; exact Vnl).
  destruct (Z_le_gt_dec mx (k + 1)) as [C1|C1].
  - runs_open 40%nat [false; false; false; true] [RVal (EApp1 0 (EAdd (EVar 45) (ELit 1)))] (SHP [])
         ltac:(PV n c 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold SU. split; [skregs HR Hfr | regs_of HR Hfr].
  - runs_open 40%nat [false; false; false; false; false] [RVal (EApp1 0 (EAdd (EVar 45) (ELit 1)))] (SHP [])
         ltac:(PV n c 0 k 0 mx mn) Y. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [| fr_weak Hfr]. unfold SU. split; [skregs HR Hfr | regs_of HR Hfr].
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
  intros m1. induction f as [|f IH]; intros n Hn0 Hf regs m Y pl c k mx mn HSI HSH Hn HB Ec HdlY Hl15Y HtyY; [exfalso; lia|].
  pose proof (BND_facts _ _ _ _ _ HB) as (Bmx & Bmn & Bc0 & Bc1 & Bc2). pose proof HB as (Bpl & Bc & Bk & Bcn).
  pose proof (HdlY (n + 1) ltac:(lia)) as R1.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite scan_loop_S'. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  set (nl := Len Y t (n + 1)) in *.
  assert (Rnl : 0 <= nl < 65536) by (unfold nl, Len; exact R1).
  pose proof HSI as [HBm HAGm].
  assert (IHn : forall R' m' Y' pl' c' k' mx' mn',
            SI m1 m' Y' -> SH R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc -> BND pl' c' k' mx' mn' -> c' = Len Y' t (n + 1) ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl Y' t) i < 65536) ->
            (forall i, 0 <= i <= mc -> 0 <= Len Y' t i <= 15) ->
            (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y') i < 65536) ->
            exists R m'', msteps s6u_segs (mkst R' ((waddr! (AddrU.f_scan_tree + 0xc0)) : word) m' s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0x1d8)) : word) m'' s6u_rom)
              /\ SI m1 m'' (scan_tree_loop (Z.to_nat (mc + 1 - (n + 1))) Y' t mc (n + 1) pl' c' k' mx' mn')
              /\ SK R /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr R' r)).
  { intros. apply (IH (n + 1)); try assumption; lia. }
  (* [comment removed for export] *)
  assert (LATCH : forall R' m' Y' pl' k' mx' mn',
            SI m1 m' Y' -> SJ R' n pl' nl k' mx' mn' -> getr R' 19 = zw pl -> (n + 1 <= mc -> BND pl' nl k' mx' mn') ->
            0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 -> (pl' = -1 \/ 0 <= pl' <= 15) -> nl = Len Y' t (n + 1) ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl Y' t) i < 65536) ->
            (forall i, 0 <= i <= mc -> 0 <= Len Y' t i <= 15) ->
            (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc Y') i < 65536) ->
            exists R m'', msteps s6u_segs (mkst R' ((waddr! (AddrU.f_scan_tree + 0xb4)) : word) m' s6u_rom) (mkst R ((waddr! (AddrU.f_scan_tree + 0x1d8)) : word) m'' s6u_rom)
              /\ SI m1 m'' (scan_tree_loop (Z.to_nat (mc + 1 - (n + 1))) Y' t mc (n + 1) pl' nl k' mx' mn')
              /\ SK R /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr R' r)).
  { intros R' m' Y' pl' k' mx' mn' HSI' HSJ' Q19 HB' Hk' Hmx' Hmn' Hpl' Enl' Hdl' Hl15' Hty'. pose proof HSI' as [HB2 _].
    destruct (sc_latch R' m' Y' n pl pl' nl k' mx' mn' HB2 HSJ' Q19 ltac:(lia) Rnl Hk' Hmx' Hmn' Hpl') as (Rl & Hmsl & HSHl & Hfrl).
    unfold SNEXT in Hmsl. destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
    - rewrite scan_loop_out by lia. exists Rl, m'. split; [exact Hmsl|]. split; [exact HSI'|].
      split; [exact (proj1 HSHl) | exact Hfrl].
    - destruct (IHn Rl m' Y' pl' nl k' mx' mn' HSI' HSHl ltac:(lia) (HB' ltac:(lia)) Enl' Hdl' Hl15' Hty') as (Rb & mb & Hmsb & HSIb & HSKb & Hfrb).
      exists Rb, mb. split; [eapply msteps_trans; [exact Hmsl | exact Hmsb]|]. split; [exact HSIb|]. split; [exact HSKb | frc2 Hfrb Hfrl]. }
  pose proof HSH as (_ & _ & _ & _ & _ & _ & P19).
  destruct (Sumbool.sumbool_of_bool ((k + 1 <? mx) && (c =? nl))) as [CC|CC]; rewrite CC.
  - (* [comment removed for export] *)
    apply andb_prop in CC. destruct CC as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    destruct (sc_head_cont regs m Y n pl c k mx mn HBm HSH ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) HdlY C1 C2)
      as (Ra & Hmsa & HSJa & Q19a & Hfra).
    destruct (LATCH Ra m Y pl (k + 1) mx mn HSI HSJa Q19a
                ltac:(intros Hle; unfold BND; rewrite <- C2; repeat split; try lia; exact Bcn) ltac:(lia) ltac:(lia) ltac:(lia) Bpl eq_refl HdlY Hl15Y HtyY)
      as (Rb & mb & Hmsb & HSIb & HSKb & Hfrb).
    exists Rb, mb. split; [eapply msteps_trans; [exact Hmsa | exact Hmsb]|]. split; [exact HSIb|]. split; [exact HSKb | frc2 Hfrb Hfra].
  - (* [comment removed for export] *)
    assert (Hcase : mx <= k + 1 \/ c <> nl).
    { apply Bool.andb_false_iff in CC. destruct CC as [C1|C1]; [apply Z.ltb_ge in C1; lia | apply Z.eqb_neq in C1; lia]. }
    destruct (sc_head_emit regs m Y n pl c k mx mn HBm HSH ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) HdlY Hcase)
      as (Rd & Hmsd & HSU & Hfrd).
    destruct (sc_upd_run Rd m1 m Y n pl c nl k mx mn HSI HSU ltac:(lia) Bc Rnl Bk ltac:(lia) ltac:(lia) Bpl HtyY)
      as (Ru & mu & Hmsu & HSIu & HSGu & Hfru).
    set (Y' := sc_upd Y mn c pl (k + 1)) in *.
    assert (HTL : arr_len (ds_bl_tree_fc Y) = 39).
    { destruct HBm as (_ & _ & HL & _). unfold tree_lens in HL. tauto. }
    pose proof (sc_upd_typed Y mn c pl (k + 1) HtyY HTL) as [Hty' HTL']. fold Y' in Hty', HTL'.
    assert (Hdl' : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl Y' t) i < 65536) by (intros i Hi; subst Y'; rewrite sc_upd_tree_dl; apply HdlY; exact Hi).
    assert (Hl15x : forall i, 0 <= i <= mc -> 0 <= Len Y' t i <= 15) by (intros i Hi; subst Y'; rewrite sc_upd_Len; apply Hl15Y; exact Hi).
    assert (Enl' : nl = Len Y' t (n + 1)) by (subst Y'; rewrite sc_upd_Len; reflexivity).
    pose proof HSIu as [HBu _].
    rewrite cnts_tree_counts. unfold cnts in *; unfold STGT in *.
    destruct (Z.eqb_spec nl 0) as [E1|E1].
    + (* [comment removed for export] *)
      rewrite E1 in HSGu, LATCH, Enl' |- *.
      destruct (sc_cz Ru mu Y' n pl c HBu HSGu ltac:(lia) Bc) as (Rt & Hmst & HSJt & Q19t & Hfrt).
      destruct (LATCH Rt mu Y' c 0 138 3 HSIu HSJt Q19t ltac:(intros Hle; unfold BND, cnts; cbn; repeat split; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HSIb & HSKb & Hfrb).
      exists Rb, mb. split.
      { eapply msteps_trans; [exact Hmsd|]. eapply msteps_trans; [exact Hmsu|]. eapply msteps_trans; [exact Hmst | exact Hmsb]. }
      split; [exact HSIb|]. split; [exact HSKb|]. intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
    + destruct (sc_cnz Ru mu Y' n pl c nl HBu HSGu ltac:(lia) Bc ltac:(lia)) as (Rt & Hmst & HSJt & Q19t & Hfrt).
      unfold cntsnz in HSJt. rewrite (Z.eqb_sym c nl) in HSJt.
      destruct (Z.eqb_spec nl c) as [E2|E2]; cbn [fst snd] in HSJt.
      * destruct (LATCH Rt mu Y' c 0 6 3 HSIu HSJt Q19t
                    ltac:(intros Hle; pose proof (Hl15Y (n + 1) ltac:(lia)) as L15; unfold BND, cnts; replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                          rewrite E2, Z.eqb_refl; repeat split; lia)
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HSIb & HSKb & Hfrb).
        exists Rb, mb. split.
        { eapply msteps_trans; [exact Hmsd|]. eapply msteps_trans; [exact Hmsu|]. eapply msteps_trans; [exact Hmst | exact Hmsb]. }
        split; [exact HSIb|]. split; [exact HSKb|]. intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
      * (*     (        ): LATCH's BND premise first, one sentence per step; its range premises over Bc only *)
        assert (R30B : n + 1 <= mc -> BND c nl 0 7 4).
        { intros Hle. pose proof (Hl15Y (n + 1) ltac:(lia)) as L15.
          unfold BND, cnts.
          replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          replace (nl =? c) with false by (symmetry; apply Z.eqb_neq; lia).
          repeat split; lia. }
        destruct (LATCH Rt mu Y' c 0 7 4 HSIu HSJt Q19t R30B
                    ltac:(first [ (clear - Bc; lia) | lia ]) ltac:(first [ (clear - Bc; lia) | lia ]) ltac:(first [ (clear - Bc; lia) | lia ]) ltac:(first [ (clear - Bc; lia) | lia ])
                    Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HSIb & HSKb & Hfrb).
        exists Rb, mb. split.
        { eapply msteps_trans; [exact Hmsd|]. eapply msteps_trans; [exact Hmsu|]. eapply msteps_trans; [exact Hmst | exact Hmsb]. }
        split; [exact HSIb|]. split; [exact HSKb|]. intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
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
