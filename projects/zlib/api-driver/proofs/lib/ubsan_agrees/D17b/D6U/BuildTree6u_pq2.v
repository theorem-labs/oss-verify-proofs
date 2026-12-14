                                                  
(* [comment removed for export] *)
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_pq.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_pq2 () := KReplay.lz_vm "#$lyC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!v?=Z!t;Y4D17b3D6U>BuildTree6u_pq2DI!suo3PQF!tmpQX!wC25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yz>Z!y0?1Z01!s~>t!xXg9TreeModel5tsize!uY82eq00C8!t<VPropExec4getrK!{ED!|Z-!tM-4True01C!se@4BvWf!trW5Hoare6ret_ok!yG`=!yG/12CI!wgg!zD,!wl$6bt_upd!{?pPQ!#3:m7arr_len!y_:x00I!wkV6CatSim6msteps!#3~a6Segs6u8s6u_segs!{@amkst!t]g7s6u_rom!wRssetC9!syU2E1:SymEx2Expr2zw!#48;3sub!#:5;4bool00!tPZ9!tP%Tac6reg_in!{^o5CLOBQK!u0A2!u0Z7BitsLib2BR!u&`:TreesRod6uAtrees_rod_clear6u!tjZ6MemRel9!s7$_out!#5LnGB!tda6mapped!w=b3BRH!zo=ad!t-[8DSLayout8dsl_SIZE!t4=pow!t4c=p_pending_buf!#6Q8or!|m\!w9&;sub_franges!w>b6BR!yg$!unb;dsl_scalars!src:dsl_arrays!#Agp9tree_len!tqd9dsl!xW$AC!#E87notK!#InB!#4WZ<!}u+Lib9BRT_cells!yha5!sj%!w5p4toff!u}<3nat!#Gr-!sE71!#<Irg!#<I[!vF&4cell!x#g7dsc_off!srg8BRT_descI!vMf<DeflateState7!|@$id!#Q[h!y1,:toff_tsize!#75<mu!w0[8!#<r&3SDA!#=dj3R6uK!w#|!#M_82eq01!tC}2!t%}3!#5o78eq_ind_r!xGc;sdesc_!#4d[!xO79trod_ok!#C,[!z5-TP!sjdEXPC!wes=sd_extra_base!t,t8sd_elems!u/xmax_length!#3:;6modulo!#GEm9toff_mod4!s{n;!vC$_range!s}otsize!wH]!s};!#:I%_val!vxoSDA!uyt9STP!s{&!}6b@!#LE$_rod_apart!z3<>pow_pos_nonnegI!#^P<!#bS<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&!#Ro<list01I!sw5:ZM!s1';!tX%!v@$!#h|=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#HH<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#Z}A1!sxA=!sx0C!zN<4find!vDE!vgF7!#3ob5tr_lo!slghi!slc8tr_sdesc!unE4!#BUeApi6u:call_fram!#q-@3!#me@;bv_unsigned!#gF_9u64!#99$!t],5Lists7ListDef6Forall02I!#PZY!#dS$8sidecond!#[U\!so'c_deno!#R:Z!#f3+3mkEC!#TA;app!#9bA2!tPd6NoVa!#IJa!#yN2pqF!v8eF0'K!x]j3!soa6region01!smZ!#m<,4e!#8Z$!soj3!sok9!w1k5!sok6K!#9n?!#A|/2!#=<C5Psatz!s{8!sO8!sxL5!sOK7!uFN!#>J6!#C^+3!sD@!#?-F6!#9dD5!#G`;7add_0!#VP[!#v1-!#o'[!#aS%<cell_read_at!#C0H!$+]<6of_na!#K<<9mod_small!t8I5!#;[_3rdn!#iHC1!$7-:?!s<26BvBase=bytes_le_to_Z!u`<4land!#7gc9symex_ret!#=mB1!#<|`9scs!#<}i=!t`%_of_rev!#aX73and!#8Xl1!u%d7pins_ok!#N=<prod00I!u$j0K!t7A1!#@]+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#i9<;le_preorder!v/<:comparison!uD>!sL/2!#5Bevv!xYd8vb_goals!uQ<3nat!#mQh;LmatchModel8pb!#[%_7TreeMem8hv!#\n\!to@w!toa!wn-3vf!}Je8f!wo&!~<erg!sp$!#Lg`!#F?&!#Lea7flat_ok!#Kw<s!#9-[!tx'sok!t0@fst!#;;J>Riscv!sE+8store_ok!w[d>!#:x$!sv+!#>M4;Zify!#5D+w_iff_rev!#c12Peano2le!#_C7!sk/5mkrel!#5N24Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!sOB6eq!su%!#;o58!uj%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vfEapp!#D2<to_na!#?-d8!}m&!~_e;!z&&oun!$Eio4stCq!tld6NoDirs!#OZ`9sym_state01!#5>asentry00K!smh!t\b!uN-!#6wa3run!y`e!uK$!t_%!#6^;6!#x>$!$W9=N00!#aN@5bv_eq!#9`aregs!#7Q\!x6+_reg!#<sechange!#M%d7sr_pi!$:l[!uM&5sr_i!#<Vbinv!v~d4s_pc!sia9mem!#Nz_!v2+_log!#SxV7CatExec6wbytes!#SXRZ_to_le_!sc&!#;N56!$0Q$!uVZ!#N>-zw_u!$3|9x!$<iX!#8l:8DI_writ!#}kcF!$Mh1_!w+&!wo^D!#4Q$_!w@1!yTZ!#\6$@!s7$_out!tn'!sua!$Id,_here!#a1M!$7,<tra!#3@b6s!$B0^!#4v+:!$V%$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variable (t : tree_id).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation SP := (sp - 208).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation SDA := (SDA R6u).
Local Abbreviation STP := (STP R6u).
Local Abbreviation EXP := (EXP R6u).
(* [comment removed for export] *)
Local Abbreviation NT := (2 ^ 64 - 1 - (S + toff t)).
Local Abbreviation NHP := (2 ^ 64 - 1 - (S + 3008)).
Local Abbreviation NDP := (2 ^ 64 - 1 - (S + 5308)).

Hypothesis HH : BTH F mem0 mem S p PBL ds ra sp.

Let Hret : ret_ok ra := bth_ret _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := bth_L _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bth_FS _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bth_al _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 272 := bth_fr _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := bth_br _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := bth_rod _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 272 <= sp <= 2 ^ 63 := proj1 Hcf.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation GB := (BuildTree6u_1.GB S sp).
Local Abbreviation CI := (BuildTree6u_1.CI F mem0 S p PBL sp).
Local Abbreviation FRM := (BuildTree6u_1.FRM sp).
Local Abbreviation LOC := (BuildTree6u_1.LOC S sp t).
Local Abbreviation stree_dl := (BuildTree6u_1.stree_dl t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation L1REGS := (BuildTree6u_1.L1REGS S sp t).
Local Abbreviation X0 := (BuildTree6u_1.X0 ds t).
Local Abbreviation L1 := (BuildTree6u_1.L1 t).
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation dsc_off_val := (BuildTree6u_1.dsc_off_val t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).
Local Abbreviation SDA_range := (BuildTree6u_1.SDA_range t).
Local Abbreviation STP_range := (BuildTree6u_1.STP_range t).
Local Abbreviation EXP_range := (BuildTree6u_1.EXP_range t).
Local Abbreviation LOC_keep := (BuildTree6u_1.LOC_keep F mem0 mem S p PBL ds ra sp t HH).


Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [BuildTree6u_1.stF].

(* [comment removed for export] *)
Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.

(* [comment removed for export] *)
Local Ltac zc :=
  change (2 ^ 3) with 8 in *;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close ].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; vfix; symex_read_auto
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | nf; vfix; zc
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ].

(* [comment removed for export] *)
Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals ((BuildTree6u_1.stF t) FC DL HP DP BC) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
Local Ltac open_ci_gen thin HC :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  let Cdyn := fresh "Cdyn" in let Csd := fresh "Csd" in
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd);
  replace (match t with TL => AddrU.d_static_l_desc | TD => AddrU.d_static_d_desc | TB => AddrU.d_static_bl_desc end) with (SDA t) in Csd by (destruct t; reflexivity);
  let Cst := fresh "Cst" in let Cex := fresh "Cex" in let Cbase := fresh "Cbase" in let Celems := fresh "Celems" in let Cml := fresh "Cml" in
  destruct (sdesc_cells R6u _ _ trod_ok6u HRC t) as (Cst & Cex & Cbase & Celems & Cml);
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hdo := fresh "Hdo" in let Hdo8 := fresh "Hdo8" in pose proof dsc_off_val as Hdo; destruct Hdo as [Hdo Hdo8];
  let Hsda := fresh "Hsda" in let Hsda8 := fresh "Hsda8" in pose proof SDA_range as Hsda; destruct Hsda as [Hsda Hsda8];
  let Hstp := fresh "Hstp" in pose proof STP_range as Hstp;
  let RODS := fresh "RODS" in
  pose proof (mapped_rod_apart R6u _ _ S 5968 trod_ok6u HRC MS ltac:(lia) ltac:(lia)) as RODS;
  let RODF := fresh "RODF" in
  pose proof (mapped_rod_apart R6u _ _ (SP - 64) 272 trod_ok6u HRC MF ltac:(lia) ltac:(lia)) as RODF;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODF;
  (* [comment removed for export] *)
  lazymatch thin with
  | true => clear RODS RODF HD Cst Cex Cbase Celems Cml Cdyn Csd Hsda Hsda8; try clear HPB'
  | false => idtac
  end.
Local Ltac open_ci HC := open_ci_gen false HC.
Local Ltac open_ciT HC := open_ci_gen true HC.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold BuildTree6u_1.GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac rod_tower HRC MS MP MF :=
  apply (trees_rod_clear_wr R6u _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf; vfix;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; assumption
                  | apply zw_not; lia
                  | rewrite zw_not by lia; f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true =>
                      apply bv_eq; vm_compute; reflexivity end end end
                  | idtac ] end ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac ci_tower HB HRC HAG MS MP MF HFf M ks :=
  br_fwdT HB M ks ltac:(oth HFf);
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
             | split; [ rod_tower HRC MS MP MF
                      | split; [ ag_tower HAG
                               | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                 repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
  end.

(* [comment removed for export] *)
Local Ltac blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ ci_tower HB HRC HAG MS MP MF HFf M ks | tregs ]
  end.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6u_1.stF] in T in symex_recast H T'.


(* [comment removed for export] *)
Section Pq.
Variables (FC DL : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis Hhl : 1 <= HL <= 572.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Local Abbreviation pqF := BuildTree6u_pq.pqF.
Local Abbreviation smal := (BuildTree6u_pq.smal FC DP).
Local Abbreviation sel := (BuildTree6u_pq.sel FC HL DP).
Local Abbreviation PQ := (BuildTree6u_pq.PQ t HL).
Local Abbreviation PQF := (BuildTree6u_pq.PQF sp).
Local Abbreviation DI := (BuildTree6u_pq.DI F mem0 S p PBL ds sp t FC DL HL HM DP BC OL SL MC).
Local Abbreviation QB := (BuildTree6u_pq.QB S sp t).
Local Abbreviation QH := (BuildTree6u_pq.QH S sp t).
Local Abbreviation QM := (BuildTree6u_pq.QM S sp t).
Local Abbreviation QX := (BuildTree6u_pq.QX S sp).
Local Abbreviation CLOBQ := BuildTree6u_pq.CLOBQ.
Local Abbreviation sel_range := (BuildTree6u_pq.sel_range S FC HL DP).
Local Abbreviation smaller_W := (BuildTree6u_pq.smaller_W ds t FC DL HL HM DP BC OL SL MC).
Local Abbreviation DI_write := (BuildTree6u_pq.DI_write F mem0 mem S p PBL ds ra sp t HH FC DL HL HM DP BC OL SL MC Hhl).
Local Abbreviation PQF_write := (BuildTree6u_pq.PQF_write F mem0 mem S p PBL ds ra sp HH).
Local Abbreviation q_pro := (BuildTree6u_pq.q_pro F mem0 mem S p PBL ds ra sp t HH FC DL HL HM DP BC OL SL MC RFC RDP Hhl LFC LDP).
Local Abbreviation q_h := (BuildTree6u_pq.q_h F mem0 mem S p PBL ds ra sp t HH FC DL HL HM DP BC OL SL MC RFC RDP Hhl LFC LDP).
Local Abbreviation q_m := (BuildTree6u_pq.q_m F mem0 mem S p PBL ds ra sp t HH FC DL HL HM DP BC OL SL MC RFC RDP Hhl LFC LDP).

(* [comment removed for export] *)
Local Ltac node h i V R PF PD :=
  assert (R : 0 <= arr_get h i < tsize t) by (match goal with Hr : PQ h |- _ => apply Hr; lia end);
  assert (V : hv h i = arr_get h i) by (apply hv_get; lia);
  assert (PF : pb FC (arr_get h i) = arr_get FC (arr_get h i)) by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : wb DP (arr_get h i) = arr_get DP (arr_get h i)) by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

Local Ltac nf3 :=
  cbn [BuildTree6u_pq.pqF];
  repeat match goal with H : hv ?hh ?e = arr_get ?hh ?e |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H end;
  repeat match goal with H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H end.

Local Ltac zc3 :=
  change (2 ^ 3) with 8 in *;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close ].

Local Ltac side_closer3 :=
  try solve [ assumption
            | nf3; first [ assumption | lia | rewrite ?Z.mod_small by lia; lia
                         | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; f_equal; nf3; lia end
            | cbn [BuildTree6u_pq.pqF]; symex_read_auto
            | nf3; symex_read_auto
            | nf3; symex_store_auto
            | nf3; symex_sok_auto
            | nf3; zc3
            | intros; cbn [BuildTree6u_pq.pqF]; first [apply pb_range | apply hv_range | apply wb_range] ].

Local Ltac run3 fuel dirs rds pins pv h :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBq in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs stCq fuel dirs rdv pinsv vbv NoRegions pv NoVals (BuildTree6u_pq.pqF FC h DP) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer3
  end.

Local Ltac open_di HD :=
  let HC := fresh "HC" in let HPQ := fresh "HPQ" in let HLh := fresh "HLh" in
  destruct HD as (HC & HPQ & HLh); open_ciT HC.

Local Ltac rod1 HRC MS := apply (trees_rod_clear_wbytes R6u _ _ _ HRC); [intros x Hx; apply MS; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia].
Local Ltac ag1 HAG := apply agree_out_wbytes; [exact HAG | lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; unfold BuildTree6u_1.GB; apply sub_franges_here; unfold dsl_SIZE; cbn; lia].
Local Ltac write1 m1 m h k x HD0 HRC MS HAG :=
  apply (DI_write m1 m h k x); [exact HD0 | rod1 HRC MS | ag1 HAG | lia | lia | lia | nf3; first [reflexivity | lia]].

Lemma ret_ok_lit : forall z, 0 <= z < 2 ^ 64 -> z mod 2 = 0 -> ret_ok (zw z).
Proof using . intros z Hz He. apply ret_ok_even. rewrite u_zw_small by exact Hz. exact He. Qed.

Lemma q_x : forall regs m h v k' m1 regs0 (raq : word),
  DI m1 m h -> PQF m regs0 -> QX regs v k' -> 1 <= k' <= HL -> 0 <= v < tsize t ->
  getr regs 1 = raq -> ret_ok raq ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_pqdownheap + 0x238)) : word) m s6u_rom) (mkst R raq m' s6u_rom)
    /\ DI m1 m' (arr_set h k' v)
    /\ getr R 2 = zw SP
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof using HLb HS8 Hhl Hsp LFC RFC.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_pq2 ()) [] "#2yQp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1Bg003ng005=S1CQ1CQ1BQ!se'5[S1Dp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2spp,1tp,2FCp,2DLp,2H!s'$Mp,2DPp,2BCp,2OLp,2SLp,2MCf2f6f5ODg006j!si$f7f2O3g008:!t4%2spf9!sL$5g009IS1Eg009dS1Fg00:@S1G!v/$f6O2Q1Ff6!tE$O2O2Q1EQ!sK%^S1Hf8O2g00;<S1If8g00;XS1Jp,1tO1O2!sB$<lS1K!uh%=FS1Lf<g00>HS1MQ15Q!t6&g00>kS1Ng00?GS1O!sA-O2dO3O2f5!u7$?jf6O1f6Q!vYz9f=f<ODQ!v-$@kS1P!t5?spf:f>g00B9S1Q!tF&!tA/f=!tCFO<O9!t?%CSS1R!sh&HLf=O3Q1KQ1Cg00DbS1SQ1Cf=O2!v9$1!zs$1!s%-!zs$TO1!s$%S1U!s,%VO3!wO$F5S1W!z<$>Q1W!zH$B!tE%FOS1Xg00GSS1Yg00H`S1Zp,2fxfBQ1MQ1<!t@$!|>2!tF+!s8/!s++!}%$[O1S1\!t`'!s$7S1]Q1NO3S1^fAg00IbS1_O5Q!tN'1f;f0Q1_O5O3!z9$!xey=f0g00JnS1`Q1Cf@f>f?O4!xv$!wH$=Q1Lf1Q!zr,!#36+a!u6&b!w'$LAS1cg00MFS1d!t[$!vY4!vD+!sg&e!s,%fO1S1g!v4'hO2S1iO1S1jO3S1k!tW<!xc$l!tR&mO2S1nQ1Lf<Q1mO2!vR&!s^71Q!#5@$oO1S1p!sf&qO2S1r!sf&q!sf@2Q!sa%sO1S1t!sf&uO2S1v!sf&u!tNCo!ua%w!sc&xO2S1y!sc&x!tKC!yq$zO1S1{!sf&|O2S1}!sf&|!sf@\O1S1~!s^%20O2S21!s^%20!tFC1!{A%22O1S23O1S24!sn&5O2S26!sn&5!sn%6Q15O1S27Q1Kg00McS28g00NCS29!z1$OKS2:!yP$P]S2;O3S2<!tJ,3f1O2S2!s2$Df1O2O3!#9Q$i201rpB11!u#$!s$4i212m'pB0121O2i221R!s3$2O2f7Q!#5&C<f@Q!#4}8?!#4}LQ!#4x-@!#4x&Q!#4s$@O2Q!#4G$!sP3A!sP2A!sP&Q!#4j6Q1XQ1Y!#33'FQ1^fEQ!#3G1?!#3G~!#3G&Af0Q!#3B$DfBfC!#3B'!}o/!}O$@!}O$S2>!y}0r!sA&qO2S2?!sA0v!sA&uO2S2@!sA0y!sA&xO2S2A!sA0}!sA&|O2S2B!sA/!{Q%@!{Q$S2C!sA06!sA&!{1$DO3Q27Q!zN+!zE%H!zE/!z@=!z:'!z5+0!xT0C!xT2D!xT+Eg00Q=S2E!xG$!#697!#9~4g!#9G,2FO1S2G!#9]12H!ss71Q!sO5I!#7W;2F!sR1O1S2J!yd<fF!|R:E!|RI;!v&%R?S2KfFO1!s5%SYS2Lg00Ta!#CO'O2S2MfBfFO3g00UoS2NfFQ1dQ1i!uA$;O1S2OO2S2P!uQ4T!uB/QO3O2O2!|xGJQ1^fI!|x3C!|x~!|x+E!|x+HfFfG!|x=D!#;I4r!s>&!#:y2v!s>&!#:Q2y!s>&!#:+2}!s>&!#9\1!|i%D!#9<3!|f%D!#8d&!|c5L!|cZ5Q!|6%2HQ2IQ!zK?H!zK:G!zKMQ2KfI!zF$Q2LQ2MfEfIO3Q2NfIQ2PQ!yU,!sP$J!sP/FfJ!sP%J!sP,!y}GNQ1^fM!y}3G!y}~!y}+I!y}+LfJfK!y}=H!y}:H!y}:H!y}:H!y}:H!y}:H!y}:H!y}=P!#7b[2KfL!x?/IfM!x?%M!x?/!sD'JfN!sD%N!sD'!x[GRQ1^fQ!x[3K!x[~!x[+M!x[+PfNfO!x[=L!x[:L!x[:L!x[:L!x[:L!x[:L!x[:L!x[=T!x[]!x3$LfP!x3%Q!x3'p,3HLbg00W4!wL%!wE/O4!tj$EQ1FQ1Hp,1SO2S2R!#V&$X7S2Sp,1Sg00XTS2TO2S2Ug00Y]S2VQ1a!#J1&!s%/!#M5$2WO1S2X!s2%YO1S2ZO2S2[O2O2S2\!tC/g00Z:S2]p,1pO1O2Q1FQ2SQ!s7'!tv&2S2^Q!sf'_!#<D$[HS2`!sU$UQ!sf2^!uA%O2S2a!sS&bS2bp,!t'$p,1S!#<C&zO1S2c!s_%l!wq%!sN8!#?g0!s2+!#Jp$dO1S2eO1S2fO1S2g!un%h!#=='2Q1a!t&A1Q!sU1G!#OO$2iO3!sZ+!v013!xx%S2jO2S2kO2S2l!}gGWQ1^fV!}g3P!}g~!}g+R!}g+UfSfT!}g=Q!}g:Q!}g:Q!}g:Q!}g:Q!}g:Q!}g:Q!}g=Y!}g]\Q2l!y&$_Q2k!x%G[Q1^fZ!x%3T!x%~!x%+V!x%+YfWfX!x%=U!x%:U!x%:U!x%:U!x%:U!x%:U!x%:U!x%=]!x%]!wx%EQ2aQ2j!x%G_Q1^f^!x%3X!x%~!x%+Z!x%+]f[f\!x%=Y!x%:Y!x%:Y!x%:Y!x%:Y!x%:Y!x%:Y!x%=a!x%]aQ2jg00\l!#HQH_!#HQ9^!#HQGS2mfFO<!#9y$^2S2n!tD/f_!t;'Q2mO8!sL%_>S2oQ1Y!sC%Q2mO4!s?%`IS2!sO$!#Pc%aaS2q!sO'p!sO'Q2L!uC-f_!vu%2N!su'T!s7,!#9H3!#l^$bkS2r!w4$A!sl'0O1g00cDS2sQ1@O1S2tO3O1S2uQ!sQ'!wY$1Q!s?%!#^,&31x!wc$3!w]1!tO$!v$1`!v$+!w59_!w5Jv!ve$Q!v`%!s{$Q2v!v7&pQ2v!#G5%q!sE'p!sE,!vV0`!vE+`!vV3`!vV7Q!v%/b!v%4!u|5!#3;FdQ1^fc!#3;2]!#3;~!#3;&_!#3;'bf`fa!#3;<^!#3;9^!#3;9^!#3;9^!#3;9^!#3;9^!#3;9^!#3;<f!#3;\!zk1b!zkBa!zkH!zh/c!#D=$!st8b!{aJw!{M,w!{M/c!{M%w!{M7c!{<+c!{M3c!{MDe!{MH!uY'd!uY>c!uYJx!uY,x!uY/d!uY%x!uY7d!uH+d!uY3d!uYDf!uYD!}~GhQ1^fg!}~3a!}~~!}~+c!}~+ffdfe!}~=b!}~:b!}~:b!}~:b!}~:b!}~:b!}~:b!}~=j!}~]!zH$f!zH>e!}qI!zE'!sk9f!{5Jy!{&/g!{&%y!{&7g!zq+g!{&3g!{&Di!{&F!uC>g!uCJz!uC/h!uC%z!uC7h!u2+h!uC3h!uCDj!uCB!}EGlQ1^fk!}E3e!}E~!}E+g!}E+jfhfi!}E=f!}E:f!}E:f!}E:f!}E:f!}E:f!}E:f!}E=n!}E]!z2;i!}<I!z/-k!#<}=j!~2O!zi0k!zX+k!zi3k!ziDm!ziD!u3'l!u3>k!u3\!#]d&N!t-$!u30l!u3Dn!u3@!|tGpQ1^fo!|t3i!|t~!|t+k!|t+nflfm!|t=j!|t:j!|t:j!|t:j!|t:j!|t:j!|t:j!|t=r!|t]!yz$n!yz>m!yz\o!yi+o!yz3o!yzDq!yzB!t;3p!t&+p!t;3p!t;Dr!t;>!{5GtQ1^fs!{53m!{5~!{5+o!{5+rfpfq!{5=n!{5:n!{5:n!{5:n!{5:n!{5:n!{5:n!{5=v!#oN]!y&/r!xq+s!y&3s!y&Du!y&@!sk$t!s|3t!s|Dv!s|<!y~GxQ1^fw!y~3q!y~~!y~+s!y~+vftfu!y~=r!y~:r!y~:r!y~:r!y~:r!y~:r!y~:r!y~=z!y~]Nfv!xk3w!xkDy!xk>!si$x!siDz!si:!yTG|Q1^f{!yT3u!yT~!yT+w!yT+zfxfy!yT=v!yT:v!yT:v!yT:v!yT:v!yT:v!yT:v!yT=~!yT_z!xXD}!xX:g00cf!#hmG!#=d'f|!#=f,{!wvGcOG!#gn$e4S2{Q1Yf|Q!#~,'f8S2|p!$U#%S2}Q2ig00gKS2~Q2~g00gjS30O1O1S31Q!$UR&g00hIS32Q1C!t\$O2S33O7!{`$!t0+Q2}Q1aO2S34Q2iQ!se-Q!s`'DLO2S35!s`3!}D$1!$QI4!#|,$d!$:q'36!s1,7O2S38Q2iQ!u0$Q3!s<$9O1S3:Q1V!tA%f{O2!t;B!$$q-!s5%z!t3,;O1S3<!s6,=O2S3>!sd$3O1!tE$0O1!t=+!wZ$O2S3?!uXK1Q2!$P>$3@!t4'!w_$3AQ1a!va$GQ1!uK$B!t1+B!wE$C!t1$g00i\S3D!uS=2Q3;!t%1EQ3:!y^$O5Q1EQ!sc<2Q!uq,O2S3F!s^&M!s^D!vm+2f!uS%G!tP1H!wz&!x$&:O1S3IO1S3JO1S3KO1S3L!{<$!t8E!s%$2!$D_,!t0%MQ!sh$SLO5!se-!{m,j_S3N!{m+3OQ1lO2S3P!uY%MCO5!~k5!x@,}Q!|G$!{I1!{v0}Q!{k65!sH2!z|$!zl/|!zl1}Q!z&:?!sL2!yC'3BQ!y-&!uk&}Q!x\9}Q!x<9}Q3HQ!wB6}Q!vp6}Q!vN?!#:sEp+01BQ1^p+01A!#:y2z!#:y~!#:y&|!#:y&p+01@f}f~!#:|<{!#:|9{!#:|9{!#:|9{!#:|9{!#:|9{!#:|9{!#:|;p+01D!#;#\{Q1Y!v-$!{LC!w~%!{OB!sK&!{R3!t/$!{U0!sO&!{XE!sO&!{[;!sE&!{^7!sA&!{a7!sA&!{d7!sA&!{g4!s>&!{j@!u%-B!vHGB!vH9A!vH4B!vHKB!vHAB!vH=B!vH=B!vH=B!vH:B!vH>!#32IF!#32%!$[Y3~!#32~!#32%!wM$!#35-D!uL$p+01!$[e<p!|U$!#3>7!sA&!#3A6!sA&!#3D6!sA&!#3G6!sA&!#3J6!sA%!#3M7!sA&!#3P=H!#3PdD!{aGE!{a9D!{a4E!{aKE!{aAE!{a=E!{a=E!{a=E!{a:E!{a@!u#-F!uy9E!uy4F!uyKF!uyAF!uy=F!uy=F!uy=F!uy:F!uy<!~ZJJ!~Z&!$];2p+01C!~]~!~]/E!~]/H!uM$p+01G!~]@D!~]=D!~]=D!~]=D!~]=D!~]=D!~]=D!~]@L!~]eH!{=9G!{=4I!{=KI!{=AI!{==I!{==I!{==I!{=:I!{=>!t}-J!uNKJ!uNAJ!uN=J!uN=J!uN=J!uN:J!uN:!}cJN!}c&M!}c6G!}c~!}c/I!}c/!{0$Jp+01K!}c@H!}c=H!}c=H!}c=H!}c=H!}c=H!}c=H!}c@P!}ceL!zjKM!zjAM!zj=M!zj=M!zj=M!zj:M!zj<!t{-N!t{AN!t{=N!t{=N!t{=N!t{:N!t{8!|eJR!|e&Q!|e6K!|e~!|e/M!|e/P!uI$p+01O!|e@L!|e=L!|e=L!|e=L!|e=L!|e=L!|e=L!|e@T!|eeP!z?AQ!z?=Q!z?=Q!z?=Q!z?:Q!z?:!sa-R!tZ=R!tZ=R!tZ=R!tZ:R!tZ6!{qJV!{q&U!{q6O!{q~!{q/Q!{q/T!uG$p+01S!{q@P!{q=P!{q=P!{q=P!{q=P!{q=P!{q=P!{q@X!{q\!xe+T!yv=U!yv=U!yv=U!yv:U!yv8!s_-V!t==V!t==V!t=:V!t=4!{3JZ!{3&Y!{36S!{3~!{3/U!{3/X!uE$p+01W!{3@T!{3=T!{3=T!{3=T!{3=T!{3=T!{3=T!{3@\!{3eX!yY=Y!yY=Y!yY:Y!yY6!s]-Z!sx=Z!sx:Z!sx2!zQJ^!zQ&]!zQ6W!zQ~!zQ/Y!zQ/\!uC$p+01[!zQ@X!zQ=X!zQ=X!zQ=X!zQ=X!zQ=X!zQ=X!zQ@`!zQe\!y<=]!y<:]!y<4!s[-^!s[:^!s[0!yoJb!yo&a!yo6[!yo~!yo/]!yo/`!uA$p+01_!yo@\!yo=\!yo=\!yo=\!yo=\!yo=\!yo=\!yo@d!yoe`!xw:a!xw0g00kk!$-bPp+01b!x5-+01a!x:JIOG!zk0bQ3OQ3LQ2}!tp/bQ2S!s?$BO2S3QQ3Lg00m8S3RQ1Cp,1t!t{+i241tn0112400030!s#$S3S!{|4c!t78cQ!t+$Q3S!{xLg!{x&f!{x6`!{x~!{x/b!{x/e!u?$!yJ$!{x@a!{x=a!{x=a!{x=a!{x=a!{x=a!{x=a!{x@i!{xee!xs8f!xs-!ys$3RQ3Rg00nSS3Tf0!$WE$1F!$0w0f!$->&S3UQ2|f0!%1f$E!%4e&|!$vk%olS3VQ2iQ1J!sJ%O2!$0K811Q23!$/?/!t'$W!s|+!#[+&!so'!s:$!s2$Q1V!uu'Q1C!sU'Hf0O2S3XQ!#_C$Jf2!tM'!sF&!$3i'FCf1O3S3YO2Q1IQ3!%Ny4!s%5;!tm%Z!u$5[O1S3\O2O2S3]!wu%i251i!wz$5!xE$!%PG%!$9S'^!tm'3!%G9Jp+01l!$Re&f3!#4<0!$YbI;Q1Rf4!sR%+0!%8D&!%;H$!s6$2Q1I!t7&Jf5!v\'!~5Gf6!~3Tkp+01op+01nOD!$tX1p+02!t:+!ul+7!ul1o!ulI8!$j\$p+021!$6_$!su&8!su020!suI4!$a4,f9!si11!siI1!#Yn'23!$8D&2|f:!{K$!#y~&f:!$-N&!sS+4!$82+Q2|f;!%<O&!s[-;!#zY&!~L'25!s[-3Nf<!s[%lO2!#AR,!sS+6!sP-=!sP$3L!t@-!s9$!sV/7!t'1>!sY%B!s^%3RQ1Cf>!xC+!#:U2O!|&&g010IS3_g011MS3`f?O2!sc&?!sc=3i263Csd!|t$6i274Cdyn!s4$7i283Cmc!s3$8i293CDL!s3$9i2:3CFC!s3$:i2;3HT!s@%;i2<3Ha!%c+$<i2=3Hs!sg%=i2>3HD!#7%$>i2?2Hv!s2$?i2@3HPQ!s3$@i2A2HB!s2$Ai2B3L!t4&Bi2C3R!s3&Ci2D3HttpB212Df0Q3Tg012YS3a!#6t'3UQ2|Q3a!#6^2!s9$Q!#6Z&!sG&O2Q!#607!sf+F!s3'!#624!#6$+!ss-]!#9f,!#4j&3^!sJ+!#4^Ok!|6'Q3a!}q1j!#4_L!sb%!#4`$k!#4`1kO2S3b!#4c%k!u?0!#4dG!tf1!#4eHjp+01np+01m!#4e61o!#4e2!us4n!#4fS0!#4f-!sv4o!#4gT!sj3!#5SJ!#4h,2!~v,!w<&S3c!#47'!zk&!#4m/3Q2SQ3c!#4`0!sO&!#4a/!#5>-3N!t++d!#4e;5Q3dQ3LQ3c!#4{2!s?$!#4>%2HO5g0144S3eQ1CQ2H!#Al%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!~;%!~9%4NS3f!~93f!~95f!~90f!~9Af!~9/f!~9Cf!~9Ff!~9^f!~9^f!~93!~+2f!~+Qf!~+~!~++f!~+rf!~+ff!~+p!w<$S3g!}[-f!~+:g!~+3f!~+D!t+&h!~+?h!~+$g!~+5h!~+,IO5Q!~#&I!~#~!~#&5iS3i!~#3i!~#5i!~#0i!~#Ai!~#/i!~#Ci!~#Fi!~#^i!~#^i!~#Bi!~#Qi!~#~!~#+i!~#ri!~#fi!~#p!w<$S3j!}V-i!~#:j!~#3i!~#D!t+&k!~#?k!~#$j!~#5k!~#,J!~#,J!~#~D!#Ja%103010101p,3RFCp,3LF!yY$Op+01Sp+01]p+01ZftfpflfWfSf6f2f1O>i2E2t0!st$E!}-'_Q3`p,1tO2S3lQ3SO3g017DS3m!sE$S!s+$!#Yq&i!#Yq$f0O5i2F1z!tm$Ff1Q3lf0O6!sO,h!#ZB&lO5g017bQ3`!sj'g018nS3!{S$L!tI$6Q!#a1-iQ3lQ3Lg01:@!tk-o!#k31i!wN$l!$aQ%p!sX%;D!sX-q!sX:!#c,$rQ3:g01<HS3s!$Lc$!t/;{O2S3t!sU%=gS3u!sU+!sR5!#Y~'eO1S3vO1S3w!y~%x!sg%?AS3y!sg'!#6++!tF-j!uv%Q!uh4jQ!u]$Q!uO4jQ!uD$Q!u?:jQ!u4$Q!u/7jQ!tg$Q!tb3!#e4In!#e4%m!#e45g!#e4~!#e4,i!#e4-lp!#6K&k!#e4?h!#e4<h!#e4<h!#e4<h!#e4<h!#e4<h!#e4<h!#e4>20!#e4dl!y~;m!y~;m!y~Am!y~>m!y~<!sg-n!tG;n!tGAn!tG>n!tG8!{EI22!{E%21!{E6k!{E~!{E/m!{E-20p!#>e&o!{E@l!{E=l!{E=l!{E=l!{E=l!{E=l!{E=l!{E@4!{Ed20!yc:21!yc@21!yc=21!yc:!se-2!t+A2!t+>2!t+6!zgJ6!zg&5!zg6o!zg~!zg-21!zg/4!uG$p+023!zg?20!zg<20!zg<20!zg<20!zg<20!zg<20!zg<20!zg@8!zge4!yHA5!yH>5!yH8!sc-6!sc>6!sc4!z'J:!z'&9!z'523!z'~!z'/5!z'/8!uE$p+027!z'@4!z'=4!z'=4!z'=4!z'=4!z'=4!z'=4!z'@<!z'e8!y#>9!y#4p,3Hsp!tv$FQ2Q!wu$O2S3zQ1F!#RI$2[O2S3{O2S3|p,3HS8!u'$Cg01@`S3}!#Pq$lO2S3~Q1H!&4E$tt!sy&3UQ!%4],40!t8'S!s=+!#W3'!sL'!#W4%S4!#}|-!#W7$!so,!#W;%!si&1VO2S43O2O2S44O2g01A@!sB'!#Lt$}!t?,2iO2S45!t{$g01BU!sP'!t<%w!vY,!t4$!s4'!tV$U!tp%g01Cl!t/0!tZ+2SQ3VQ1a!sl0!&di&!t?$EC!t?-!vD%WQ!%/4+!s7$N!tB-!#}x&!%1<,2S46O2S47!uU,!sY,lO2S48!uU$S49!#36$47Q49!~\JE!~\&D!~\6>!~\~!~\/@!~\/!s'$Ap+02B!~\@?!~\=?!~\=?!~\=?!~\=?!~\=?!~\=?!~\@G!~\\!xM$g01FZ!yq32HQ3l!yk&lQ2J!|2%:!yN-!#Sg$!yE&;!yE&:Q4;!yEJ!$rx%2!$rx52!$rx~!$rx,2!$rx-2Hp+02F!vo$!yE@!$rx<2!$rx<2!$rx<2!$rx<2!$rx<2!$rx<2!$rx?2!$rx\!xM$g01Go!#5Q0HQ3oO!$38$oQ!&D7+:O1S4<O2S4=O!#5S$IDS4>!#[8'2K!#8S$!&B-3!%AK/1S4?Q!#[[$!s'$Dg01JUS4@Q1aQ2ZO2S4AQ1IQ1H!%E\$4B!tb&2Z!tb%1HQ2[O2!uf+000S4C!sK&!sY%Dg01K=S4Eg01KYS4F!t&%f1O3pB0000i2G2Ha!v%$GS4GQ4DQ4!ur'!t'0!sF$Hg01L=S4I!#;'+4JQ2R!tB'!s7$K!vY'~!tj3LQ1Ni2H6__sat9pB212Hi2I7!s6$1!#`5$Ii2J!s7&1!s7$JS4MQ4Ep-0!#<S$LnS4Ng01MNS4OO1g01N:S4PQ!s3'ZS4QQ1Cf1O2S4Rg01O8S4SQ1C!sE$OVS4Tg01P:S4U!s;'PeS4Vg01QDS4WQ4Wg01QdS4Xg01RDS4YQ!sQ&Q4VQ!sG$Q!sB%hS4Z!sB:SLS4[!u#%T7S4\Q1CQ1HO2S4]g01TZS4^g01UAS4_!sA$3O2S4`O4g01UdS4aO7S4bg01VDS4c!t27f3O6S4dO7S4eQ2sQ4WO1Q4bO8g01Vh!sX,XO2S4fg01WJf0f2Q3eQ28g01X<S4gO2S4hQ1K!s9&\f0f2O2Q4gO3dg01YH!u,%f1O3O4S4ii2K4__ff!w_$Ki2L8__varmap!s8$Li2M5__wi!$/U$Mi2N4__x1!yu$Ni2O4__p!s4%OS4j!xA%Q1EQ3X!wu%k!yQ%!s3%l!z:-N!s+$OS4mf0Q!&Jt+4?O2S4n!#Br$4!#mH$+01gO3i2P7__arith!tZ$Pi2Q;liafast_de!t~%QQ!yq-Q4N!yZ$Q!yb&Q4RQ!yN&Q4T!wI7Q!y09Q4dQ!y-9Q!y%'YgS4p!tB$`Q!y2%!u@%qO3S4rQ!y2$ZJS4s!sA$!yS%!~-$tQ10Q2YO1O3S4uO4Q!y@%vO7S4w!xu,!tL>Q!t-$Q!t%&tQ1<O3S4x!sq&O8Q4fQ4i!xO%!xC%!x:%!x2%!x&%!x#+f1!wS%f0!u7$!&Qm&4y!s=&1!uN&z!#6;%2OO2S4{!#3]/!xI&f0Q2R!x/-!w|%!wm%O:Q1EQ!&R`$4ng01ZmS4|Q3`O1O2!s>%g01\3S4}!s;$p,1S!#=y$4?!}+&~O2!sQ'!si%]9S50!si0Q2SQ!s9&!#7a+3wO1S5!#E;&52!t%&!sv%O2Q!#8D-L!&W/$!#7z%op+01j!yxz!xO@!yF$2QO2S53!xZ$`!xL&Q4dO7S54!y?J]!zG%^BS55Q1CQ!s+%!zq+1hO2O3S56!t@'O!s6%7!ybY!wH$Qf0O2!~]$58!#9K&dQ1df1!t=$S59!yZ%5:!yZ:3{!#Ak%3HspO3S5;!y_/!~N~!~N=!vP$^Q!}e+O7S5<!wIJp!w>$7Q53O!x9%!}__f0!}W'5=!{V':!y?$Q!}J<3z!vn2>!}O;2S!&_n%2S5?Q!}U2Q!}P&Q2P!}O%2Q!}O%5@!}O-5?Q!}J352!sY%!sN%O2p,3Hcfg01^e!#Gb$3mem!#|,$!%cI/!#TZ%Q!$zu%|!tv$!&\L$!'-v&!ty%AQ2QO3S5B!sH$N!sw%Q!s=+C!uW-UQ5A!u4$!#Hf&!&_^$5D!sG'^!sG0!t`+!sL%EO2S5FO2S5GO2S5H!#JlI!%&B%2!%&B52!%&B~!%&B,2!%&B-2Pp+02Np+02!%&B?2!%&B<2!%&B<2!%&B<2!%&B<2!%&B<2!%&B<2!%&B?2!%&B\3|Q5HQ1EQ5BQ5G!xVJ!%##%2!%##52!%##~!%##,2!%##-2Tp+02Rp+02!%##?2!%##<2!%##<2!%##<2!%##<2!%##<2!%##<2!%##?2!%##\!xM&EQ5CQ5F!xVJ!$|J%2!$|J52!$|J~!$|J,2!$|J-2Xp+02Vp+02!$|J?2!$|J<2!$|J<2!$|J<2!$|J<2!$|J<2!$|J<2!$|J?2!$|J\!xM&EQ5DQ5E!xVJ!$zO%2!$zO52!$zO~!$zO,2!$zO-2\p+02Zp+02!$zO?2!$zO<2!$zO<2!$zO<2!$zO<2!$zO<2!$zO<2!$zO?2!$zO\!xM&!tt+!su$_!'AU+3vO1S5I!'AE$5JO2Q1cQ38O1S5K!uU0!s_312Q2WO1S5LO1S5M!sg&N!sg$!wa$O1!sf8m!t1&!}T$[Q2iO!$gh$!sM2b!sM%2PO1S5O!'5;Kp+02!${D%2!${D52!${D~!${D,2!${D-2`p+02!ta$!${D?2!${D<2!${D<2!${D<2!${D<2!${D<2!${D<2!${D?2!${DYp!#>`$!xn-aQ!zH$!z@7bQ!yz-_!yz7b!yz2^!yz9b!yz%!yr,!sl1c!t6/`!t67c!t62_!t69c!t6/!{$Jf!{$&e!{$6_!{$~!{$/a!{$/d!vP$!uE$!{$@`!{$=`!{$=`!{$=`!{$=`!{$=`!{$=`!{$@h!#6f[!xa/e!yR/b!yR7f!yR2b!yR9f!yR1!sj1g!sj$S5P!sm,c!sm9g!sm,!z?Jj!z?&i!z?6c!z?~!z?/e!z?/h!v,$!uC$!z?@d!z?=d!z?=d!z?=d!z?=d!z?=d!z?=d!z?@l!z?hi!yu2e!y-9j!y-/!$35,jQ2SQ1ig01`8S5Q!']F$5RO2S5S!$Mw$`VS5TQ1<!{W+!w<$2!$4b1!sn&Q5Q!&55$5UO2S5VQ3LQ!sd2q!sdA!#c7$WO2S5X!sd6u!tJB:O1S5YO2S5Z!sd6x!sdA2cO1S5[O2S5\!sd6|!sdA51O1S5]O2S5^!sd5!xK&5!u,92Q12Q5L!#vV%5_O2S5`!sk6!$Gj$5!y4,!~CJ!$Nt%2!$Nt52!$Nt~!$Nt,2!$Nt-2l!ux$p+02!$Nt?2!$Nt<2!$Nt$S5a!~F8!$Nw$S5b!~I8!$Nz$S5c!~L8!$N}$S5d!~O8!$O$$S5e!~R8!$O'$S5f!~U:30!#Ap\b!yS,lQ!}V$!y6&5P!zW4mQ!}4/5a!sG7!|o-5b!sG7!|R-5c!sG7!|5-5d!sG7!{p-5e!{f1mQ!{I/5f!{?3!so-nQ!#3Q4i!#3Q8nQ!#3>4i!#3>8nQ!#3'4i!#3'8nQ!~p5i!~p9nQ!~]5i!~]6nQ!~@5i!~@4!~>I3!$Qm%3!$Qm52!$Qm~!$Qm,2!$Qm-30!uY$p+02!$Qm?2!$Qm<2!$Qm<2!$Qm$S5g!~;8!$Qp$S5h!~;8!$Qs$S5i!~;8!$Qv$S5j!~;8!$Qy$S5k!~;;!$Q|d30!{R6k!{R831!}y1g!sG7!}y/h!sG7!}y/i!sG7!}y/j!{&031!}y1k!zx1!sm-2!}L6m!}L832!}L6m!}L832!}L6m!}L832!}L6m!}L532!}L6m!}L2!}JJ!$TP%3!$TP52!$TP~!$TP,3!$TP-34!uW$p+03!$TP?3!$TP<3!$TP<3!$TP<3!$TP$S5l!}G73!$TS$S5m!}G73!$TV$S5n!}G73!$TY$S5o!}G;!$T\d34!zz6o!zz95!|~1l!sG7!|~/m!sG7!|~/n!z\15!|~1o!zR/!sk-6!|Q531!|Q96!|Q531!|Q96!|Q531!|Q66!|Q531!|Q0!|OJ!$Vt%3!$Vt53!$Vt~!$Vt,3!$Vt-38!uU$p+03!$Vt?3!$Vt<3!$Vt<3!$Vt<3!$Vt<3!$Vt$S5p!|L8!$Vw$S5q!|L8!$Vz$S5r!|L;!$V}d38!zJ63!zJ99!|'1p!sG7!|'/q!z619!|'1r!z+,!si-:!{V65!{V9:!{V65!{V6:!{V65!{V-!{TJ>!{T&=!{T67!{T~!{T/9!{T/<!uS$p+03;!{T@8!{T=8!{T=8!{T=8!{T=8!#Y~;38!{Q&s!{Q88!{Q&t!{Q;@!{Qe<!yr67!yr9=!{01s!yh1=!{01t!y^'!sg->!z[69!z[6>!z[69!z[+!zYJ!&`b%3A!zY6;!zY~!zY/=!zY/@!uQ$p+03?!zY@<!zY=<!zY=<!zY=<!zY=<!zY=<!#aY;3!+9A$S5u!zV;D!zVe@!yB6;!yB6A!z51uO2O5g01a@S5!v9'=!#xc&lQ1NQ!+I>%lO2dO3S5wO2S5x!$V<-!sp&xO2S5yO2Q1IQ5yQ4{O2O2Q!s{+>!s{'p!s{-p!s{&zO2S5{!s{6{O2S5|!s{&|!s{4?!s{'t!s{-t!s{&}O2S5~!s{6~O2S60!s{%60!s{4@!s{'w!s{-w!s{%61O2S62!s{562O2S63!s{&3!s{4A!s{'{!s{-{!s{&4O2S65!s{65O2S66!s{&6!s{4B!s{'~!s{-~!s{&7O2S68!s{68O2S69!s{&9!s{4C!s{&24!s{,24!s{&:O2S6;!s{6;O2S6<!s{&<!s{&g01bGS6=g01bhS6>g01d1S6?!zI&Ig01e8S6!~G$Jg01f=S6A!$PK$fZS6BQ1Cp,1SQ!s0$Q2}!s/&1H!s/%p+03G!s1,F!s1&,2HL!sP2!s/-i!s/&!|6/!$aJ%2S6C!sD9q!sD%D!sD9u!sD%E!t1'dQ1dQ4{!$lo+S6FQ3!w=$G!sJ,6FQ3>O2S6H!s|9x!s|%I!sD9|!sD%J!sD8!~T%S6K!sD95!sD%!vC74NQ1CO1O3O3S6MO3!s$Eg01g:S6N!s0$hBS6O!#8D$+03Hp,2DPO3S6Pg01iRS6QO4S6RO3S6Sg01jWg01k`S6Tg01lgS6U!&yX/!s%w3LO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vQ5_!$ka$6wQ!v<$n0S6xQ6UQ!so%yg01o9!s6$qO1!$Y,$6zO2S6{Q37!$ej,1Q!'&\,6|O3S6}O2S6~Q6BQ6>g020BS70Q6vQ5RQ3LQ!wJ%!tU$71O1S72O4S73!sU%Q!sP&U!sP,!sK%4O1S75O4S76!sP1W!sP-!sK$7O1S78O4S79!sP1Y!sP,!s%%!sQ%:O1S7;O1S7<O1S7=O4S7>!s`1[!t2-!sK$?O1S7@O4S7A!sP1]!sP-!sK$BO1S7CO4S7D!sP1_!sP-!sK$EO1S7FO4S7G!vY+1K!sI&!'0I%7HO1S7IQ4NQ6>O1O3S7JO3S7KO3S7LO3S7MO3S7NO3S7OO3S7PO3S7QQ!%Gz$1iQ1C!$M{$f0Q!%KZ,V!#5>$!$k`%aO2S7R!}x$7SQ37O2O!+02&7SQ6|O2Q5`O!#>k&F!$Uc/!s%+6BQ4Og022TS7Tg023@S7UQ1Cg023iS7VQ1CQ3IO2S7WQ!s?'4RS7X!s1%5;!ty$iO2S7YQ!sU&:O2S7ZO3S7[!s9&!v8'2S7\!#31$25dS7]O2!tO%Q7T!t+%Q!t5'Q!t0$Q!s{,9O2S7^O3S7_!sH:!t,$`O3S7a!s9'0O2S7bO3O3S7cO3Q!t@$!$XW%O3O3!$X[&g026PS7dQ1CQ!$jm$!vt$ef1Q!s;$g026nS7fQ1CO1f3!sJ&4O2S7gO4O4!$Y@Ag027LS7h!$]sU!$de$!$jS$!+];%2S7iQ4q!$Xp$!$];'53O3!$^6'!$Z=D7i!$d|&7jO7!$Z=+!$_~r!#;@+7kQ4^!uA'1!s<+l!u'H7l!sc,2WO2S7m!$\M'!u3[!$m~86O6S7n!t\Bm!t\$!uW+2!%+G$1S7oO2S7p!vy+qO7S7r!to+!xpW56!t:$p!x|,7ig0280S7s!v8'!$iS'0!y;+1O3S7t!{`%u!ty&37O2S7v!y>K!t;%!sc'6|O2S7w!$_~%p!ti'!sB$5_O2O3S7!$`<'7O8O8!$`BBi2R4__x!#4M$Ri2S4__x3!s4$Si2T4__x4!s4$T!s+$O!#4i2!$_P%zQ1df0Q2Q!#5V%f0f!yo$yO!%bp1f3O2S7zQ1Ff3f4!sT%Ef6Q1Ff5Q7o!s7$!sz%1df3!$eW$7{!#6~$f4Q3Vf5Q!#6n&|!vk&}!#6q+|!vA&~!s4${!v3%2O!$xb/!$bR3R!s+$S!s+$T!s+$Of0!u&-p,2HLO2S8!%^g%!#B&$1!+rQ%!#TT$p,3HhlO8!$fx/!$,B$1HO2S81g028SQ1iO1S82O6!$cH'g0294S83Q6RQ6vO2S84!sY$Q2SQ!s<&{O2S85!#9T085!#9T$2SQ84!u^+eQ!#IE+!sa$~O4eQ6=Q6>Q6SQ73Q7Pg02:9S86!sN+!$$d$6CQ6CfL!#;E%6!xO%KQ!#F-1E!#Hj&87f0O3!#:t-Q!$iVA!#5f@g02;DS88!$mP-!zw?S89!tp+f0!tZ%1!s>$:f0!u%0F!u%+;O1!wf03}Q6C!#=`%3VQ1lg02;kS8<Q3L!$dq%8=O2g02<KS8>Q6CQ8=!ucI!#5\Pb!v<F<nS8?!$kS+S8@O7S8A!#5-'8A!~JCS8!#Jv$!%l_+4!yp$C!}[%4lQ1If1!#P;%!|4/S8Df0Q8;f8O2!$kQ/3O6O8Q1WQ4P!+4$$8EQ8!$R,'?Q8EO1S8Fg02=US8G!z0&JQ1c!{D'@p+03KQ6A!z3$B!#PqE!#P|5!#PqH87Q!#N>4E!#P\&8H!sD9!#P\$8!#O^&!#PA'6!sV:!#P6$8J!sD9!#P6$8!#Op6E!#P6&8L!sD9!#P6$8MQ!#OpHQ6NO3Q!#Of,I!#Of&8NQ6QO4S8O!#3w%PQ5RO2O1Q3LO4g02>VS8QQ8Ef0O2S8RO!+{x'2?8S8Sf0O1Q83Q8OQ72O2O3O2i2U2bs!y}$U!#44473!#4406Q7OQ!#4/-VQ3LQ6DQ6DfH!#4/&DQ!#4/'8H!#3r389Q!~G7!x:&T!~G6DQ8=O2Q8>!s1%!sn'BQ!{C%Tf7!{C;!{;/8FQ!{-5PQ5U!v^+Q!vO,Q!vJ15!vJ%!vD<6!vD19Q7N!vD0X!vD$EQ6EfD!vD'E!vD-I!vDK!{:&U!vD6E!vD,E!vD6Uf6!vD_W!vDF8!vDB9!vD1>Q7M!vD0Z!vD$IQ6If@!vD'I!vD-J!vDK!~$&V!vD6I!vD,I!vD6Vf5!vD_Y!vDF=!vDB>!vD1AQ7L!vD0\!vD$JQ6Jf<!vD'J!vD-K!vDK!#5$%W!vD6J!vD,J!vD6Wf4!vD_[!vDF@!vDBA!vD1DQ7K!vD0^!vD$KQ6Kf8!vD'K!vD-L!vDJ!#8$&X!vD6K!vD,K!vD6Xf3!vD_]!vDFC!vDBD!vD1GQ7J!vD0`!vD$LQ6Lf7!vD'L!vD-M!vDK!#;$%Y!vD6L!vD,L!vD6Yf2!vD__!vDFF!vDBG!vD1!#\f'!v0$=p!#l9$=!t%$=Q1cg02@5S8Z!uz%!#<X$[!$Pf&!+e}$8\!te$1cQ8[O1O3i2V1b!tN$Vg02@S!sz$p+03<O2!vc&J!$lo,3O1!$ld$8]O2p+03=O6!tM+Q8Z!#J|%7HO2S8^Q!t<-^O1O3!uW4IO4eg02A^!uY%O2O6!s$3g02B?S8_!s^/!#`W$6~Q7QO3S8`O4eQ!sH/!#n,$!#D0N!#m{i5wO2!#^:$!sA5z!sA=}!sA-!#D<@DQ61!sn<64!sA=7!sA=:!sA%!#D0NPQ6QO4Q8`O4g02CG!wU$!xI'JQ8OO!#gv'I!s/'!#e+%Q!#e_+!#f:'!#fm'!#gX'!#h3'!sn'6~!#eK+!s$3S8af0O4!xq,JQ8OQ8a!y,0J!#J7~!#J73!#H60!y,<E!y,=E!y,OE!y,=E!y,=E!y,=E!y,W!#I{%!w@$g02DVS8b!~|'!s|$LQ5JO2S8c!$rF63LQ5NO2S8d!$je$3IO1O3S8e!sN51mO2S8f!$ct'3H!#Z_$!sV$g!sV6bO2S8h!#7D%!$_R%;O1S8!$dR%S8jQ4EO2S8kO2S8lO2fZQ8bQ8eQ8lfV!s1$gQ8kfR!s1$jQ4EfQQ1NO4!s$%!tA,8cQ1c!#Q=+L!z+OI!s1,!s<'!#Q=I;!s/'T!s/'U!s/&!yN58V!s/'W!s/'X!s/'Y!#OoZJ!#Oo'm!#Oo%nQ6xQ6yg02E1S8oQ37O1S8pO2S8q!$hg&!vS+d!vS&8nQ6UQ6pO1S8r!sL4f!sL-z!sD4h!sD-xQ6vQ8oQ8!&=A$8s!sT&4EO!$07%S8teQ8teg02F:S8uQ8n!wv&Bg02GCS8v!#QU$GcS8wO2S8xg02HlS8y!vH$wQ5IQ8qO4Q6BQ8xQ!s=,MQ8r!s=51lQ6z!s=6aQ8sO4Q4NQ8x!#52+S8zO3eQ8u!y]~!y]5!#Aq0!#4c;F!#4c<F!#4cNF!#4c<F!#4c<F!#4c<F!#4cW!zo%!w+%8zO3Q8bQ1EQ2RQ1!%`n%!&p1C!s%~!s%63[!%dl-!s$uS8{O1S8|O2S8}!#k3%!%d:'}O2S8~Q1IQ2}Q!sJ$90O2S91!sM01HO2S9!%et&1!&u\4s!t?093O2S94O2S95!sn/p+03JO2S96!&Mj$3J!%wy$97O2S98!sQ3IO2S99!sQ&IQ!s|%:O2S9;!sQ0!#kB%9<!xP$2HL!sQ&=O2S9>Q1EQ!tU%!t[1Q1iO2S9?!uK$i!ur&@O2S9A!sM0!zP/G!#gN&9BO2S9CQ1IQ9B!v/&8{!us%DO2S9EO2S9F!so?!#\v$9GO2S9H!so$GQ!sb%!un$J!sb?!#Z<$9KO2S9L!sb$K!sb&MO2S9N!sb06!t1$OQ1IQ6!t1'PO2S9Q!sM1!xR$R!sM$H!sM&SO2S9T!tX?!#XP$9UO2S9V!tX$U!sb&WO2S9X!sb?!#Un$9YO2S9Z!sb$Y!sb&[O2S9\!sb>!#S4%9]O2S9^!sb$]!sb&_O2S9`!sb?!#PR$9aO2S9b!sb$a!sb&cO2S9d!sb&!{V+!sB%eO2S9f!s?$f!#?C$9gO2S9hO2S9!ya$jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9wO2S9xO2Q8bQ2RQ8}!#Qz%4jQ4mf0Q!%g1'2hO3S9y!#Ra/!$+e-!#n5U!%e=J`Q8?!#yE%!|A%z!%ZYV4y!#m_$8|O!%dcA!ua%{!#Tg/4Q8bQ91Q9xQ8bQ8~Q90!uu+!s%%Q1!$/_/!$-6,^!s/'\Q7bO3S9|!$,F3!vU+!$,?$!$,E-3O2S9}f2Q!$,:%O4S9~f1!s5,!%d$|3UO2S:0!$+C/!$%S:5O6S:1!$+^x!%eS%!$+N$7O2S:2!t\'7n!tA]b!uB;7O6S:3!t#/!%f\C!$&e&`Q7iO3S:4!za+!$$|D!s+$!,_]$S!zq%i2W4__p!#Zu$Wi2X4__p!#]C$X!z/6!#3|$3Uf1O2f!%7[&FQ2Qf!,ou$!$$|'Hf2O2S:5f7!#}H$1HQ2S!$%%&!$#tKO!s+$W!s+$Xf0Q4oQ3{Q44!%`:%!&4{%!|[&!+%>$D!|e%9!#3E7!uH7!|W8!$6x$JO2!$7M3WO3!||-b!#B|%!|r@!|S%!|}%gf5!}&05O2S:6f5!|s,!$71E!y~;:3!}9Y!$1H%Q7!%tj,2iO2S:7!{r'4O2S:8O!%iI&!}k%WO2S:9!}e+!tIV!$6N$:8!~QB8O6S::O7!$6$t9O6S:;!tsA:2!%lz/S:<!tTs:O6S:=Q4v!$:dy]!$9o,!}N$>!$6<G:>Q8?!wd,!#4UJ:4Q8?Q!#<&,!#4IWTi2Y4__x5!s4$Y!#<P%B0!~n$012Xi2Z4__p!$6]$Z!~<?1Ef5!#4X&Sf!&BL%f!%M-$!&rS&7zf6O2!s9$1Ef8Q1Ff3!%q1%Q1Ef:!sc&2!%{d$:?!sB,!#5F%7O2Q1If7!sm%Q1IQ2Sf4f5O2!#>G0!$6FNY!#5\4!s+$Zf0Q2RQ3zQ43Q40!#Ov$!&B\&!#5sCp+03CO=!#?\55Q9w!s/$2Q94g02I!#o,$Fg02J:!s1,oO3Q1HO4S:@Q3eg02KTg02L:O2S:AO4S:B!sk$8Q9v!s/$6Q97!#Ct1!#Lf$!u',!#kh$L!ti%3!#7cG!#7Z2`Q!#@}5S:C!#A$2!$G#%!s6+e!#A$-!#@s\!~894O6S:D!#7W;1!s@;!$CDB:8!$CD,VO2S:E!}\+!#5|]:3!#GHF!~pT!s]&E!~p-!~lL!~R0!~J=Ef!}^$3Q1Ef4Q1Ff!&}>0Ef6Q1If1!#?}$F!}b%2!sI$!}D@!}29!#Tt'LO2Q42Q41Q40!}7,!{0&!}&$3C!$@c0!|x&;Q9u!s/$9Q9:!#LMb!#<g[!$>j'S:GQ4d!x=/b!#LaHS:H!&+</!$E}&0O2S:If1O2Q!&7{7:J!ve$p+03K!#X2%!s2%+03D!~_=!x\&!~35!~902Q7eO4!#L$e:D!{>D!#JM+eO2S:K!|$6!tAQ!#<KBKQ4^Q!$N]'!}8Q!#36$93O!#LD&S:L!}CX!}14!$Kp%!}1%2!$KP&!|r$93!|rIf0Q8!$JU/+03KO2!$JR'!y2%!$JG%6!|b6>Q9t!s/$<Q9!$%X&:HQ!z%',2HL!tg$!$wd%!sn$!z$9!}>q!&31G!x@7:L!&2QY!wE,1!wE1!#W+-!$NM&!v#6!#>M+sQ!#=c%5Q9r!s2'AQ9q!s/$?Q9@!vSb!&:8OQ56!#99'!v7N!&9N'59!v&7Q!&9#o!&86J56!#GL1!uGO=Q1IQ59!#\Q9Q!&7X1!x<%FQ9p!s/$CQ9E!#Bm3!#a~/I!#p_%S:MQ4{O2!sC2!#gN%:Nf;!|O~!|O/8@!#5?WDO2S:O!w$PS:P!|]/!$OC$!|V$D!w17S:Q!#>N&Q:MO2Q!v35!wE&JQ9o!s/$HQ9I!wEDz!w$%R!wE8!#j|$:Sf:!wE7Q:PQ!td/RO2Q!sR5!td&NQ9n!s/$LQ9M!tdD}!tG%T!td8!#k~$:Uf9!tdGTO2Q!sR5!td&QQ9m!s/$OQ9P!ykcw!#3gO!&Ft-xQ7kO3S:V!#_Z,vO3S:WO3S:X!}pW!&M=$!&Fa$6!#QE&7!vX%Y!~&8!#gE0!v'ce!#TqIXQ8?Q!|IR!td'kQ1IQ:Y!|@:Q!#lI0!x`&TQ9l!s/$RQ9S!x`~!x`;!xR/!#]t%!$JA$3S:Z!xWl=!xW%[!xW~!xWSZ!xWd[!xWPXQ9k!s/$VQ9W!#3wB!$&R$S:\!#3w7!#wE$:]f8!#3wF\O2Q!sR5!td&\Q9j!s/$ZQ9[!tdD4!tG%^!td8!#xG$:_f7!tdG^O2Q!sR5!td&`Q9i!s/$^Q9_!tdD!#3L%`!td7!#yI%:af6!tdG`O2Q!sR5!td&dQ9h!s/$bQ9c!tdD:!tG%b!td8!#zK$:cf5!tdGbO2Q!sR5!td&fQ9g!s/$2Q9eQ:@Q!#\x$d!sC&4EQ:d!$:c,!s$C!#|Q-g02L`S:e!$4N%M!$4NNJ!s1,!$4Y&!$4NH9B!s/'!$3^&9!$c|&!$3p49!$;H&9Y!s/']!s/'a!$;,ZK!$;,&:f!$;,$:gQ6mO2S:h!#cf$:hQ8!{T$!$#v/:eQ:gQ6nO2S:i!sO&i!sO>oO2S:j!sO&j!#QS$!sO8pO2S:k!sO&k!#Z|%!sO7qO2S:!'{-$Q:l!sx>rO2S:m!sO&m!sO>sO2S:n!sO&n!sO>tO2S:!&sE%:o!sO>uO2S:p!sO&p!v==71O2S:q!sO&qQ9D!sO;4O2S:r!sO&r!sO>7O2S:s!sO&s!sO>:O2S:t!sO&t!sO>;O2S:u!sO&u!sO><O2S:v!sO&v!sO>?O2S:w!sO&w!sO>BO2S:x!sO&x!sO>EO2S:!%H^%:y!sO=2~Q7EO1S:zO2S:{!sW&{!sW@:zO1S:|O2S:}!sW&}!sW'!$Bd+!s$CS:~eQ:~eg02MeS;0!y>$BQ8vg02NoS;1Q1CO2S;2Q8yQ!s4$Q6mQ8|O4S;3Q6BQ!s@0n!s@&4!s@4!zU$4S;5!s@4pQ1VO4S;6!s@4q!sZ&7!s@4r!s@&8!s@4s!s@&9!s@4t!s@&:!s@4u!u+&;!s@371Q9DO4S;<!s@44!s@&=!s@47!s@&>!s@4:!s@&?!s@4;!s@&@!s@4<!s@&A!s@4?!s@&B!s@4B!s@&C!s@4E!s@&D!s@3:z!s@&E!s@4|!s@&FQ4NQ;2O1S;G!#8#D!s$%S;HO2eQ;0!#:d~!#:d3!$9S0!$H4;G!$H4<G!$H4NG!$H4<G!$H4<G!$H4<G!$H4V!#;v%Q;H!$:L$!#j;+H!#<N-!%[B$Q30f0O5S;I!#3@$;IQ!+8u%;JpB!,Rx$E!siB!%?@%!sn%K!sn&K!#;h%S;!+-z$3S;M!sqE3!sl&N!sl&NQ1GQ3ZO1S;O!st%P!st'Q!$>#$;RO2!$PL$ON!st$f0O2Q;JepB0123Q8bQ;MQ;R!sJ%Pg!t;$!sJ%L!sJ/QQ4E!sJ%Qo!tZ$!sJ%P!sJ'!#CB&!u:2g02SHS;S!{=&O!{=OL!s1,!#B:%!{=J:N!s/'!t-':!$W&<:!#Bi&:_!s/'a!s/'c!#B{ZM!#B{&;T!#B{$;U!y`%3S;V!x&&V!y`&!y]9;SQ;U!yQ-3S;W!s_&W!yQ&!s_?3!sZ&X!sZ&XQ!y7%!sZ&!#;=&S;YeQ;Yeg02TNS;Z!wm&N!wmOK!s1,!#47&!#4+T!+{\%2!sA9q!sA=u!#4+K!+{n%!sn:|!sA<!#N[$!sA95!#4+S!y;-L!y;+[!#4@$!#9G130Q3\!s=5!+{w+!sY61Q;OO4Q!#9o&S;\O2eQ!xG~!xGE!#9M;H!#9M<H!#9MNH!#9M<H!#9M<H!#9M<H!#9MV!x3';\O2Q8bg02UXS;]!$la%NQ;UQ8yg02VaS;^Q28Q6}Q2;O4S;_O4S;`Q1EQ!sU3Q!sP&w!sP&aO4S;b!sP?}Q4gO4S;cO4S;d!#8Q%e!#;/%!~~$!%TZ2K!%D_&;f!%D_$;gO2S;hQ!%B#$;f!%B#$4{O2S;i!#^6'!#kL&!$1_6!$B32\O3!$Kw$;j!$KwCe!#~V-S;k!%>r\:D!$<]x!$&z$!%QS+;lQ!$Kv0!#c[D!%MA-4`!$Bw%7iQ!%L|%;m!#i?$;n!t2+o!#~FVS;p!#~I1Q3Xf2!#M>%!$+<+2O2f4O2!y7/f2Q3Vf3!y2&!y/&q!#~hHS;r!$+l'M!$+l%Q4o!s5&!$Rx$jp+03F!#~f0S;s!yu/!$>'5!$Ro;aQ;jO3S;t!$8p4;u!$H~=!$,h%4Q!%Xr$S;v!z-Z7nQ:<O7S;w!$7A]vO7S;x!sg[:!zuBi!zu$!%W:&S;yO7S;z!t<[;Q7qO7S;{!{^J!{R$;mQ!%TM'!%Hx';|!$DqZ!{R/!s+$!$97=!$/2&!$/$%!'64%;}!%Sf&Q4z!'EJ$;~O2S<0!$DU+f5O2S<1O2S<2!$DZ&f6Q7oO2S<3O2S<4Q1FQ7~!#5z$<5!|22!|>=!%SZ/!|J%!s+$!$:$+!$0@3MO2!$DI$!$+K%2sp!|f/!}'$!|k&!$+h%<S<!$0\2!#DZ'!%K+$;U!%SJ$<7!~F%<8O!%SM&<7!#8L+O2S<9eg02WhS<:!s\$}O2eQ28p-0g02XnS<;!#9~%;_O3g02YKS<<!#:G,g02ZPS<=!sL-S<>O4Q!sv%<>O2n01!+Us$20101eQ;`eQ8bQ;bQ;e!%hJ/!u;+5`O2S<?!$0%$!%N\&012FQ8bQ!s>$Q1i!#iV$!#qk`!$/2P7x!$/2_2SQ59!%W_%!$/:~!$/:Q!'@?[!'@-$5!%}X$!$/:G1Q82!+5l$!zk3vO2S<@!v;&!zh'@!%[]$!xo%e!yh&6w!z`+Q!z[,aO3Q!zV0Q!zQ,aO3S<A!zQ,A!zQ6b!zQ%dQ4EQ!$wH$;hQ;i!#<F'3!|D%S<BQ!'T7%2ZmS<C!t@+1cQ;gO1Q3:O4Q4gO3S<D!z]-!#;=B!%n>'_!$]9%Q!%ne7ZQ!#;V5!#BP,!#;3D!#:l[4b!$X<^;lQ;y!$LS^7q!sd/!t3:oQ;|!$We\!#9r/!wy5;}Q!%[z$;~!y,%7zQ<!+K/$f8Q<!$e2+1HQ7}O2Q<5!#B;3!#9/O!#8{$!#8fM:!#3G/8bQ<BQ<DQ1NQ4E!#3J3!#A_%!yF,!#?P?vQ4^Q7w!#3,%!vx;Q<Bf!'aW$Pi2[7!'Zh%!s7$[g02[m!}W,gQ3:Q!#DLC!#Cp,!{Ag!#BhD!#AtD!#AUQnQ:7O3S<E!#6f1!#AUpS<F!vb=}Q<0Q<2Q!#@c$2SQ7}Q2iO!'P^1!#@haS<GQ!#?|0!z6%g02]=g02]hS<H!#X7'3:!#Kb%!,UH&iO2S<Ig02^BS<J!#XI%<HQ8<!$]X$^g!#Xs+!sZ&!+Kb$!%x8'Q3:Q2i!+Kx&!sv$KO<!{]b!$ic$7!{]DI!{]'O4!{T%Q1=!~l&!#TK2L!#N?/<LQ8[!#`_$8[Q2SQ<LQ8<!-,s$<MO2O!&pc%If1g02_IS<N!s~:M!s~1O!#XM$f1O2S<PO2S<QQ1IQ<P!t3$OQ<MO2S<RO2S<S!#4h$!sG22i!tL%S<Tg02`0S<UQ<QQ<S!sO31Cf0!zD$3Q2iO1S<VO2S<WO2g02`YS<X!s]$QQ3ep-0Q<QO2Q1K!s1%Q<QO3eO3Q<J!zn'I!sv/!s4$!#hq$a?!$[T$0O2O1i2\1y!sJ$\!sP%S<YQ<PQ<P!xn&<PO2Q<RQ<Wg02a]S<Z!{y0!s%%2S!t:0!s18!sJ$Q1C!s~%g02bC!ta+bfQ2S!ta&4O2i2]1m!s]$]i2^1n!s1$^S<[!w5$O!th'O!uv$!s1%Q<OO3eQ<MQ<Vg02c!{_'!s%%8<!{e$!tf8;!{f'8<!,&d$!s>&!{k%<KO<S<\OBO<O6f0O4Q<TQ4JQ4LQ4AQ4CQ4GQ4HQ!'ts$1aO2S<]Q4BQ4D!w9$!%F-$!~l/S<^!'s{%!'tK$1a!'tK+!tH$GS<_!'tE/!sh0!sF$`!t>&4<O2S<aQ!'v$'4!&BU%1HQ4=!tF3b!tF04<!tF5c!tF0!sh0!sF$dQ4I!+/m1<e!#EW&!+1\'!s7'i!s1+4!#=U1S<f!u8&2OO2S<g!u8,2O!u8,!#6R1S<h!u802O!u85i!u81{!u83jQ4I!+/P1<!'q;%!+0P-!'wz'48!tR3l!#SF<!s%$!$|<8L!$|<+[!#Em?!sU%KO2Q!&4^?!#aG/!#ZW$}f6!s1&:6f4!$|Q%6!|_$!$lH]!#=-D!#`71:>!#`7%!#`4$<m!#aF/!#Y|C8?!sw&<mQ:7!&-h'!#c3x:9!$cI+2X!$aO'Q::!t>]bQ:;!#e1~!$z]L!#]g-!#JN\=!#JN1!wDn0Q!%%6F;O6!#KvD7j!ypHr!v,+!#De&!#Di[Yi2_4__x!+fG$_!s+$!#D}7n!#37A!#?j,f0Q3Vf4!#?e0of1O2!$Y}$2SQ<o!#?5'!#SV&Wf6O2!$|q$EQ:5f9O!#i92!%3N$!$}5+Ef<!s6$!$dZ'!so%Uf7O2f>!s7'f6!$}n'Q2Sf6Q4?!#A|%!#Fa6!s+5!#Fs<!$}q$_!#G#<pf0Q44Q80Q4oQ46!#7A'p+03Z!#vf$!#9}'!#B{$>O2p,1Sf<p!,xw%37p+03S!#O6$!+E%$O@!#Mg&`!+0@$2!$Gs$`i2a!s7&!#EJ$ai2b!s7&5!s7$bi2c!s7&!#Hg$ci2d!s7&7!s7$di2e!s7&!$uI$ei2f!s7&!%6N$fi2g!s7%3!#F`$gi2h!s7&!%nr$hi2i!s7&!%nN$ii2j!s7&!tx%ji2k3Hx!sf%kO2i2l2Hx!z$$l!#@E$O8!$,>&<9!s+$!#Y\%Q!#YW0<8O1g02coQ1dQ6!&:k$!$s2$g!'RR$e!#[J16}O4!#[r4c!#[r=cO3S<q!#[r+q!#[r5de!$/A'g02dOS<r!tC0BQ8v!sv%O2S<sQ;_Q6BQ<sQ;a!s/'cQ4NQ<s!%YI&S<tO4eQ!sn-!$0&~!$0&3M!s/'R!s/'!%`7&!$0&5\!s/'^!s/'`!s/'b!#|LP!$/n$Q<t!vf$eYp,2fxQ1Yg02ffS<uQ6kg02h7S<v!t0$?Q8wO1Q8QQ8wQ7!#}~&!s<15!s<88!s<8=!s<8@!s<8C!s<8F!#@v$!s<&O!%lk1S<wQ8zQ;HQ<tp+03P!vF%!x6CM!s1,!xA'!$'&TJ!$'&<J!$'&<J!$'&NJ!$'&<J!$'&<J!$'&<J!$'&PS<xQ6N!$0L-N!$0L%Q6QQ1]!&rm%OQ1_g02i?Q7!u<$8wQ6U!#VH$!s4%!s=,v!sF-9!sF+6UQ3:!s40I!s40J!s40K!s~,2!s/'5!sF,6W!sT/6X!s4,xQ6{Q8pO2!sE-Z!sE+8r!s=-\!sj0]!s40^!tN,8!s/'=!s/'@!s/'C!s/'F!sa-d!so0e!s40f!s40g!s40h!s40i!s40j!s40k!s40lO1Q4N!|I%3!s$aS<y!%j9$jIS<zg02kPQ!&b%$3:!%ig$4NQ<zO1O3S<{Q2~Q:|!tZ%;2Q!$NJ'!$N9'!$N$'!$Mo'!$M^'!$MM'!$M<'!$M''!$Lr'!$La'!$LP'!$L?'!$L-'!$Ku'!$Kd'!$KS'!$KB'!$K1'!$Jx';F!s/&!$8`-9D!$8`<!sB73!s=:9!s=9:!s=9I!s=9J!s=9K!s=9L!s=86V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=%!$S+L!s$c!tP$^Q6}!s/'w!s8,4NQ;^!#3:$|!sR'!#Ca$;^O2S<}!u/$^!s]'}!#3m%}O1O3Q<|!sU&!s%&wQ1CO2S<~Q;1O2S=0Q8wO2S=1Q8yQ!s4$Q8yQ!sE$Q8y!sV%!&l9$O4!&6g$7F!vO%!sYE]!sY+C!sYK[!sY+@!sYKY!sY+=!sYKW!sY+8!sYKU!sY+5!sYKR!sY+2!wY%=!#Bz3O9S=2Q8aQ3e!$`>$lWS=3Q4P!&1;$2S=4!t4$!s9+Q!sU$O4S=5!#f?$=4g02maQ1YQ<uQ6kQ4gQ<vQ<wg02ncQ1]!#D&$g0300S=6Q1CQ<xO2Q<tO5Q!&2K&8Q=5O3dQ4hg030PS=7Q16!,j%$6f1!'$5%KQ16f2O1f1f0!&<Y'5Tf3f2O2!s/%1O2O3S=8!#Q}$!sI,2f1!sI%2f!'1R%!ss$3O1!sA$!'1#%S=9Q=!+oG$6f4O1!t$$!sB&g030nf2!tJ%f0n20!#L}&12!s-%0i2m2b!#hO$mi2n2b!+US$!#iw%Q!uJ4=9pB112m!s+$!,`i$^f0Q1<Q1^Q1cQ1]O1S=:!#r?&]!#jO'!#D[%^!$tE'=:O2O3dO4i2o1HpB212of4f3!t~&L!'8H,Eg031RS=;!#Mq%Q!#MqNN!s1,!#Hl&!#HaTK!#Ha<K!#Ha<K!#HaNK!#Ha<K!#Ha<K!#Ha<K!&<-W!#H`+O!#H`+O4S=<g032XQ=2O1S==!{4%EQ27!#UD%!0Jl$33]g034fQ8zg035oO2Q==!tS$2;O3S=>!&5U'!{E%S=?!t|&S!'9<4!xg%73S=@!#Sb%PQ=<Q=2O4!'>@4Q!#JQ%P!'>@00!&11%!u5$88!u5&AO2O1g039;S=BQ=<!s_$g03:C!sG&CO3!'>r%O!#\o%!':S$!zS/Q!zN+R!zNOO!s1,!zY'!zNO8f!x[8L!$YL<L!$YLNL!$YL<L!$YL<L!$YL<L!$YLaP!zD1DQ!z:0!yg+!y^+T!y^8Q!yY+QQ=D!yY:!+O/%3Q!yY:DQ!yO%Q=BQ=D!ss&!y@9!'F5IT!t@&S!si$S=E!'F80Mf!'F8~!'F8+Of!'F8,R!w<%+03Q!'F8?N!&@z$=F!&Ae/r!sD,qO2S=G!sD0v!sD,uO2S=H!sD0y!sD,xO2S=I!sD0}!sD,|O2S=J!sD/!'FG'N!'Mz$=!&CK/!'FJ'N!'FJ$=L!'FJ:V!#4C$MO!+%'W!~t1T!~tOQ!s1,!#\Y'!~tN=F!}32=G!s73H!~`D=I!sZ3J!s73K!s73L!~8]R!~81N!~8=!wV3!~/0SQ=N!~//!|S-!}p+N!}p/N!s\&!}p3!x'0U!x'OR!s1,!x6'!#?ITO!$jQ<O!#8'<O!#8'NO!#8'<O!#8'<O!#8'<O!#8'aS!xq1OQ==f1!xq5!}U+W!#8'ATQ=O!#8'9U!#6i%T!'Ux1!y9'O!y9/O!ss&!y91!#7{IX!t8&W!#7{%P!#7{0Q!#7{~!#7{,S!#7{-V!uG$!u~$!#7{?R!#7{%Q!#7{7R!#7{%R!#7{7R!#7{%S!#7{7R!#7{%T!#7{7R!#7{%U!#7{7R!#7{%V!#7{7R!#7{%W!#7{:Z!#7{$X!#7{W!~p+W!~pOT!s1,!sN&!~pVQ!~p=Q!~p=Q!~pOQ!~p=Q!~p=Q!~p=Q!~pbU!~p/Q==f3!~m51Lf6f1O2Q!xA3!~j0W!w~&X!w~OU!s1,!x1'!#<uOQ!#;f2R!s73S!w`D=T!sZ3U!s73V!s73W!w8]V!#7&0Y!#<:/!#4j+4!#6#&Y!#6#-!w0&!#6#3!ww47!$,&$!y:$[!#7lAX!x$&Y!x$OV!s1,!x3'!}$US!}$=S!}$=S!}$OS!}$=S!}$=S!}$=S!}$bW!xn1Z!#<-9Y!#:t%X!#<-05!y,'Z!y,/Z!sP%!y,0!#<+I\!t6&[!#<+%[!#<+0U!#<+~!#<+,W!#<+-!uE%!u|$!#<+?V!#<+%\!#<+7V!#<+%]!#<+7V!#<+%^!#<+7V!#<+%_!#<+7V!#<+%`!#<+7V!#<+%a!#<+7V!#<+%b!#<+:^f!'lMZ!~a29!~a-]!~aB[!~a&\!~aOY!s1,!&g]%!#7cP\!#6T2]!s73^!#7cD_!sZ3`!s73a!s73b!}s]Z!}s1c!#7c/!|I,8!}\'c!}\/c!w0%!}\2!wL-\!wL&]!wLOZ!s1,!wW'!#7/TW!#7/<W!#7/<W!#7/NW!#7/<W!#7/<W!#7/<W!#7/a[!x:1d!#7/9!$/B&\!#7/09!xQ'd!xQ/d!sP%!xQ-!#7,I`!t4&_!#7,%e!#7,0Y!#7,~!#7,,[!#7,-!um%!uz$!#7,?Z!#7,%f!#7,7Z!#7,%g!#7,7Z!#7,%h!#7,7Z!#7,%i!#7,7Z!#7,%j!#7,7Z!#7,%k!#7,7Z!#7,%l!#7,:b!#7,[!~,+^!~,&_!~,O\!s1,[!sX'!~,TY!~,=Y!~,=Y!~,OY!~,=Y!~,=Y!~,=Y!~,b]!#L80!#7>,!|Z,<!&}$/`!w^O]!s1,!wi'!#;3O!#m]2=g!s73h!w@D=i!sZ3j!s73k!s73l!vp]^!#5w0m!#5?-m!{?%!#5?/!#5&2a!#5&%`!#5&%n!wN+=Q1c!xk0aQ8]!|_$1g03;GS=o!s_&c!$kB3]!$R[-!sV$<JS=pQ!+9O$^!#}P$!t`$S=q!$fM+!xy%!tQ2!xy+a!xyO^!s1,!y+'!}YU[!}Y=[!}Y=[!}YO[!}Y=[!}Y=[!}Y=[!}Yb_!yg1rQ7H!yg+r!x_%<{!yg>!,&z%3!,&z$S=s!x<+>!yg3b!yg$S=tO2O1S=uQ!yh%a!yh7^!yh1Q!yc+!'i&$=v!t_&!#8Z$ef0O1Q=qg03=GS=wQ1=Q=uQ1=!t~5c!t~&b!t~&x!t~+?f0!t`&b!t`7_!t`;`!t`%y!t`+012Vf0Q=tg03=cS=zQ=tO1O6!{W'!vA/=tQ!uB+Q!u/%!vK%c!vK$!u98d!u9&!0gp$S={!sv+@!u9+c!u97`!$]:/=|!u</aO2S=}O3S=~!u?2p!#?X&V!u9,!vT-!sE$Q!uu+g03>jS>0!#B?F!,%L%3!,%L53!,%L~!,%L,3!,%L-3dp+03b!v^$!#B<?!,%L$S>1!#B<7!,%O$S>!+?^8!,%R$S>3!#B<7!,%U$S>4!#B<7!,%X$S>5!#B<7!,%[$S>6!#B<7!,%^$S>7!#B<:!,%aWf@Q>0!xQ>e!xQ&d!xQ1Ap+03^!xQ~!xQ/`!xQ/cp+03a!xV$!xQ+!w'%LfA!'?1$>8Q1!#F>/!sA%m!#Th'!,:S$S>9O3S>:!sN3q!sN/!xw$;O3S><!sN3u!sN/!y%$=O3S>>!sN3x!sN/!y3$?O3S>@!sN3|!sN/!y=$AO3S>B!sN220!sN-!yG%CO3S>!v%325!sN/!yQ$EO3S>F!yT01LfC!#Wz,g!yZOQ=~Q8b!#3Y&!#4t,p+03]Q!#47'!y4~!#Ag$~!y5,!~[$`!y:$O4ODS>G!v50@!y8&H!y8$S>I!|w->!uz&!0v@$S>JO3S>K!sG-?!sG,!y,$LO3S>M!sG-@!sG,!x~$NO3S>O!sG-A!sG,!xw$PO3S>Q!sG-B!sG,!xp$RO3S>S!sG-C!sG+!xi%TO3S>U!sG-D!sG,!xb$VO3S>W!xb3B!xb-!0w,5S>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2S>^O2S>_O2S>`O2f0Q8bQ>GQ>`g03?!xW1!,^7&!x]5ra!xb/HH!xgQ!$mw$+03_p!~s'!xi-!s'$Q=|p+03Ug03@YQ!s@%cQ=|Q=}p!'cP$!%4Q:a!#<V/>a!%4Q1>aQ8<Q=6Q1@!#<n+b!|$$1!|-&+02^f1Q=wQ;1!sP3c!t%$;1!tK:c!tK1b!#Ba$f2O2S>cO2S>dQ1IQ>c!tX$b!%/f'!}M+^f0Q3:g03B0S>e!tB-6!t?:b!t?1f!%3C$!%58'>fQ!%7/&Q!%6{$!tP2<MO2S>gO2S>h!#_c$!sG2!%6H'>iQ<UQ>dQ>h!sk4VO2S>jO2Q<X!sH$d!%6-%>dO!%6-&!s=$!%6-B<YQ>cQ>c!$HL%>cO2Q>gQ>jQ!%5Z^<[Q>bQ>b!s|'bO!$IJ&!s=$!%4s'Q!%3{/>i!%3{5<]Q<^Q<_Q<`Q<aQ<bQ<cQ<dQ<eQ<fQ<gQ<hQ<iQ<jQ<kQ<lQ<nQ!$w@>4!&^R$!$w@2?!$w@-!{a$Mp+03i!$w@6!$w5$!$w&$!$vw$!$vl$!$va$!$vV$!$vK$!$v@$!$v5$!$v&$!$uw$!$up$!s+$l!zE&!$up%!&AN%;pQ!%dp,!1%x$O2S>k!%ds%!1'H$+03?p+03[!%ds1>lQ3mQ;1Q3:!|F$F!}<+!/<0%!%39$012^!t>&<FQ<G!%\[6bO2S>m!%\^6!tQ'1[!tV,!%\^&!t\/!tM&=|!{_&n!tL$e!~D'}O2S>oQ!}0+aO2S>pO6S>qO8g03CAQ2!wQ$!#4g$!#4>+BQ>lQ>q!u`02bQ2M!u`-!#IJ$^g03DP!}x$2TQ!$ZC$!{4$O2S>rQ!'Qt$1CQ2PQ2O!$Vr$!s=0!+3j$!'Il'!'Ic&2Q4<!$Vm$>r!%4f%!u[$!%Z$/!#T~$4Og03E_S>sQ7b!%5^,bQ7`!%5V%!%ow7!%ob[;l!%ob1!%58?`Q4^Q!%n$'!%m{O!%mo-!%'R,1O2S>t!%m~$F!%+B$!'&v%f2!#Pf/!%[N4!%m^%f0Q>k!{Q0[!%GR%!yn,!xA$=|O2S>ueQ>ue!%Y58!%9t$!wB6!s/%^!wK$!wM?!%9}3!+GI+9}!%9n]:1!%X3G!+B9,!x6@!%PB%!%2]'!'>'U!s+$!%Ws4Ef3!x6$!#<D$vO2Q!'0?$Ff3!%0l'!%xy$q!%AH$:?O!%s-@!'=T/!#4#$>!0q}%!xb0!#3X%7!#3X2>nQ4nO2e!s2&2UO2eO7!~_&!#3r$3eQ>oQ>pO6O9!#5=%!uE%!%OI2!|t\:GQ7jO7S>!%VG+>w!w;I!|D,:I!&vY&Q>tQ>v!{y7f!+AN+b!{q%!&SS6!uTr!+;zDQ8?!%A'+O7S>!%X}+>x!u~S!+;x%f!$]g$!%^x$:F!v+9!'&g/cp+03Z!v0Z!uW?;nQ88!%C/%:W!%D$&7Q7iO3!+J|,!u[MKQ!#9E$!%;J&1!#5a-!s?,7O2!'9w%!#E~$3!xy2!|/'O!'}f/!#BI$!#<1%!t:%p!#IR'O3eOSQ8bQ>IQ>_g03FKS>yQ1=Q>H!#hS/d!#hSNa!s1,!%22%!#hSO>JO2S>z!s:1LO2S>{!s:1NO2S>|!s:&!#h>:>PO2S>}!s:1RO2S>~!s:1TO2S?0!s:1VO2S?1!#gzZb!#gz/?2g03FiS?3Q<yQ1!#LW%Q1jf<Q1b!%\w%=Q1jO2S?4O6Q>I!+%8$Q1j!s+$KQ1=f0Q1j!#br&Q?4!#QA&j!s=$eQ>8f0O6i2p1A!xm$p!xK$KQ>^Q!xF%2>!xF&?2Q!tX&m!tX'cQ>zO1S?5!26/$!t`'?5!#Ld$!#U5&?!#ez,!#iP&>9!si%=!#Rz,!#UV$?6!+-C'Vf0Q>9Q=zQ>9O1O6Q>:!uX&>1!uX0L!y\%!th$!ub'!tZ%>1!{'&!sZ$>1O3eQ!t0$!#Fh$p!uk-MQ>]!uk'?!uk4q!uk-{O1S?7!284$!uk+7!uk/?Q?7!uk6;!uk7qO2S?8!uk1;!uk$;!uk%<!uk'2!uk8q!uk52!uk,2Q>2!uk$8!uk8OQ>\!uk'@!uk4u!uk-|O1S?9!2:9$!uk+9!uk/@Q?9!uk6=!uk7uO2S?:!uk1=!uk$=!uk%>!uk'3!uk8u!uk53!uk,3Q>3!uk$:!uk8QQ>[!uk'A!uk4x!uk-}O1S?;!2<A$!uk+;!uk/AQ?;!uk6?!uk7xO2S?<!uk1?!uk$?!uk%@!uk'4!uk8x!uk54!uk,4Q>4!uk$<!uk8SQ>Z!uk'B!uk4|!uk-~O1S?=!2>F$!uk+=!uk/BQ?=!uk6A!uk7|O2S?>!uk1A!uk$A!uk%B!uk'5!uk8|!uk55!uk,5Q>5!uk$>!uk8UQ>Y!uk'C!uk3!#e:%!uk$?0O1S??!2@S$!uk+?!uk/CQ??!uk6C!uk620O2S?@!uk1C!uk$C!uk%D!uk'6!uk7!th$!uk26!uk,6Q>6!uk$@!uk8WQ>X!uk'D!uk45!uk-1O1S?A!2BP$!uk+A!uk/DQ?A!uk6E!uk75O2S?B!uk1E!uk$E!uk%F!uk'7!uk85!uk57!uk,7Q>7!uk$B!uk427Q2<f:f1g03Gnf1Q6BQ27Q1b!s/'m!s/'q!s/&5J!s8'u!s/'x!s/'|!s/&20!s/'5Q4NQ27!%>m6Q2:Q4hf0O5O2i2q2Hr!u7$q!s+$0O!&s:9i2r3Hms!u5$r!s+%i2s4__r!#[C$!+TN$ri2t4Hinv!s4$t!%l`$n211100001012!s/$0!#^n$oi2u3Hf!tN%u!sSEv2H!#Nq$v!sRC!s+$2!sL'0!sL-123000i2w1!#]?$wi2x4Hso!#]%$xi2y3Hf!#]l$yi2z3Hv!s3%zi2{5Hpin!uy%{i2|4Hsc!%TX$|!s+$=i2}3U2!#Eq$}i2~3U2!%UO$~i303U2!sS$30i313U19!s3$1i323U18!s3$2i332U!s?%3i342U!s>%4i353C22pB0135i363C21!s3$6!vSD373C2!s3$37!sSE83C19!sS$8!sSE93C18!sS$9!sSE:2C!t#%:!sRE;2C!s~%;!sR=i3<2P!v0%<i3=2P!sX%=!xb7!t+1>3P14!sS$>!sSE?3P1!t4%?!tZ?@3HfP!sM$@i3A3HfS!s3$A!t/+0!t/;B3_H!we%B!t\EC3HFf!sS$C!sSED2_H!sR$D!sR?2!sR$E4RODF!z'$Ei3F4RODS!s4$Fi3G4Hstp!s4$Gi3H5Hsda!w3%Hi3I4Hsda!s4$I!v?+!uc6213Ii3J4Hdo!sb%Ji3K3Hd!}`$3K!vF?213Ki3L3Ht!}h$3Li3M2H!s2%Mi3N3Htm!s3$Ni3O4Htt'!s4$Oi3P4HS8!s4%Pi3Q4Hsp!s4%Qi3R3Cml!tK$Ri3S6Celems!s6$S!w{ET5Cbase!sU$T!wPEU3Cex!sS$U!sSEV3Cst!sS$V!sS=i3W1a!uA$W!x1$!#9S$!#5M$!/PH%!xcA3!%i;$8i3X5Csta!t@%X!uqEY4Cop!sT%Y!uCEZ3Chm!sS$Z!sSE[3Ch!wY%[!sSE\3CBC!sS$\!sSE]3CD!}U%]!zc+!sS<^3CH!sS%^!sSC!s+$9!tNC!s+$:!x;?_1C!w[$_i3`3_H!#8&$`i3a2M!tX%a!uZEb2M!#3{$b!t^G!#3tD!sL$D!uRH;!sLH<!sLH=!w:?!zv'3Di3c2HD!s2$c!v:Ed4HPB'!sT$d!sTEe3HS!sS%e!w{?f3HL!#3U$fi3g2MF!sY$gi3h3HAG!s3$h!sf+!|^<i3HR!{-%i!v>HA!v>=i3j3HLh!ss$j!sS$@!tNEk2H!tM%k!sR?212>i3l3Hrq!sS$li3m2P!zf%!&1?$?i3n2Hk!s8$ni3o2HX!s2$oi3p2H!v:%p!s+$ci3q3ra!so%qi3r5regs!t_$3ri3s2m!s~%si3t2k!wO%ti3u1v!s1$ui3v1!u[%!#E<$]i3w4reg!#7d$wo").
Qed.

Goal True. idtac "q_x OK". exact I. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma loop_S_sel : forall f h v k j, j <= HL ->
  pqdownheap_loop (Datatypes.S f) (W h) t v k j =
    if smal v (arr_get h (sel h j)) then (W h, k)
    else pqdownheap_loop f (W (arr_set h k (arr_get h (sel h j)))) t v (sel h j) (sel h j * 2).
Proof using S.
  intros f h v k j Hj. rewrite pqdownheap_loop_S. autorewrite with btupd.
  replace (j <=? HL) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  autorewrite with btupd. rewrite !smaller_W. unfold BuildTree6u_pq.sel.
  destruct ((j <? HL) && smal (arr_get h (j + 1)) (arr_get h j)).
  - destruct (smal v (arr_get h (j + 1))); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
  - destruct (smal v (arr_get h j)); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
Qed.

Lemma q_inner : forall fuel regs m1 m h v j k regs0,
  DI m1 m h -> PQF m regs0 -> QH regs v j k HL -> 1 <= k -> j = k * 2 -> j <= HL -> 0 <= v < tsize t ->
  HL < j * 2 ^ Z.of_nat fuel ->
  let '(s', k') := pqdownheap_loop fuel (W h) t v k j in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_pqdownheap + 0xc4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_pqdownheap + 0x238)) : word) m' s6u_rom)
    /\ DI m1 m' (ds_heap s') /\ PQF m' regs0
    /\ QX R v k' /\ 1 <= k' <= HL
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof using Hhl Hsp LDP LFC RDP RFC.
  induction fuel as [|f IH]; intros regs m1 m h v j k regs0 HD HF HRg Hk Hjk Hj Hv Hfuel.
  - exfalso. change (2 ^ Z.of_nat 0) with 1 in Hfuel. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia.
    rewrite loop_S_sel by lia.
    pose proof (sel_range h j ltac:(lia)) as Hsel.
    destruct (q_h regs m h v j k m1 HD HRg Hk Hjk Hj Hv) as (R1 & Hms1 & HM1 & Hfr1).
    pose proof (q_m R1 m h v j k (sel h j) m1 regs0 HD HF HM1 ltac:(lia) ltac:(lia) ltac:(lia) Hv) as HB.
    destruct (smal v (arr_get h (sel h j))).
    + destruct HB as (R2 & Hms2 & HX2 & Hfr2). autorewrite with btupd.
      exists R2, m. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HD|]. split; [exact HF|]. split; [exact HX2|]. split; [lia|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (Z.leb_spec (sel h j * 2) HL) as [C4|C4].
      * destruct HB as (R2 & m2 & Hms2 & HD2 & HF2 & HR2 & Hfr2).
        specialize (IH R2 m1 m2 (arr_set h k (arr_get h (sel h j))) v (sel h j * 2) (sel h j) regs0
                       HD2 HF2 HR2 ltac:(lia) ltac:(lia) C4 Hv ltac:(nia)).
        destruct (pqdownheap_loop f _ t v (sel h j) (sel h j * 2)) as [s' k'].
        destruct IH as (R3 & m3 & Hms3 & HD3 & HF3 & HX3 & Hk3 & Hfr3).
        exists R3, m3. split.
        { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
        split; [exact HD3|]. split; [exact HF3|]. split; [exact HX3|]. split; [exact Hk3|].
        intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
      * destruct HB as (R2 & m2 & Hms2 & HD2 & HF2 & HX2 & Hfr2).
        rewrite pqdownheap_loop_out by (autorewrite with btupd; lia). autorewrite with btupd.
        exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HD2|]. split; [exact HF2|]. split; [exact HX2|]. split; [lia|].
        intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "q_inner OK". exact I. Qed.

(* [comment removed for export] *)
Theorem pq_run : forall regs m1 m h k (raq : word),
  DI m1 m h -> 1 <= k <= HL ->
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw k -> getr regs 2 = zw SP ->
  getr regs 1 = raq -> ret_ok raq ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_pqdownheap) : word) m s6u_rom) (mkst R raq m' s6u_rom)
    /\ DI m1 m' (ds_heap (pqdownheap (W h) t k))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r PQ_CLOB = false -> getr R r = getr regs r).
Proof using HLb HS8 Hhl Hsp LDP LFC RDP RFC.
  intros regs m1 m h k raq HD Hk P10 P11 P12 P2 P1 Hrq.
  pose proof HD as (_ & HPQ & HLh).
  assert (Rv : 0 <= arr_get h k < tsize t) by (apply HPQ; lia).
  assert (FIN : forall R : bvmap 5 word,
            getr R 2 = zw SP ->
            getr R 8 = getr regs 8 -> getr R 9 = getr regs 9 -> getr R 18 = getr regs 18 -> getr R 19 = getr regs 19 ->
            getr R 20 = getr regs 20 -> getr R 21 = getr regs 21 -> getr R 22 = getr regs 22 ->
            (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r) ->
            forall r : reg, reg_in r PQ_CLOB = false -> getr R r = getr regs r).
  { intros R W2 W8 W9 W18 W19 W20 W21 W22 Hfr.
    apply (frame_fix R regs 2%bv); [rewrite W2, P2; reflexivity|].
    apply (frame_fix R regs 8%bv); [exact W8|]. apply (frame_fix R regs 9%bv); [exact W9|].
    apply (frame_fix R regs 18%bv); [exact W18|]. apply (frame_fix R regs 19%bv); [exact W19|].
    apply (frame_fix R regs 20%bv); [exact W20|]. apply (frame_fix R regs 21%bv); [exact W21|].
    apply (frame_fix R regs 22%bv); [exact W22|].
    intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity. }
  destruct (q_pro regs m1 m h k HD Hk P10 P11 P12 P2) as (R1 & m2 & Hms1 & HD1 & HF1 & HX1 & Hfr1).
  unfold pqdownheap. autorewrite with btupd. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  destruct (Z.ltb_spec HL (k * 2)) as [Ck|Ck].
  - rewrite pqdownheap_loop_out by (autorewrite with btupd; lia).
    rewrite heap_set_shape, ds_heap_set_heap. autorewrite with btupd.
    destruct (q_x R1 m2 h (arr_get h k) k m1 regs raq HD1 HF1 HX1 Hk Rv ltac:(rewrite (Hfr1 1%bv eq_refl); exact P1) Hrq)
      as (R2 & m3 & Hms2 & HD2 & W2 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & Hfr2).
    exists R2, m3. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HD2|]. split; [exact W2|].
    apply FIN; try assumption. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - pose proof (q_inner 32 R1 m1 m2 h (arr_get h k) (k * 2) k regs HD1 HF1 HX1 ltac:(lia) eq_refl ltac:(lia) Rv
                  ltac:(change (2 ^ Z.of_nat 32) with 4294967296; lia)) as HI.
    destruct (pqdownheap_loop 32 (W h) t (arr_get h k) k (k * 2)) as [s' k'] eqn:EL.
    destruct HI as (R2 & m3 & Hms2 & HD2 & HF2 & HX2 & Hk2 & Hfr2).
    rewrite heap_set_shape, ds_heap_set_heap.
    destruct (q_x R2 m3 (ds_heap s') (arr_get h k) k' m1 regs raq HD2 HF2 HX2 Hk2 Rv
                ltac:(rewrite (Hfr2 1%bv eq_refl), (Hfr1 1%bv eq_refl); exact P1) Hrq)
      as (R3 & m4 & Hms3 & HD3 & W2 & W8 & W9 & W18 & W19 & W20 & W21 & W22 & Hfr3).
    exists R3, m4. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HD3|]. split; [exact W2|].
    apply FIN; try assumption. intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "pq_run OK". exact I. Qed.

End Pq.
End Walk.
End FXG.
