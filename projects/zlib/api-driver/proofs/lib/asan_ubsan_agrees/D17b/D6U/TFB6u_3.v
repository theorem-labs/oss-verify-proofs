                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1 TFB6u_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6u_3 () := KReplay.lz_vm "#$gMC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C!tR[4D17b3D6U7TFB6u_12FI!ssnKRC9!ssZ2E16MemRel4cell!tce6Segs6u8s6u_segsC56Stdlib6ZArith6BinInt1Z3add!u,_8DSLayout6p_strm!{Y>Z!zg/!yw23nat!sEC1!z]25Logic3and00!uV<2le!ur=opp!sC=pow!s|>t!vS_7BitsLib2BR!xYe:TreesRod6uAtrees_rod_clear6u!zPf9!s7$_out!|:m3GFB!tif6mapped!x2=subC!yK8not!yd82eq00K!#5]B2!sb:x00I8!uLZ6CatSim6msteps00C!so[8PropExec4mkstK!#8DC1K!uC74True01!#48k7s6u_rom!#9Y;4bool!~#>3eqb!v2fgetr!z8_:SymEx2Expr2zwC<!{xj33FXG4Walk2DR!uz=mul!#6_?1!t_v5DMASK!vR_9!vR%Tac6reg_in!|o<4lis!#8V>!sF%1K!y[A2!#7Bf3BRH!#;_g8dsl_SIZE!sth=p_pending_buf!#468or00!#6\e;sub_franges!vpg6BR_out!u}h;dsl_scalars!swh:dsl_arraysC!#Fbj9TreeM!s0$tree_len!t{i9dsl!xu$A!w^g8BR_cell!uom!#IS/:ds!zq'!t/y9ds_bi_buf!t-y;!t-%valid!|ef5!w2q6ZIface7arr_get!uyy>!x2,!w-$!z4_!{{$em9!|{%_fcK!u%x7!}%$id!#@R]!~-=4toff!s~v5tsizeC!v/~fc!x'odl!tz~_dl!y1~_id02!t-~_id03!#CP;>pow_pos_nonnegI!#HQ<!#G8<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uV$!#['=!#B;$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#G$>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#S7:!#H^B1!t:A=!t:0C!yw<4find!#T}78eq_ind_r!#4<x?ds_dyn_l!#4D%!t4~yn_d!t4~te=ds_bl_!t2c!#P=,rApi6u;TFB_FRAME6u!s|e!#]j$!t#$:call_frame!t|m6ubt_S8!#6Y;6modulo!t?s1!swm7ubt_pb!sxn8ubt_win1!#RThp_window!tom9ubt_strm1!szv8!szg!#cc$8fbh!sz$!tunfb!sx$!|j^!~t@<cs_data_typ!#EUzds!v3%!#MX^SymAux8cell_mo!#fw<6of_nat!sF<7mod_mod!#@z?1!#@\E7!#=iD7!#Cc75Fals!#Cd>=mod_pos_b!#<j$!#>UF5!#]Gl!wq$!#gb?;bv_unsigne!vfA3!vfF8!sJF5!u{I!#HC<8eqb_spec!#Dg;7reflect!#lr-5Lists7ListDef6Forall02I!{-bEx28sidecond!#`=a!st'c_deno!#_G_!#f%+3mkEC!vF;3app!t5i6NoVa!#X]]!#sa4tfF!uxjF0'K!xTo5!st_!#n7,4e!#Jl$!tjo1K!$-V?5Instr;branch_!sX&!uDo!tNU2!tNp;!stp<!#tXd3rdn!#z#C1!$3T:?!s<26BvBase=bytes_le_to_Z!#cSe<cell_read_!#<]=9mod_small!#=$<add_0_!#wBked!spj6szwrap!#Q-75proj2!#vru@!tC%32_u64_is2!#:,B1!#97e9scs!#98n=!tj%_of_rev!#V<73a!#3Os3!u3i7pins_ok!#\R<prod00I!u2o!$,P<!t<%1C!xu:3nth!#AxE!#Bh6!#a^:2!#BLC5Psatz06!sOK2!tLN!#HJF6!#HJD4!vO,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!$8m<;le_preorder!y]<:comparison!xm>!sL/2!#5yjvv!|9i8vb_goals!u[<3nat!$BV]!#Pf2;LmatchModel8pb_range!#_{~!#a1&fc!#_{~!#_{$!t2n8TreesTab>bl_!zE$!#P[$!yWj3vf1!yXjf!yX&!#7birg!su$!#Nae6regi!}Q$!srm!#=Bf7flat_ok!#N`<s!xVa!u&'sok!t5@fs!#>li8!w{&!xrj;symex!#nw$!$<TvdC!y$f9sym!$Qj%!#A;p8!$=|?3!|#gsentry!#A7`!u}5!#XWf3run!y[j!uZ$!ti%!{i<6length!$Vr=N00!#_1@5bv_eq!~ugregs_ok!~Xh_reg!#78jchang!#NR`!st-sr_pi!$;R`!u\&5sr_i!#6#ginv!w?i4s_pc!snf9mem!#O5d!vF+_log!{+A4BvWf!#~c9x!#L&-!#}P1tra!x:h6s!$:`$!#H^:4lxor!z@i:!$KN$_!$Uv:6!$#w$!#V3<!v+99False_ind".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : FBHu F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6u := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6u := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6u := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := fbh_ub _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME6u <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Local Abbreviation GFB := (TFB6u_1.GFB S p PBL sp).
Local Abbreviation FI := (TFB6u_1.FI F mem0 mem S p PBL sp).
Local Abbreviation KR := (TFB6u_1.KR S sp last).
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv.
Local Abbreviation KPN := TFB6u_1.KPN.
Local Abbreviation KRW := (TFB6u_1.KRW S sp last).
Local Abbreviation KPW := TFB6u_1.KPW.
Local Abbreviation KR_W := (TFB6u_1.KR_W S sp last).
Local Abbreviation HS8 := (TFB6u_1.HS8 F mem0 mem S p PBL ds ra sp buf bufp len last HH).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [TFB6u_1.tfF].

(* [comment removed for export] *)
Local Ltac fb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | arr_get bl_order_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H); [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
      end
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
            | nf; change (2 ^ 2) with 4 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply SendTree6u_1.srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply bl_order_bound] ].

(* [comment removed for export] *)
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
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply bl_order_bound].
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
Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runv_open C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br6 HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_fc s6u_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6u_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6u_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TLd; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TDd;
  rewrite ?SendTree6u_1.tree_fc_set_bi_buf in TLc; rewrite ?SendTree6u_1.tree_fc_set_bi_buf in BLc; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp';
  let HPBL' := fresh "HPBL'" in pose proof HPBL as HPBL';
  let Hcf' := fresh "Hcf'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold TFB_FRAME6u, dsl_SIZE in HfS, HfP.

(* [comment removed for export] *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in let HGR := fresh "HGR" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & HAG & MF & HGR); unfold mapped in MF; open_br6 HB.

(* [comment removed for export] *)
Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TFB6u_1.GFB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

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
Local Ltac kregs HR Hfr := unfold TFB6u_1.KR; regs_of HR Hfr.
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K2).
Local Ltac kdw H := destruct H as (K8 & K9 & K2).
Local Ltac kregsw HR Hfr := unfold TFB6u_1.KRW; regs_of HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | repeat (rewrite (szwrap_small 16) by lia); first [reflexivity | apply mod16_congr; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : SendTree6u_1.RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac rb_flush r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.
(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.

Definition dC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.FXG.Walk.FBv [] [EVar 50%nat] [(addr! (AddrU.f__tr_flush_block + 0xa0)); (addr! (AddrU.f__tr_flush_block + 0xcc)); (addr! (AddrU.f__tr_flush_block + 0xfc)); (addr! (AddrU.f__tr_flush_block + 0x100)); (addr! (AddrU.f__tr_flush_block + 0x104)); (addr! (AddrU.f__tr_flush_block + 0x1d0))] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition dt2 (X : deflate_state) : bool :=
  negb (arr_get (ds_dyn_ltree_fc X) 9 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 10 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 13 =? 0).

Fixpoint anynz (X : deflate_state) (n : Z) (k : nat) : bool :=
  match k with
  | O => false
  | Datatypes.S k' => negb (arr_get (ds_dyn_ltree_fc X) n =? 0) || anynz X (n + 1) k'
  end.

Lemma detect_loop2_anynz : forall k X n, n + Z.of_nat k <= 256 ->
  detect_loop2 k X n = if anynz X n k then Some Z_TEXT else None.
Proof using .
  induction k as [|k IH]; intros X n Hn; [reflexivity|].
  cbn [detect_loop2 anynz]. unfold Freq, tree_fc, LITERALS.
  replace (n <? 256) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (arr_get (ds_dyn_ltree_fc X) n =? 0); cbn [negb orb]; [|reflexivity].
  apply IH. lia.
Qed.

Lemma detect_loop1_binary : forall k X n bm r, detect_loop1 k X n bm = Some r -> r = Z_BINARY.
Proof using .
  induction k as [|k IH]; intros X n bm r H; cbn [detect_loop1] in H; [discriminate|].
  destruct (n <=? 31); [|discriminate].
  destruct (negb (Z.land bm 1 =? 0) && negb (Freq X TL n =? 0)); [injection H; intros; subst; reflexivity|].
  exact (IH _ _ _ _ H).
Qed.

(* [comment removed for export] *)
Definition DMASK : Z := 4093624447.

Lemma detect_data_type_eq : forall X,
  detect_data_type X =
    match detect_loop1 32 X 0 DMASK with
    | Some _ => Z_BINARY
    | None => if dt2 X then Z_TEXT else if anynz X 32 224 then Z_TEXT else Z_BINARY
    end.
Proof using .
  intros X. unfold detect_data_type, DMASK, dt2. rewrite detect_loop2_anynz by (cbn; lia).
  destruct (detect_loop1 32 X 0 4093624447) as [r|] eqn:E.
  - rewrite (detect_loop1_binary _ _ _ _ _ E). reflexivity.
  - unfold Freq, tree_fc. destruct (anynz X 32 224); reflexivity.
Qed.

Lemma land1_mod2 : forall a, Z.land a 1 = a mod 2.
Proof using . intros a. change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma shiftr1_div2 : forall a, Z.shiftr a 1 = a / 2.
Proof using . intros a. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma szwrap32_u64_is2 : forall dt, - 2 ^ 31 <= dt < 2 ^ 31 -> (szwrap 32 (dt mod 2 ^ 32) mod 2 ^ 64 = 2 <-> dt = 2).
Proof using .
  intros dt Hdt. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 31) with 2147483648 in Hdt.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
  split; intros H; Z.to_euclidean_division_equations; lia.
Qed.

(* [comment removed for export] *)
Definition DR (R : bvmap 5 word) : Prop :=
  getr R 10 = zw (p_strm p) /\ getr R 11 = zw (Z.lxor (S + 212) (-1)).
Definition DRP : list (Z * expr) := KPN ++ [(10, EVar 45); (11, EXor (EAdd (EVar 32) (ELit 212)) (ELit (-1)))].

Lemma d0_blk : forall regs m1 m X dt,
  FI m1 m X -> KR regs -> cell s6u_segs m (p_strm p + 88) 4 dt -> - 2 ^ 31 <= dt < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x58)) : word) m s6u_rom)
           (mkst R (if dt =? 2 then ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word)) m s6u_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p)
    /\ (dt = 2 -> DR R /\ getr R 12 = zw (S + 212) /\ getr R 13 = zw (4 * 0) /\ getr R 14 = zw DMASK /\ getr R 15 = zw 128)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_3 ()) [] "#,xcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g007?S1E!sI%2spp,4lastf5O4g008LS1Fg009TS1Gf4g00:fS1Hg00;CS1Ip,1pO1g00<OS1J!ue-1Q!v5%KO1!s$%S1LO2S1Mg00<mS1NQ!s%'g00=LS1O!sK%PO1S1QO1S1Rf2O5g00=kS1Sg00>FS1Tg00>bg00??S1UQ!t@&!vy&V!s6$1!s%-!s?&WO1S1XO1S1YO1O2S1ZO1f3O2g00?\S1[f3Q1ZO2O2f3Q!v[J7f6f5O:Q!th$@8S1\Q1GQ!ux0!u{%!xw51!s/1!tu,]O1S1^O1S1_!vS'!s?%`O1S1a!s:/O1S1b!t=71Q!sO5c!tf:1Q1`!sR1O1S1d!uv0!up/f7f6O;!ui%A?S1ef7O1!s5%B^S1fg00Ck!vK6O4S1gf8f7O3!sT%E9S1hf7g00FCS1iQ1i!sN$!tu$!{r$jO2S1k!u,7!|H$l!u$-2S1m!uV:!z>$nO1S1oO1S1p!uZ,qO3!|r%F`S1rg00G9S1sQ1A!x_%f0!{9$GSS1tQ!}&%uO3O1S1vQ1rQ!sP$f9f1O1Q!s?%!}G%i201xpB1120O2O2!yv$H5S1wQ1>!s%$Sg00HOS1xQ1Gg00IXS1yp,2fxf;g00J_S1zQ1<!uD-!yA/1!ye1!s2+!uW${O1S1|!uU'}!xD3!s=%~g00KBS20O3S21f9g00K^S22O5Q!tV'0g00LoS2!v=&MOS24f7Q1VO2Q!tk61!tt4}O1S25!tL626Q!tG%7!so4!ub4!sg98!sg&9n010!s#$20000f9Q22O5!yr$Q!#4u50O4S2:!sC$s!uL&lS2;f0!tV$5!tV$nO1!t'&<!w|$O3S2=Q!#54&O1S2>O3S2?!sl'C!v2%!{5&P=S2@!x|%!t3&Q2;f1!t--2Q1]O1!t3+AO2Q2=Q1Hp,1S!vp1_O1S2B!ui'CO2S2DO1S2EO3S2F!t/<^!t&+G!t&$g00QSS2H!sC$7O1S2Ig00R0S2JO2O1S2KO3S2L!u#?WO1S2M!s~+NO2S2O!t%%RNO1O3!s`9X!sX+P!u\&!su%;O1S2QO1S2RO1S2SO3S2T!|5%O2S2U!|Q%Q16Q15O1S2VQ1sQ23g00SgS2W!zX$U4S2XQ2VQ2<Q!s/%!tF,K!tF+Y!sB&2A!s/'G!s/'N!s/'Pg00UTS2ZQ2VO1S2[O3!s$,S2\!xt$V4S2]O3S2^!ua,2f1O2S2_Q2;f=f1O2O3!~['11r!~[$1!uL'i221RpB0122O2f0Q!#8r%bQ1cQ!#6e>9f8O;!wa$ef:!yl&fQ1gf;f:!{M&hf:Q1mQ!#4w%Q!#4F-<!#4F3!#4A-!s}&;!s}/<f;!s}+;!s};=!s}>Q!#59,Q1x!u\$!#3W%?Q21f=Q!#3k0Q2!t,$24f;!#3a$27Q!~54=!~5-!}v%!}6/!s_$3Q!yN+2VQ!wm,!wd$A!wd/!w_1!wZ/ef=!v&/?f>!v&+>!v&;@!v&@!sq'@f?!sq+?!sq;A!sq<!vs>CQ21fA!vs<?!vs=A!vs@?!vsDE!vsI!uv$BfA!uv+B!uv;D!uv>!s`$C!s`;E!s`:!vV>GQ21fE!vV<C!vV=E!vV@C!vVDI!vVIhfE!ue;H!ue:p,3HLbg00VT!#3X$!#3Q-O4!ts$SQ1TQ2Jp,1SO2S2`Q1T!#9s%g00W\S2aO2S2bQ1UQ!#Gk+YO1S2cO1S2dO2S2eO2O2S2f!sw/g00XjS2g!#;m%2S2h!t%%Q!s:'!tU&2S2iQ2eO2S2jO2S2k!#<#$Z=S2l!sq$b!sX+O2!s7$i!t{%O2S2m!sS&WS2np,1F!#;~-|!tE%o!s3$8O1S2p!wk&!sQ4!#?R1!#@C-K!#<\$qO1S2r!#<j&s!#?b'2S2t!#>,&!t#<1Q!sX1uQ2IO3!sU'!v-23!xi%S2vO2S2wO2S2x!zv>LQ21fJ!zv<H!zv=J!zv@H!zvDN!zvH2fQ2x!t'$kQ2w!u?>PQ21fN!u?<L!u?=N!u?@L!u?DR!u?I!u6%SQ2mQ2v!u?>TQ21fR!u?<P!u?=R!u?@P!u?DV!u?ImQ2vg00[f!#?YHTfSfJO<!|x%]1S2y!s^/fT!sU'fSO8!sK%^BS2zQ1G!sB%fSO4!s>%_RS2{fS!#P#&`oS2|!sM'p!sM&Q1f!tY-fT!#8u'!sr$Q2a!s7,!|H4Q1=!#5k'!sg'0!#5p'S2}!#61+V!#A@?!s$'!wI$!ue1U!ue+T!ue$Q!u`%!s=$fT!u9%2{fT!#>w$!uV%U!sV&!uV6U!uE+U!uV3U!uV8!u;/W!u;F!zg>YQ21fW!zg<U!zg=W!zg@U!zgD[!zgI!w@1W!w@+V!w@/X!w@$W!w@+W!w@/X!sV$W!w@7X!w/+X!w@3X!w@DZ!w@H!tq'Y!tq$X!tq+X!tq/Y!tq$X!tq7Y!t`+Y!tq3Y!tqD[!tqD!y1>]Q21f[!y1<Y!y1=[!y1@Y!y1D_!y1I!vv$[!vv$Z!vv+[!vv/\!vv$[!vv7\!ve+\!vv3\!vvD^!vvF!t\$\!t\/]!t\$\!t\7]!tK+]!t\3]!t\D_!t\B!xR>aQ21f_!xR<]!xR=_!xR@]!xRDc!xRI{f^!va/`!va$_!va7`!vP+`!va3`!vaDb!vaD!tP'a!tP$`!tP7!t?,a!tP3a!tPDc!#TEA!x1<eQ21fc!x1<a!x1=c!x1@a!x1Dg!x1I!vU$c!vU$b!vU7d!vD+d!vU3d!vUDf!#WtD!t;0e!t&+e!t;3e!t;Dg!#X2XiQ21fg!wh<e!wh=g!wh@e!whDk!#T=I!v@/g!v/+h!v@3h!v@Dj!#XHBhfi!s|3i!s|Dk!#XSVmQ21fk!w<<i!w<=k!w<@i!w<Do!#T{Jk!v%3l!v%Dn!#X^Bm!siDo!#XgTqQ21fo!vj<m!vj=o!vj@m!vjDs!vjKo!unDr!un:g00b>!#LuHqfpfgO<!u7$FQ1GfqQ2oQ!#zJ,Q1RO1S2~O1S30O1S31O1S32g00cKS33fpO1O5!se/!#U~,9O1O2S34Q32!uB+!sS12tQ1Pg00dlS35!sr52uQ1Rg00fLS36!sE%g00gnS37!sG&!s|&!t=$3O1!u#$O!vP'g00i7S38Q1Cg00jOS39!sk$2O7O!#;M,!t<%rQ2oQ32Q33fq!tV1rQ!u9=r!u9%Q35!s\5!u4$Q36!s@&!u&%r!u&BQ!t}$Q39!s\$!tx+!{1>vQ21ft!{1<r!{1=t!{1@r!{1Dx!{1I!v,$t!v},s!vG1u!v}>u!v},t!s@4!v}'t!v}-u!v}Lt!v}1!s~'v!t\>v!t\,u!s@4!t\'u!t\-v!t\Lu!t\,!xY>zQ21fx!xY<v!xY=x!xY@v!xYD|!xYNx!va>y!va,x!s@4!va'x!va-y!vaLx!va/!s|'z!t>,y!t>1z!t>,y!t>-z!t>Ly!t>'!ww>~Q21f|!ww<z!ww=|!ww@z!wwCp+01A!wzN|!vF,{!vF1}!vF,|!vF-}!vFL|!vF,!sz'~!sz,}!sz-~!szL}!sz%!w@=p+01CQ21!u~$!wF<~!wF<!s^,!wI;~!wIGE!wIM!t@&!v6&p+01@!v9,p+01B!v<K!sp$!v?%g00l4S3:!si&Cp,1S!sr$g00mBS3;fVO6!t1,C!#p3+nbS3<Q3;!#=Y$=Q2IQ1Pg010:S3>!s>$!t>%g011SS3?!tp%3;!uS$7g0131S3@!s~&D!tF'CQ3;fW!tA/DQ1HQ3=!wO&I!zB$!t-24?S3A!sd'!t-%Q!t%+E!t%'Dg015]S3BfX!t-/EQ1H!#?z&3<Q3B!#q#$!t<1B!t<'Q!t7%DQ3B!t7'!vZ'F!t7'Eg017=S3CfY!t7/F!t4/C!vU%D!t2-C!t2,!vK$EQ3C!uC3G!t2'FQ3CfZ!t,/G!vF$D!u03C!u02F!s|+g018]S3EQ1VQ2dO2Q1[Q2J!sf$S3F!#t}$!s?/2eO2!zf+000!sH&!sV%Gg019ES3Hg019aS3I!s|%f1O3pB0000i232Ha!{:$3Q3GQ3H!t0'!s}/!sC$E!#vq&:O1S3JO2Q!t]+!s4$!tv&UQ1V!s7$S3KO2S3L!tk0!t1%!tV%3J!tV,!tP63K!tP220i246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3M!t-$CQ2Zg01:ES3NO1g01;1S3OQ!s3'QS3PQ1Cf!xz$Qg01;oS3RQ1C!sE$<MS3Sg01=1S3T!s;'=\S3Ug01>;S3VQ3Vg01>[S3Wg01?;S3X!{x%?fS3Y!s1%@IS3ZQ1CQ13O2S3[g01@lS3\!s9$J!#wO&!$5v&3]O2O3g01AOS3^Q!sk$!s+'[Q!s\%2CO2O3!s3&!xm%_O3O4g01B6S3`!yq$BVQ!u'&Q3WO2S3ag01C8f0f2g01CjS3bQ23g01DDS3cO2S3dQ!$4M%1Ddf0f2O2Q3cO3dg01EP!tF$!x5$O4S3ei284__ff!w4$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xk$;!u,$s!s+$Hf0Q3]O2!~b%f0!uR$!uJ$O3!x{$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~G%]O2S3fQ1HQ2!}O%S3g!v|$EoS3h!vs$g!s+$!}{'Jf0!}r&1J!$>J,!s%%!$C&-1S3i!#5V'FMS3jp+01I!#7{$i2>1z!ub$>f4Q3ff0!#3/-IQ3f!#3#&!sj&Q!se%H!#;{%!z{-!zi$Q!zq&Q3QQ!z]&Q3S!xN,UQ!zI$Q3WQ!z?$!yG3!y}+1!$B_77O1S3kO1S3lO1S3m!uY,n!s/'o!z0%!zO:!$#Y'!sW,p!sW%!zV$Q3`O7Q3aQ3e!yF%!y:%!y1%!y%9o!y%-3p!y%:!xv%!xg8oO2S3q!#9P-!sk'S3rO3Q!xk&r!xk0L!xk6XO1S3s!uJ%t!x_+H3S3up+01K!wx%!xZ&5Q3q!xZ1KQ3q!xZ'!se&Q!s`%J!xZ~!xZ%!s%/!$JG+3v!s/'w!xBJ!sW+x!xBaw!xB/x!xBUwO2S3y!xB/!sk'S3z!xB,z!xB0N!xB/3mO1S3{!x5+IYS3|p+01M!x53y!x51MQ3y!x5'!se&Q!s`%L!s`&,3HspQ1SQ1Tg01K=S3}!$P7$2S3~Q1T!$Ot$2eO2S40O2S41p,4HPBL!#<<$!#\/%2p,3Hcfg01LS!#[Y$!$T[&!#\Y1!su%3}O7Q1SQ4!#nm$!$1}%i!sC+2S42Q3}O3S4!#`}%!sw%Q!s=+!#tq$!$4_&42O2!tz'p!$4[&45!sG'i!sG0!#PL+!sL$6O2S47O2S48O2S49!#Ip@U!#Ip%S!#Ip:p+01Q!#Is?S!#Is>!se+!#IvBW!#IvG41Q49!w0$3Q48!uQAY!uQ&W!uQ?U!uQ@W!uQCU!uQG!$$|H!uH&SQ44Q4!#NnA]!uQ&[!uQ?Y!uQ@[!uQCY!uQG!#}DH!uH&SQ45Q46!uQAa!uQ&_!uQ?]!uQ@_!uQC]!uQG!#zCH!uH&S!sd'!sa%!$PJ%2p!$PE$4:O2Q2=!#6W$!#l_%!sU61JQ3kO1S4;!s]&<!s]&4last!s`B1{O1S4=!s`&>O!$U\8!$@-,!$?t&!#:/'4?O2O1S4@!t6AoO1S4A!t6&B!t64!#;602c!t11C!t1%DO3!t-9V!s~&E!s~&!v,$F!$@b&!yPAe!yP&c!yP?a!yP@c!yPCa!yPG!#{bE!zD&!uy-eQ!y<BfQ!x~EfQ!xh$!x17fQ!ws$!wA4fQ!w3$!w'/!s_1g!tFFg!tF=g!tF:g!tF1!xIAi!xI&g!xI?e!xI@g!xICe!xIG!#|CI!u^-i!v]Fj!v]=j!v]:j!v]3!s]1k!sx=k!sx:k!sx/!wUAm!wU&k!wU?i!wU@k!wUCi!wUGo!wUTm!v7=n!v7:n!v71!s[1o!s[:o!s[,!vj@21!vj&o!vj?m!vj@o!vjCm!vjF23!vjS21!ur922!ur,g01M!$qm-HUB!sS&Cg01O<S4G!#G{$pO2Q2J!sW$O\!sW5[!$Va'g01Pm!sG9!#G/,g01R?!sL9g01SR!sN-T`!st:!$ki'2g01V4!u<9Q4G!sO+!u<0WH!xQ%!$#6-!$x?7dsp,2ra!#Ib%3bufp,4bufpp,3len!#3=%p,2HHO?g01X[!#KW0!ss0sp!sx$!#KT$!#jK$!#K/$1MQ1Rg01Yog01[R!sL%1O1O5S4H!sS$T!uj1S4I!s=&1H!uX,!#?0-2M!#=n+JO2!#Mj%K!z>$!#Lp%MQ2IO3S4!$l{$h!tZ,!s=%M!sR$!#Lc&1MO2!t>62rO1S4NO2S4O!#Lz+P!sa-i!sa+4O!#L{1Q!sJ%!$xQ%!sL,4!{>$S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4X!}qA<!}q%2:!}q>28!}q?!sa&!}q=!se%!}qC>!#F%HHQ4XQ1SQ4IQ4W!uQA@!uQ&>!uQ?<!uQ@>!uQC<!uQGB!uQI!uH%SQ4KQ4V!uQAD!uQ&B!uQ?@!uQ@B!uQC@!uQGF!uQI!uH%SQ4LQ4U!uQAH!uQ&F!uQ?D!uQ@F!uQCD!uQGJ!uQI!uH%SQ4MQ4T!uQAL!uQ&J!uQ?H!uQ@J!uQCH!uQG!$c<H!uH&SQ4PQ4S!uQAP!uQ&N!uQ?L!uQ@N!uQCL!uQG!$cNH!uH&SQ4QQ4R!uQAT!uQ&R!uQ?P!uQ@R!uQCP!uQG!$c`H!uH$g01]0!#bM$2T!#;~$!tV%4!s9$RQ3KO2S4Yp+02O!#cr%!sA'!#w1$2HQ2pg01^<S4ZQ1R!#:'&[O2S4\!#ed'f0!s^&SQ4[!tl%012>Q3b!sy$\O2Q4GQ4\!sD$g01^\!tV&[Q20Q3H!#hw2g01_=S4]!#hn%!#v<'_[S4^!#i-8!#iE=g01`?S4_Q1CQ3_Q10Q1:O1O3S4`Q3^!#uW&JO2S4a!#hT%O6!#hV:!#Ab%3K!#AT&`bS4b!wT%f0!#sM&?7!#sM%!s7$?O3O6!s_&4GQ4Y!u~$Q4\O3eO8!$+8'!wj'Q4YO5g01a?!vq%3K!vD9Q!v?2!#lB@4ag01afS4cQ4`!#k3AQ3L!uB'!u7'!zg$TQ2J!xX+!yS%!$#2%4d!s6$!xL$bM!|J$!$Du&+02V!#Cd'+02Up+01nO9!un,V!#Yl&!wK%eQ32!#CE+5!#o5e[!#nQ,[Q4a!#n+Rf0!#y@%J!}1&!#mt?!uA$4e!#mU'4e!so$!ud'Yf0!uW1!|;%f1p,1Sf0O6!sQ,!$ee$!v+11=!wQ&1Mg01c[S4fQ1<f0O2S4g!wS&gQ4O!}_%hp+02Df1f@f1!vg,!vj5g01dES4i!vA$PQ1Cf2O2f!yy+O4!}<-dcS4j!w57g01eGS4k!}XT!#s/3LO2S4lO3S4mg01ekS4nQ!$%$%!%E_%2S4o!x3&S4p!{aBoQ4c!t23!#HV$qO3S4r!~T'7Q1tQ3VO1Q!u;:!t8O4m!#3a&IO2!z0+O7O8!z4Ai2@4__x!#7t$@!wu&!xa&Hf0!v;$f1!xX$f1!s9%4N!#8O$!sM,1!vb&sf!s=$[f2Q1HQ4s!t[%2!$/C/;!s+$@f0Q!ya%3O!z/,f!{V$!{H,O2O2i2A2Hx!tm$A!s+$0Q1=Q4h!$sw++02!$k::!#3E%XQ3KO2!wW$b!|o$O2!#9A1Y!#3W$3g01fRp+02ZQ1VO2g01g4S4t!#;|+Z!#;|%4!sK,O2!s5&[!s5$S4uQ23Q!s[/\!s[%!#>1?c!#>1%a!#>17f!#=~;a!#=~B_!tK$S4v!sB$!%@b'!%?_$!%>m/O!%=q&1!s%72!s%71!s%F2Q3s!#jQ0!s$MS4wO1S4xO3Q!%?@,4y!#@B>e!#@BE1!v>,!#o;$S4zg01gWS4{g01h8S4|g01iFS4}!#5u%`g01jRS4~p+02bg01k\S50!}%$X!#7-&!s0$!$A;+!s5&J!s/;!#WJ%!sN<1k!siD!sS-I!tD/f5Q2Z!#6L$3!s$?g01l9S51!s0$mFS52!yJ$O1g01nTS53O4S54O3S55g01o^S56g020lS57!$Yz0!s%^32O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PQ2JQ32Q!uGM!s^%QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O4S5_Q2XQ4|g022:S5`Q2]g023HQ5^g024:S5aQ2JO1O4S5b!sQ%Q!sL'5HS5cg026:S5d!}n'3O1O1Q5^O2S5eQ!sd-f!sd'6Q5^Q1LQ1R!ui&!t\%gO1S5hO4S5i!t6/Q5cQ5dQ1jg027HQ3JQ5hO2S5jO2S5kQ5aQ1!uf$lO4S5mQ2ZQ4|O1O3S5nO3S5oO3S5pO3S5q!#@-$!|5$1CQ1wQ3O!%T6$5rQ5r!#45&?Q5rO1S5sg028VS5t!}4&bQ2!%F+$32O4g029\S5uQ5rf0O2S5v!#dK+2:>S5w!%,U$!#@V&3O2i2B2bs!~^$B!~f&>g02;;S5x!~?'!#A62!#:6+7!#B;%!s@,!$28'!sI'0!#KN+!#Dpi[!#DeGS5y!t\+f0!tU%1!s>$zf0!%RM,!#Dh/!#eS-!#N:,Q4Z!}C$O2O2S5{O2g02<KS5|!sT,5{!uVH!#C98!#BuO4JO2S5}O3Q4nQ!#Mf-2c!yw%~!#Bp&60!#B$+!tFV4aQ4c!w5,S61!#BwB!suDn!su/2!x\D4c!uW-<O3S6!#CG-!#CIB!xm$!#C5%!#gw+64!#kU$!#CC$!#Me%!#B~,!%DE$jO2S65!#C%/!#C/'!yU-fOf\!#By13O6O8Q4eg02<nS66!#Kf$O6Q1wQ!~0/5sQ!}{+a!$%&$g02=OS67Q!#<:$cQ!#<5~!#<5a6!#<5HQ51O3Q!#<'$`O1Q53O4S68Q5P!#o@$2!#4h%Q!#4Y+Q!#4T%67Q68!#7X$69O3!#4K%BO2eQ!#?b+Q54Q5_O4eS6:Q4{Q4|Q55Q5bQ5p!}F_!{Q/!#X9T!#4W%!#Wn,!ziH!zT$0O2S6;!#4e%1Q2JO3Q!#X$&!zC;\O2!#4t/!#Ix%CQ67!v>$^O2!s1'!#;>%2S6<O3O1!vi4b!vi$=!vi-fQ5ofY!sw1eO2Q6<O3!se4f!se$>!se-iQ5nQ!#9A+!#YR$f5f5f;!#92$f5Q!#7M'6!#8|35yQ5zf0f7!#7O3f5!#Z^$5|!s0$!x\_!#4|9!#4OI!#Ze&S6?O7S6@!yP+6@!xeH!#41&!xh$AQ1[f0!#Zt$6B!#4P-!w{$C!#P}$!#['$!x}1f7f<!xv1!#49%!#3~DQ69Q1L!}B$1R!}B?hO2!}?@i!xm$D!xm-!#A0'!#c_/^!uW&E!xi+Q4Gg02>YS6FQ3!v&$Q65O2Q1VO3i2C3dt'!tD$CS6Gg02?g!s]+Q!sX$Q6E!sY/Q4v!#Lx%!#L='^!#Pz%!s]1!t^%_!t^&H!sj/S6I!sj%g02@BS6J!sl$p+02ZO2f0O4f5f4!#b0'!|$&k!|y,lO2O3S6K!vD4mO4eg02Af!vC%O2S6LO6!s$'g02BGS6M!sY/!#EN%_Q5qO3O4S6NeQ6Ng02CTS6OQ4|!t1,aQ68O3S6P!s['m!s/'!#F='!#Fp'!#G_'_!#Ev+!s$%S6QO3S6Rf0O4Q!tZ+aQ68Q6RO4S6SeQ6Sg02DhS6T!uy$!$'3&dQ4:O2S6U!$91<2dQ4<O2S6V!$450S6W!sP6>O2S6XQ4@O3S6Y!sG6BO2S6ZQ4DO3S6[!sG6EO2S6\Q4FO3S6]Q3HO2S6^O2S6_O2S6`O2fnQ6TQ6WQ6`fj!s1$YQ6_ff!s1$[Q6^fb!s1$]Q3HfaQ20O4!s$'!t>,!ui$Q!#=U'd!#=U~!#=Ub7!#=UTa!#=U'aQ5PO2!xG1!x:$Q67Q6aQ57Q5UO1S6b!sL4X!sL+g02ECS6cQ5PQ5aQ4?!#:5$d!sY4Z!t#,!sT,!$kl$6e!sT4\!tU1XO1S6f!sL&3H!#X>&O2S6geQ6geg02FQQ6a!wx%2Xg02G_S6h!#MJ$H?S6iO2S6jg02IMS6k!~J$iQ2pQ5PO!}P$6jQ!s=+4;Q6b!s=6=Q6d!s=6AQ6e!s=51VQ6fO4Q2ZQ6j!wh/S6lO3S6meS6nQ6mQ6TQ1SQ2`Q1[p!$G}3!s%~!s%f2Q!#]j56oO1!s$AS6p!sIC!s$AS6qO1S6rO2S6s!#<M%SQ2hQ1[!}O,!sE%tO2S6u!sH&!$ox%JO2S6v!$76%!sM%wO2S6x!sM&!sB+1JQ1lO1S6yO2S6zO2S6{!sJ66oO1S6|O2S6}O2S6~!t=/!#5p&2S70!xQ$!~m%1VO2S71O2S72!sy7pO1S73O2S74O2S75!ti72Q6q!v,$76O2S77O2S78!ua01kO2S79Q1[Q1k!ua%7:O2S7;!sv9!s%&!#c`'k!w>27<O2S7=O2S7>Q1SQ!s+%!sn23lO1S7?O2S7@O2S7A!sP$!tg'4I!t\$!#4w&!u1%BO2S7C!u1/f8O2S7DQ1[f8!sK&EO2S7F!sK/g02ImS7GQ1CQ1OQ51Q2JO4S7HO2S7!t6$7H!sc&JO2S7K!v;0!s^&!$}Y$!sc,LO2S7M!sc$L!sc&NO2S7O!sc7P!s^,PO2S7Q!s^$P!s^&RO2S7S!s^7Q!s^,TO2S7U!s^$T!s^&!y2$W!s^7R!s^,XO2S7Y!s^$X!s^&ZO2S7[!s^62~!s^,\O2S7]!s^$\!s^&^O2S7_!s^630!s^,`O2S7a!s^$`!s^&bO2S7c!s^7!vn-dO2S7e!s^$d!s^&fO2S7g!s^72!s^,hO2S7i!s^$h!s^&jO2S7k!s^658!s^,lO2S7m!s^$l!s^&nO2S7o!s^79!s^,pO2S7q!s^$p!s^&!|>$s!#?Q$7!}y$uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2Q6TQ2`Q6s!#M1$p-!#?t$!#M4lg02JIS8=!sE7f3O6S8>!#wr,62!#vqDD4__p!$xZ$DS8?!u%&1SQ6Af1O2Q6C!#v/3DS8@f0Q!%x3'!#;K3!$u2&2q!#8Z38A!#[[&8Bp!%'E$2J!#Zm0!vZy8>!#a$O8AO2S8C!#a$$!#`m'O7S8D!v}+!#Q`E!ss%6rO2S8E!#Qk&8F!w]C!wU%!wR+f1Q!#_;&!v^+O2S8G!#QQ$6r!#zt5Df0Q!#gm$!w%6O4Q6TQ6uQ8<!zq$hQ6t!#T|%8?Q!xL$2j!$oL++02F!wj:!s%%!tu$!s%-2XQ3Ng02JmS8Hg02KYS8I!#Ce$LBS8J!sJ$!}#$KQ!s?$Q!s:%1QO2!s71!#8>$O2!s6'OO2S8L!#Bz$g02LkS8MO2S8N!tB%Q8H!sf'!t$2PO2Q!s_%Q!sX%O!sX'!s/+N!s/4!sJ~!sJ~!sJZ!|x%O3!s$a!$6b+iQ1C!s+0!$0,$4O2f2!$0,+f5!s>&3O2O4f!s^+!sF%f5!sb05O2f5!sb,O4!$0m+!~m:g02MWS8P!#b/U!$0D$]O2S8QQ4n!#3$&!s=%KO2S8RQ4lO3S8S!#p+'!#3hD8RQ4qO3S8TQ4ng02N;S8U!s?$Q!$1z&qO2S8VO3S8W!$0n5!#5L8!uXX!uG/8O2S8XQ8CO3S8YQ4nQ!uMJ!u?$Q8X!tyL!vCI!#p|&!#6z'!ux~[!u{'7O2S8ZO3S8[!uK$W!uxIQ!#pt/!tyy!wZ&!t`O!wZk!#tC$8Z!wOJ!#<o:!#@C87O6!uBG!#<q,!v|}!#{,,!sS@[!v|R!v0Q8!v0D[!v0R!tNQ9!tNDY!tN;8FO8!s$5!#@zE@i2E4__x!#nH$Ei2F4__x4!s4$Fi2G4__x!$Cu$G!#AR$i2H4__p!#j6$Hi2I4__p!sd%I!#?}<lQ1Tf2Q1Hf4!#kD$!$bK%f4Q4NO2Q1if2Q1q!#]E$!$b9%!sD$8AO!s]$5!s]15!s]$f4!s9-6!#{>+!sg,3f4!t+%5!t+&Q1Tf5f3!t517!t5&if6!sM-6f!%Y[%[Q2Jf6O2Q1Sf;Q1Tf8!#D7%!sh,:!sh$f7!t\+7f8O2f:!sg%Sf>!s=&8f9!#Du'Q1Sf@!s>&<!#E6-Q1[f:!#E30!s+Y!$A_'!s+$E!s+$F!s+$G!#F%$!s+$H!s+$If0Q2`Q!&C/%q!%6u%!#W$'p,1!&Y4&3PBL!#Ey'fAfFfRftfup+01Fp+0!#j]$Bp+02F!#G$$B!#G$5xQ8;!s/$vQ6wg02N^S8!#<s$Tg02OL!s1+PAO3S8]!#Q4$8^Q3bg02Pfg02QLO2S8_!sw&{Q8:!sw'zQ8^Q!s@+~Q89!s@'}!s@/72Q88!s/$0Q71!#HU11T!#\r'!%W+$O2!$l|'5Hlast!#MS~!#MSK[Q4n!%?R,!tv$!~}5!sjDcQ3_!s]'!#M9Uf0!tL-!$I]&V!#M3970!vg@!wb&5Q87!w|&74!w|08Q86!s@'7!s@'S8`!sC$;Q85!s/$9Q7:!wZy!#7I@V!#:n0!#Um/!#>'CnQ!#Ei$!$Pe+jO2O3S8a!wcY!~&%f0!$N=&!#ct$if1!$1k$8b!wi:40!~J%+01G!{M~!{MR!#;?6!wSA!#Av$E!{@a!#7;'Q8b!#UI<3~!#5u&Hsp!{88>Q84!zv'=!zv,c!sC'3Q!s2&AQ82!sO'@!{a31Q!{P&CQ80Q6TQ4IQ7BfT!$1x_0!#YQT76!#3o'S8d!$+'F64!~w%76O2S8e!vd/!$1W-R!$'_1!up%FQ7~!s/$DQ7E!#7Q2[f:Q3KO2f:f?!zm~!zm/6?!#B\-d!yqU6BO2Q!u|1!yb+!#lI$:!uG7!v,&KQ7}!s/$IQ7JQ!#<$&Q8]Q7HO4!yG,OQ7|!s/$MQ7N!sN1L!sN/SQ7{!s/$QQ7R!sN1P!sN/WQ7z!s/$UQ7V!sN1T!sN/[Q7y!s/$YQ7Z!sN1X!sN/_Q7x!s/$]Q7^!sN1\!sN/cQ7w!s/$aQ7b!sN1`!sN/gQ7v!s/$eQ7f!sN1d!sN/kQ7u!s/$iQ7j!sN1h!sN/oQ7t!s/$mQ7n!sN1l!sN/sQ3H!s/$qQ7r!sN1p!sN'!$&#-!s$M!#kU-g02R2S8f!$&S%e!$&S~!$&Sb8!$&STb!$&S&8gQ5OO2S8h!#6v%hQ6r!#GY%!#nZ+8fQ8gQ5QO2S8i!sO&i!sO>RO2S8j!sO&j!sO>SO2S8k!sO&kQ6y!sO;TO2S8l!sO&lQ6|!sO;UO2S8m!sO&m!$a#&!sO6VO2S8n!sO&nQ73!sO;WO2S8o!sO&o!#74$!sO8XO2S8p!sO&p!ul>YO2S8q!sO&qQ7<!sO;ZO2S8r!sO&r!sO>[O2S8s!sO&sQ7?!sO;\O2S8t!sO&t!uC>]O2S8u!sO&u!sO>gO2S8v!sO&v!sO=1NQ5gO1S8wO2S8x!sW&x!sW@8wO1S8yO2S8z!sW&z!sWAyO1S8{O2S8|!sW&|!sWA{O1S8}O2S8~!sW&~!sWA}O1S90O2S9!$k,$Q91!sW@90O1S92O2S93!sW&3!sWA2O1S94O2S95!sW&5!sWA4O1S96O2S97!sW&7!sWA6O1S98O2S99!sW&9!sWA8O1S9:O2S9;!sW&;!sWA:O1S9<O2S9=!sW&=!sW'!$5E-!s$MS9>eQ9>eg02S<Q8gQ2XQ6hg02TKS9?Q1CO2S9@Q6kQ!s4$Q5OQ6rO4S9AQ2XQ!s@0Q!s@&B!s@4R!s@&C!s@4SQ6yO4S9D!s@4TQ6|O4S9E!s@4UQ1VO4S9F!s@4VQ73O4S9G!s@4WQ76O4S9H!s@4X!tj&I!s@4YQ7<O4S9J!s@4Z!s@&K!s@4[Q7?O4S9L!s@4\!tP&M!s@4]!s@&N!s@4g!s@&O!s@38w!s@&P!s@4y!s@&Q!s@4{!s@&R!s@4}!s@&S!s@390!s@&T!s@42!s@&U!s@44!s@&V!s@46!s@&W!s@48!s@&X!s@4:!s@&Y!s@4<!s@&ZQ2ZQ9@O1S9[!#=A@!s$9S9\O2S9]eS9^Q9]Q6TQ!#Q1'2J!#=p%dQ1Of0O3S9_!}/&_!#;t%S9`pB!&KK$S!s_9!#z#$!sd%a!sd&a!sd+b!sd%S9c!sg<P!sb%!%'}%9d!sb+e!sb'f!sb<Q!sb%!%$4%9g!sb+h!sb'i!sb<R!sb%!#?X%9j!sb+k!sb'l!sb;2~!sb%!#>q%9m!#<'%S9n!sb'o!$0>$9pO2S9qO2S9rO2S9sO2!#~,$TjS9tg02VH!sy$!v`$2Q9`epB0120Q6TQ9cQ9s!x{$t!%|%$!sM,b!sM/fQ9r!sM'u!sM0e!sM/iQ9q!sM%g02Wn!sO0h!sO/lQ9p!sv'|!sM0k!sM/o!#R-$g02YRf0O1Q9n!sE'!#Gq0!vd2g02[3S9u!#GL%g!#GL~!#GLb:!#GLTd!#GL&9v!|d+w!y>&w!yz&!|a99uQ9v!|_1!#A$%9x!s_G!|W&y!sZ&y!sZG!|O&!#A_%9z!sZG!|G&{!sZ&{!sZF!|?'!#B>%9|!|?&!sZ&!#=t0S9}eQ9}eg02\>!y<&f!y<~!y<d9!y<Uc!y<&Q!#8F11OQ6|!s=6!$B}%!sB8P!s=9Q!s=9R!s=82~Q7?O4Q!#9[12S9~eS:0Q9~Q6Tg02]MS:1!$Y9%eQ9vQ6kg02^[S:2Q23g02_gS:3Q!$|_$2pO3S:4Q2]O4S:5O4S:6Q1SQ!sh3Q!sc$Q:3!$zT%4NO3S:7!s^&8O4S:9!y:$!$yU1SQ6AQ!$;t+2p!$^1%S::!$`g%>Q!$>w$::!#]&1!$;k+L!#]$o!$:dK!$;\02!&2h$4nQ!$rt+!#]IN8G!u~%f1!u|,!$:XAL!#]O34eQ!$rA-!}x'1HQ67Q9vQ5PO2S:;!$oQ$!%\<&:;!t@,O2eg02a3S:<Q9vQ:4O2eQ23p-0g02b>S:=!xX'5O3g02b[S:>!xy-g02ceS:?!sL-S:@O4Q!sv&@O2!%52,101eQ:6eQ6TQ!y6$Q6T!u%'!%\{+65O2!$pLi!#m5E4m!x+JQ1CQ6;!t}&4s!wt1!#eE-a!#eE0!#gm~!#gm&4r!zGPQ!#gb%!z>&4N!z>6!uH/T!#gg3!z%6^O2S:A!$#;/Q:A!t',O2e!y+'7!y|+Q!yw,8O3Q!yr0Q!ym,8O3S:B!ym,B!ym69e!#@S%g02dB!sn/2XQ6h!sq%O2S:CQ:5Q2XQ:CQ:8Q2ZQ:!#8V%S:DO4S:EeS:FQ:Eg02eQS:Gp,2fxQ1Gg02fcS:HQ5?Q2XQ23Q2]!s/7ZQ23!#9O&S:IQ2XQ1?Q6iO1Q5uQ6i!$uh$!s<5hO2Q2Z!s<'!ta'JQ6lQ9\Q:Dp+02h!#:^$!#<=~!#<=V;!#<=HS:KQ51!#<>%eO1Q53Q1~!%AX%fQ22g02h9S:LQ5aQ26O1S:MQ2X!v<$7!#<=$!s4,!$G5%1S:N!s<&6f!sE-QO1S:O!s7-RO1S:P!s7,2~O1S:Q!s7,30O1S:R!s7-!t+$S!s7'!sb'6b!s8'^!s/%g02iH!$gD+2!$gD$:TQ5ag02jVS:U!%7h%!xf%6iQ:T!sj'!${Y$!s4,4w!s4/2R!uj/5?!s40@!s40A!s40B!s4+6d!s/'e!sF-E!sT0F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40NO1Q2Z!{N%3!yJCV!sIEWQ2Zg02k4S:XO1Q8wQ!#Ac$!#[\'!#[K'!#[:'!#[%'!#Zp'!#Z_'!#ZN'!#Z='!#Z+'!#Ys'!#Yb'!#YQ'!#Y@'!#Y/'!#Xv'!#Xe'!#XT'!#XC'!#X2'!#Wy'!#Wh'!#WW'!#WF'!#W5'!#V|'9Z!s/&!#Ee-76!#Ee<!sB8P!s=9Q!s=9R!s=82~!s=830!s=9!tX932!s=858!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=%!#_0X!s$cS:!|v$:2Q:4!s/'7Q2ZQ:2!#=5&ZQ2Z!#?D%:2O2O1S:[!sH'Q2XQ6h!s%'i!#i3$:\Q9?O2S:]Q6iO2S:^Q6kQ!s4$!s/$\Q9?Q6k!sV%!#Mt$O4!%/?%h!v?%!sYBPQ2JO4!%:6%^O4!t]$^!u#'_O9S:`Q6RQ3b!#jx$l@S:aQ3O!%&a$2S:b!s|$!s9+Q!sU$O4S:cO2Q1sQ:bg02mOS:dQ1GQ!#AG$3cQ:IQ:Jg02nVQ1~!#@D$g02ohQ1CQ:KO2Q:DO5S:eQ!%'t&8Q:cO3dQ3dg030HS:fQ16!%IY$6!%Wv&1sQ16f2O1f1f0!%/g+ff3f2O2!s/%1O2O3S:g!#F=$!sI,!$6a$!s/$0O2!sc&6f3O1!sA$!%VI%S:hQ:!%1G$6f4O1!t$$!sB&g030!sn$f0O3f0n20!#EL&12!s-%0i2J2b!#Qq$Ji2K2b!$gg$Ki2L1n!s1$LS:iQ!uR4:!#cv$J!s+$K!s+$LS:jf0Q1<Q21Q2=Q1~O1S:k!%oh%1~!wD%!uR$!sK%!uT$Q1<Q:kO2O3dO4i2M1HpB212MS:lf4!++h$f0OL!%]=-g031JS:m!#ZH%i!#ZH~!#ZHb<!#ZHTf!#`^&:ng032US:oQ:`O1S:p!yZ%SQ!'tb&Q!'t]$33_S:qg034mQ6lg036;O2S:rQ:pO2O2Q2]O3S:s!%1P&!%]%&!&@M%S:t!#MP,!'YD$37DS:u!#KL%gQ:nQ:`O4!%aV4!&Bi%2!&B-$S:v!%aY-=Q67Q!u;$8NS:w!u;&xO2O1g039VS:yQ:n!se$g03:cS:z!sJ&{O3!%aw%!#`/$!zG$2O!&?o0!xo+j!xo~!xod=!xoUg!xo+|Q!xb0!x15l!x1'}!x12Q!x++hQ:|!x+:j!x+&h!x+&~!x+5|Q!ww%Q:yQ:|!sv&!we9!%gp@k!t:&i!t:%;0!t:/7!s@,!%gZ=g!%?D%!%e>?m!%e>:S;1O!%~]-!y[2l!y[~!y[d?!y[Ui!y[';2!y[Cn!y[&;3!y[<jQ;2!y[:l!xG&j!xG&4!y[4;2!y[-;!tl$j!y[5!wT0m!wT~!wTd@!wTUj!wT+5Q:pf1!wT6;!#>I$!wZ&!&L:%S;6!wZ<kQ;5!wZ:!&NQ%2!&Mn$S;7!wZ+1!wZ'5!wZ/5!sS%!wZ2!~/Ao!t2&m!t2&8!~/4m!~/Ck!~/F31!~/=9!~/0!yS+o!yS~!ySdB!ySUl!yS+:Q:pf3!yS86!yS,32!yS';!yS<n!vJ%30!vJ~!vJdC!vJUm!vJ+<!|&930!zv&n!zv&=!zv+4!|&'<!|&/<!sS%!|&4!wH47!wH-!#IL&;>!wH<o!wH&1!wH~!wHdD!wHUn!wH+?!wH:!&X3%2!&WP$S;@!wH+5!wH'?!wH/?!sS%!wH0!#4J?33!t0%31!t0&A!#4J2!s@&!#4J=o!#4JF5f1O2S;B!#4M8C!#4M/!yD29!yD$;BO3S;D!y;;32!y;&4!y;~!y;dG!y;T31!y;+E!y;:4!x1&2!x1&F!x1+8!y;'E!y;/E!sS%!y;2!vi-3!vi&5!vi~!vidH!viU2!vi+G!vi:5!vi&!v7%S;H!vi+9!vi'G!vi/!vM&!vi-!||A7!t-&5!t-&I!||45!||B33!||G9!#>H<J!#>H0!xb'5!xb&7!xb~!xbdJ!xbU4!xb+K!xb:8!wZ&6!wZ&L!wZ+<!%^f-38!v8~!v8dK!v8U5!v8+M!{9/M!v&%!{90!vQ39!vQ&7!vQ&N!vQ+=Q2=!#ww$;O!sH,O3S;Pf!'Fx$0!su&!s[3!w-+9!w-~!w-dL!w-U6!w-+QQ:M!w-+Q!v=&ZQ:XO1O3S;R!w6<:!w6&8!w6&S!vY+>Q!w-%!s@%!~P'ef0O1Q;PQ:iQ!#bH'7Q;O!#b@%26!#b@27!#b@';O!#b@%!#b;$!#3`%!+Z}$26Q20g03;lS;T!s7%O2dO3Q;O!&KF%=Q;O!sV$!u93!&fr%3!&f7$S;U!u9+@f0!s?,O3i2N1b!y@$NS;Vf1Q27!&Km$!sx3;!sx&!+[q$S;W!sx+?!#6J%!+\3&g03<OS;X!#7?==!ss&;!ss&Y!#7?3;!#7?B9!#7?F?!#7?<Z!#7?&f@Q6T!|4'!vF-!tW&!&iq-!+^Y5@O4S;!%mt/f@Q2<O2S;\Q2>O3S;]!u-0!&jH$S;^!uJ$@fA!#kV+!sd$AQ2AO2S;_Q2EO3S;`!sD3GO2S;aQ2KO3S;b!sD3NO2S;cQ4xO3S;d!sA0PO2S;eQ2SO3S;fO2S;gO2S;hO2S;iO2S;j!vF%S;k!vl1;fB!#J`,!&l45S;lO2S;mO2S;nO2S;of0Q6TQ;[Q;nQ!%rh,f@!%re$;p!%re,S;q!v^24!v^$r!%re1;s!sM3>O2S;t!%rb$;u!sD3BO2S;v!%r_$;w!sA0EO2S;x!%rY$;yO2S;zO2S;{O2S;|!|h&!ud%<!u#&}!|u$sQ1=f0!u2-!|H'~p+01GQ;pf8Q4:Q3b!#iz$Q4:Q2\!z1%O6!v1$sQ;{!t03<O2S<0!t03!up+!t3&<1p+01CQ;rf8Q4<!t3-<!t33uQ;z!t33>O2S<2!t3/4@!t&,3f~Q;tf8Q4>!t#->!t#3wQ;y!t#3BO2S<4!t#0D!t#,5fzQ;vf8Q4B!t#-B!t#/!sv2EO2S<6!sv0F!sv,7fyQ;xf8Q4E!sv-E!sv-!$S3';[e!u'$]Q;mg03<iS<8Q1=Q;\!#;H/<!#;H~!#;HbO!#;HT9!#;H&<9g03=GS<:Q:W!#4C$<;O2O1Q2>f<Q2<O1S<!y^$1=Q2!y6$=O6Q;]!wX'>!zQ0>!wK,>Q<!s?&Q2>!s@$eS<?!#3n%!t6$@f0O6S<Ai2O1ApB212O!wR$kQ;lQ;^!~s$!}e'<@!#6$$<B!#4^/YO2S<CQ2=g03>QQ2DQ!$7V&2O1S<DO3S<EO2Q;iQ6TQ<BQ<EQ!xO%<@!xO0=!xO~!xOdP!xOU:!xO+FQ!x?,=!x?$Q!x1$<B!x1,<>Q!wa%B!wa$f0O6!wV&!vK&C!vK&<FQ!y@&Y!|W$1Q<Df=Q2YO1!y:&<DO2S<GO6Q<E!t/&<D!y:/<!~W+Q<G!xL'D!s=$e!tQ&Y!tQ/!%#:$;`Q;h!t\&;_!t\4A!t\&2Ef=Q2A!t\+2EO2S<HO6Q;`!ue'E!zp0E!t\,H!yq'E!s=$!t\'A!v/06TQ;bQ;g!tZ'a!tZ4G!tZ'=Q2JO1f=Q2G!t_,!s;%O2!&1u%!sh'!s;$!#C7&!s6&!tv0K!tv+!so&K!#D_%!sU,2K!u',G!u'4dQ;f!u''c!u'4!&aw$1Q4xf=Q2N!t~+4xO2S<IO6Q;d!tl&4x!tg/4x!v_,I!t_&4x!s=$!tZ'N!yh6;e!tQ4P!vV'Sf=Q2P!vQ,SO2S<JO6Q;f!v?'S!v:0S!tQ,J!v2'S!s=$!tQ'P!yh1!#8K&jei2P2_H!sd$P!#@`$f:f1g03>oS<Kf1Q2\Q2\Q3df0O5O2i2Q2Hr!sU$Q!s+$1!$eO+i2R3Hms!t2$R!#Hy$i2S4__rc!s4$S!sW$Ri2T4Hinv!s4$Tf1f0O2n211100001012!s/$0!#NY$Mi2U3Hf!t@%U!sSEV2H!+ua$V!sRC!s+$2!sL'0!sL-!$0,$i2W1!$Q;$Wi2X4Hsok!s4$Xi2Y3Hfb!s3$Yi2Z3Hv!s3%Zi2[5Hpin!uy%[i2\4Hsc!&At$\i2]4Hsc!&s\$]i2^2Cd!tR$^!$0h$rQ4zO1!&=V,!&Y}%!&8z,!&94'!&X],3cQ5cQ5kQ5lO4S<L!$4O'3S<MO3S<NO3S<OO3S<PQ!&Hw1<OQ!&EF1<NQ!&Dq1<MQ!&?<-!t/,!y~$!&=e+f5!&=W/<Q!y[$@@Q1Cf6Q6Gf0Q6Hf5O6Q6Ig03@\!sf2!&>M%`!&B?%!&?6,1!#fS&!'N/$!#L9%!s<+`!&?C=a!st4!sd&!&?8$`p+02\!&?8$i2_4Hne!$V&$_O!$5_$_Q1rQ<QO1eQ1rQ6K!&I+4<LO4eQ!&?'-Q!&>~9<PO3O4S<ReQ<RQ!&>y$!&>i'<LQ6QO3S<S!&>55<SO4S<TeQ<TQ!&4+$!$vZ$!$dV$:FQ:EQ!$U@+Q!$U;@3cQ!$U;0<UQ!$TV3!$RIBQ!$RD%8O1S<VQ!$M2'!$RD,!$R74!$R/'!$R#'!$Qw'!$Qo'!$QgEQ5j!s/'l!tH,5<!tH+57Q5=!s40>O1Q!$NHE<W!#XI&Q8wQ:YQ:ZQ!$AG,:_O9S<XQ<SQ3bQ!$?O3!s@$O4S<Y!$?O&Q!$?J1!w0%!$?&/<Y!$?&$Q!$;6<Q:mQ:nQ:oQ<XO1S<Z!$8U7Q:qQ:rQ<ZO!$8A'<[Q!$8&3Q!$7}0<X!#b\'!$7c7Q:w!tD&\!#[k&!$7Y%Q:z!s@&]!$7TI:|Q!u20<[Q!$4fB!tm/!$4L7!te-!$4L%!t]:!#iy5!$4209p!$42-!$33:;2!u:4!$0EB!u:-!$0'8!u:,!$0'&!u:4!tL'5Q<Z!$,T,<[Q!$,7B!tL/!$+u7!tL-!$+u%!tL2!vX78!vX4!$+['!$'\4;:Q<Z!$%,,<[Q!$$h?;<!u+0!#}w7!u+-!#}w%!u+4!t:+!#}Z>;?!t:0!#zi7!t:-!#zi%!t:0!v>7A!v>3!#zO+!#yM4<[Q!#y9?;E!tr0!#vH7!tr-!#vH%!tr2!#vH/;G!sx0!#sW7!sx-!s\&!sx-!uj7I!uj4!#s='!#r><;K!tX0!#oM4;M!tX/!#lv%!tX0!s`%!#l\28O1S<^p!#l\-<_!#l\D;QQ<V!t=$!#ip2!#iV/!t$%!#iV6<_!#iV/9Q<^!#iV&8!#iV29!#iV'<^!#iV=8Q20Q!#iQ%8!#iQ$<^!#M@'<^Q!#h`$9!#h`,!#hF0!wS$!,ES'!#hA4!#h#0!sT$!#h#'!#g$F!sX$!#g$'!#c]3;qQ!#ae';}Q!#a<?!,Ak0!,AX/!$Y:%S<`O!#_R-!#a`,<0Q!#a4>!s_2!#a4,<2Q!#`i;!s\2!#`i,<4Q!#`F;!s\-!sS&6Q!#_{;!sS,!#_{7Q!#_v1<9Q<:Q<!#]B$!#W~%Q<<Q!#],&<!#\85g03A7Q;jfKf0O1O2i2`1E!xF$`!#OZ+Q<Kf1Q<`!#OU-!sJ$!#OO3!#OH-!#O@-!s+$T!#N7GU!sLH!#O'c!#N~$!#Nv$!#No$!#Nh$!#N_$!#NW$!#NO$!sp$^f0O1n10212N12101021112W1112L!sN$N!s+$1!$AS@_!#GQ%]!{{$!|l/3Q1=Q4u!'5O:]!#3{'!$4F9[!#L[$!'LO@a!#r/:!#7,+ei2a4Edt'!uE$a!s+$Ci2b3MS!'H@$bi2c5Cstrm!s5$c!x[-ci2d4H!sb'di2e3Cd!s\%ei2f4Hasp!t6$fi2g3HaP!s3$g!wk+0!x99i2h3Ha!y`%h!x@7!sS1i4Hmst!s4$i!sTEj3HF!'&H$j!sSEk4Hps!#Og$k!sTEl4Hps!s4%l!sTC!s+$P!sL?!#Y'$m6USTRM!%%4$mi2n!s6%!#VH$ni2o5UWIN!s5%oi2p4UPB!s4%pi2q3US!s3%qi2r3US!sm%ri2s2K!xp%si2t3K2!uZ%t!|s+!w`<u3K2!s3%u!#YyDv2K9!s2$v!v[Ew2K8!s2$w!sR=i2x3Hf!y\%xi2y3Hf!y<%y!yiEz3_H!u\%z!sSE{3_H!s3%{!sSC!x72!sL4i2|4Hcf!|1%|i2}5HPBL!s5%}i2~4Hsp!s4%~i303BLdpB213!xo'313TD!s9%1!s9'23T!sL&!#WJ$!}C$30i333BL!}V$33!sX,32i343T!s?&4i353CpbpB0135i365C594!uB$36!v7D375C5936!sU$7!xCD383C1!sS%8!sSE93C!tW&9!xq>3:1a!u@$:i3;3_H!{,$3;i3<2M!y0$3<!t9E=2M!yO$3=!}^Hz!sLH{!sLHP!tlE>3Har!tm$>!sSE?3Hsc!sS$?!sS'!}G7213!%5L$Pi3@2HD!sX$@!t,EA4HPB'!sT$A!sTEB3HS!sS%B!x1?C3H!{h%3Ci3D3HGR!sZ$Di3E2MF!s2$E!t;EF3HAG!sS$F!sSEG3HRC!sS$G!sSEH2HB!sR$H!vq=i3I3HF!u<%Ii3J3Hdt!sZ$Ji3K4Cdt!{1%Ki3L2HK!s2$Li3M2H!uV%Mi3N2!sX&Ni3O1X!s1$Oi3P1m!s1$Pi3Q2m1!s2$Qi3R4regs!s4$Ro").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac drd H := destruct H as (Q10 & Q11).
Definition MLP : list (Z * expr) := DRP ++ [(12, EAdd (EVar 32) (ELit 212)); (13, EShl (EVar 46) 2); (14, EVar 47); (15, ELit 128)].

(* [comment removed for export] *)
Lemma mstep : forall regs m1 m X (n bm : Z),
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  0 <= n < 32 -> 0 <= bm < 2 ^ 32 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536 ->
  getr regs 12 = zw (S + 212) -> getr regs 13 = zw (4 * n) -> getr regs 14 = zw bm -> getr regs 15 = zw 128 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word) m s6u_rom)
           (mkst R (if negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0) then ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word)
                    else if n + 1 =? 32 then ((waddr! (AddrU.f__tr_flush_block + 0xcc)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0) = true -> getr R 15 = zw 0)
    /\ (negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0) = false ->
        getr R 12 = zw (S + 212) /\ getr R 13 = zw (4 * (n + 1)) /\ getr R 14 = zw (bm / 2) /\ getr R 15 = zw 128)
    /\ (forall r : reg, reg_in r [13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X n bm HF HK HD Hstrm Hn Hbm Hv P12 P13 P14 P15. open_fi HF. kd HK. drd HD. open_ubt HUB.
  assert (Ev : pb (ds_dyn_ltree_fc X) n = arr_get (ds_dyn_ltree_fc X) n) by (apply pb_small; exact Hv).
  assert (Hm2 : 0 <= bm mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  destruct (Z.eqb_spec (bm mod 2) 0) as [Eb|Eb]; cbn [negb andb].
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec (n + 1) 32) as [En|En].
    + run_open dC 20%nat [true; true] NoReads MLP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; n; bm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "MSA1" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|].
      split; [intros; discriminate|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
    + run_open dC 20%nat [true; false] NoReads MLP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; n; bm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "MSA2" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|].
      split; [intros; discriminate|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
  - destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) n) 0) as [Ez|Ez]; cbn [negb andb].
    + (* [comment removed for export] *)
      destruct (Z.eqb_spec (n + 1) 32) as [En|En].
      * run_open dC 20%nat [false; false; true; true] [RVal (EApp1 0 (EVar 46))] MLP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; n; bm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: match goal with |- ?g => idtac "MSB1" g end.
        exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|].
        split; [intros; discriminate|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
      * run_open dC 20%nat [false; false; true; false] [RVal (EApp1 0 (EVar 46))] MLP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; n; bm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: match goal with |- ?g => idtac "MSB2" g end.
        exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|].
        split; [intros; discriminate|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
    + (* [comment removed for export] *)
      run_open dC 20%nat [false; false; false] [RVal (EApp1 0 (EVar 46))] MLP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; n; bm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "MSC" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|].
      split; [intros _; reg1 HR Hfr|]. split; [intros; discriminate | fr_weak Hfr].
  all: match goal with |- ?g => idtac "MSLEFT" g end.
Qed.

(* [comment removed for export] *)
Lemma mloop : forall k (n : Z) regs m1 m X bm,
  n + Z.of_nat k = 32 -> (1 <= k)%nat -> 0 <= n ->
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 -> 0 <= bm < 2 ^ 32 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  getr regs 12 = zw (S + 212) -> getr regs 13 = zw (4 * n) -> getr regs 14 = zw bm -> getr regs 15 = zw 128 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xa0)) : word) m s6u_rom)
           (mkst R (match detect_loop1 k X n bm with Some _ => ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) | None => ((waddr! (AddrU.f__tr_flush_block + 0xcc)) : word) end) m s6u_rom)
    /\ KR R /\ DR R
    /\ (forall r, detect_loop1 k X n bm = Some r -> getr R 15 = zw 0)
    /\ (detect_loop1 k X n bm = None -> getr R 12 = zw (S + 212))
    /\ (forall r : reg, reg_in r [12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  induction k as [|k IH]; intros n regs m1 m X bm Hnk Hk Hn0 HF HK HD Hstrm Hbm Hty P12 P13 P14 P15; [lia|].
  assert (Hbm2 : 0 <= bm / 2 < 2 ^ 32) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  destruct (mstep regs m1 m X n bm HF HK HD Hstrm ltac:(lia) Hbm (Hty n ltac:(lia)) P12 P13 P14 P15)
    as (R1 & Hms1 & HK1 & HD1 & HZ1 & HC1 & Hfr1).
  cbn [detect_loop1]. replace (n <=? 31) with true by (symmetry; apply Z.leb_le; lia).
  unfold Freq, tree_fc. rewrite land1_mod2, shiftr1_div2.
  destruct (negb (bm mod 2 =? 0) && negb (arr_get (ds_dyn_ltree_fc X) n =? 0)) eqn:CC.
  - exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|].
    split; [intros _ _; exact (HZ1 eq_refl)|]. split; [intros; discriminate | fr_weak Hfr1].
  - destruct (HC1 eq_refl) as (Q12 & Q13 & Q14 & Q15).
    destruct k as [|k'].
    + replace (n + 1 =? 32) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia). cbn [detect_loop1].
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|].
      split; [intros; discriminate|]. split; [intros _; exact Q12 | fr_weak Hfr1].
    + replace (n + 1 =? 32) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
      destruct (IH (n + 1) R1 m1 m X (bm / 2) ltac:(lia) ltac:(lia) ltac:(lia) HF HK1 HD1 Hstrm Hbm2 Hty Q12 Q13 Q14 Q15)
        as (R2 & Hms2 & HK2 & HD2 & HZ2 & HC2 & Hfr2).
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HD2|].
      split; [exact HZ2|]. split; [exact HC2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma probes_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  getr regs 12 = zw (S + 212) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xcc)) : word) m s6u_rom)
           (mkst R (if dt2 X then ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (dt2 X = false -> getr R 12 = zw (S + 340 + 4 * 0) /\ getr R 13 = zw (224 - 0) /\ getr R 14 = zw (128 + 4 * 0))
    /\ (forall r : reg, reg_in r [12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X HF HK HD Hstrm Hty P12. open_fi HF. kd HK. drd HD. open_ubt HUB.
  pose proof (Hty 9 ltac:(lia)) as V9. pose proof (Hty 10 ltac:(lia)) as V10. pose proof (Hty 13 ltac:(lia)) as V13.
  assert (E9 : pb (ds_dyn_ltree_fc X) 9 = arr_get (ds_dyn_ltree_fc X) 9) by (apply pb_small; exact V9).
  assert (E10 : pb (ds_dyn_ltree_fc X) 10 = arr_get (ds_dyn_ltree_fc X) 10) by (apply pb_small; exact V10).
  assert (E13 : pb (ds_dyn_ltree_fc X) 13 = arr_get (ds_dyn_ltree_fc X) 13) by (apply pb_small; exact V13).
  unfold dt2.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 9) 0) as [E9z|E9z]; cbn [negb orb].
  2:{ run_open dC 20%nat [false; true] [RVal (EApp1 0 (ELit 9))] (DRP ++ [(12, EAdd (EVar 32) (ELit 212))])
          [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "PB9" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros; discriminate | fr_weak Hfr]. }
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 10) 0) as [E10z|E10z]; cbn [negb orb].
  2:{ run_open dC 20%nat [false; false; false; true] [RVal (EApp1 0 (ELit 9)); RVal (EApp1 0 (ELit 10))] (DRP ++ [(12, EAdd (EVar 32) (ELit 212))])
          [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "PB10" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros; discriminate | fr_weak Hfr]. }
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 13) 0) as [E13z|E13z]; cbn [negb orb].
  2:{ run_open dC 24%nat [false; false; false; false; false; false] [RVal (EApp1 0 (ELit 9)); RVal (EApp1 0 (ELit 10)); RVal (EApp1 0 (ELit 13))]
          (DRP ++ [(12, EAdd (EVar 32) (ELit 212))]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "PB13" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros; discriminate | fr_weak Hfr]. }
  run_open dC 28%nat [false; false; false; false; false; true] [RVal (EApp1 0 (ELit 9)); RVal (EApp1 0 (ELit 10)); RVal (EApp1 0 (ELit 13))]
      (DRP ++ [(12, EAdd (EVar 32) (ELit 212))]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- ?g => idtac "PB0" g end.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
  all: match goal with |- ?g => idtac "PBLEFT" g end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SLP : list (Z * expr) :=
  DRP ++ [(12, EAdd (EAdd (EVar 32) (ELit 340)) (EShl (EVar 46) 2)); (13, ESub (ELit 224) (EVar 46)); (14, EAdd (ELit 128) (EShl (EVar 46) 2))].

Lemma dstep : forall regs m1 m X (i : Z),
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  0 <= i < 224 -> 0 <= arr_get (ds_dyn_ltree_fc X) (32 + i) < 65536 ->
  getr regs 12 = zw (S + 340 + 4 * i) -> getr regs 13 = zw (224 - i) -> getr regs 14 = zw (128 + 4 * i) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word) m s6u_rom)
           (mkst R (if negb (arr_get (ds_dyn_ltree_fc X) (32 + i) =? 0) then ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word)
                    else if i + 1 =? 224 then ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (arr_get (ds_dyn_ltree_fc X) (32 + i) = 0 ->
        getr R 15 = zw 0 /\ getr R 12 = zw (S + 340 + 4 * (i + 1)) /\ getr R 13 = zw (224 - (i + 1)) /\ getr R 14 = zw (128 + 4 * (i + 1)))
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X i HF HK HD Hstrm Hi Hv P12 P13 P14. open_fi HF. kd HK. drd HD. open_ubt HUB.
  assert (Ev : pb (ds_dyn_ltree_fc X) (32 + i) = arr_get (ds_dyn_ltree_fc X) (32 + i)) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb].
  - destruct (Z.eqb_spec (i + 1) 224) as [Ei|Ei].
    + run_open dC 20%nat [false; false; false] [RVal (EApp1 0 (EAdd (ELit 32) (EVar 46)))] SLP
          [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; i] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "DS1" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
    + run_open dC 20%nat [false; false; true] [RVal (EApp1 0 (EAdd (ELit 32) (EVar 46)))] SLP
          [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; i] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "DS2" g end.
      exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros _; regs_of HR Hfr | fr_weak Hfr].
  - run_open dC 20%nat [false; true] [RVal (EApp1 0 (EAdd (ELit 32) (EVar 46)))] SLP
        [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; i] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "DS3" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [intros E'; exfalso; exact (E E') | fr_weak Hfr].
  all: match goal with |- ?g => idtac "DSLEFT" g end.
Qed.

Lemma dloop : forall k (i : Z) regs m1 m X,
  i + Z.of_nat k = 224 -> (1 <= k)%nat -> 0 <= i ->
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536) ->
  getr regs 12 = zw (S + 340 + 4 * i) -> getr regs 13 = zw (224 - i) -> getr regs 14 = zw (128 + 4 * i) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1d0)) : word) m s6u_rom)
           (mkst R (if anynz X (32 + i) k then ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word)) m s6u_rom)
    /\ KR R /\ DR R
    /\ (anynz X (32 + i) k = false -> getr R 15 = zw 0)
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  induction k as [|k IH]; intros i regs m1 m X Hik Hk Hi0 HF HK HD Hstrm Hty P12 P13 P14; [lia|].
  destruct (dstep regs m1 m X i HF HK HD Hstrm ltac:(lia) (Hty (32 + i) ltac:(lia)) P12 P13 P14) as (R1 & Hms1 & HK1 & HD1 & HZ1 & Hfr1).
  cbn [anynz]. destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb orb] in Hms1 |- *.
  - destruct (HZ1 E) as (Q15 & Q12 & Q13 & Q14).
    destruct k as [|k'].
    + replace (i + 1 =? 224) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia). cbn [anynz].
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|]. split; [intros _; exact Q15 | exact Hfr1].
    + replace (i + 1 =? 224) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
      destruct (IH (i + 1) R1 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK1 HD1 Hstrm Hty Q12 Q13 Q14) as (R2 & Hms2 & HK2 & HD2 & HZ2 & Hfr2).
      replace (32 + (i + 1)) with (32 + i + 1) in Hms2, HZ2 by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HD2|].
      split; [exact HZ2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|]. split; [intros X0; discriminate | exact Hfr1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma BR_set_strm : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof using . intros m X c H. destruct X. exact H. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition DPOST (m : word -> option byte) (X : deflate_state) (v : Z) (R : bvmap 5 word) (regs : bvmap 5 word) (m' : word -> option byte) : Prop :=
  FI m' m' (set_strm X (cset_data_type (ds_strm X) v))
  /\ (forall a w v0, cell s6u_segs m a w v0 -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v0)
  /\ cell s6u_segs m' (p_strm p + 88) 4 v
  /\ KR R
  /\ (forall r : reg, reg_in r [15]%bv = false -> getr R r = getr regs r).

Lemma dstore_fin : forall m1 m X v R regs,
  FI m1 m X -> 0 <= v < 2 ^ 32 -> KR R ->
  (forall r : reg, reg_in r [15]%bv = false -> getr R r = getr regs r) ->
  DPOST m X v R regs (wbytes m (zw (p_strm p + 88)) (Z_to_le_bytes 4 v)).
Proof using HLb HPBL Hsp.
  intros m1 m X v R regs HF Hv HK Hfr. open_fi HF.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME6u, dsl_SIZE in HaS, HaP, Hasp.
  unfold DPOST. split.
  - split.
    { apply BR_set_strm. apply (BR_st_other _ _ _ _ F mem0 S p PBL HLb); [exact HB | lia | rewrite length_Z_to_le_bytes; cbn; lia
        | rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; exact HFs]. }
    split.
    { apply (trees_rod_clear_wr R6u _ _ HRC). apply wr_ok_wbytes; [apply wr_ok_refl | | lia | rewrite length_Z_to_le_bytes; cbn; lia].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply HGR. apply Hmst. lia. }
    split; [apply agree_out_refl|].
    split; [intros x Hx; apply wbytes_grows; apply MF; exact Hx|].
    intros x Hx. apply wbytes_grows. apply HGR. exact Hx.
  - split.
    { intros a w v0 Hc Ha1 Ha2. apply cell_write_other; [exact Hc | lia | cbn; lia | lia | |];
        rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia. }
    split; [apply cell_write_same; [lia | cbn; lia]|].
    split; [exact HK | exact Hfr].
Qed.

Lemma d_li1 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= p_strm p < 2 ^ 64 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xfc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) m s6u_rom)
    /\ KR R /\ DR R /\ getr R 15 = zw 1
    /\ (forall r : reg, reg_in r [15]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK HD Hstrm. open_fi HF. kd HK. drd HD.
  run_open dC 8%nat NoDirs NoReads DRP [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold DR; regs_of HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma dstore : forall regs m1 m X v,
  FI m1 m X -> KR regs -> DR regs -> getr regs 15 = zw v -> 0 <= v < 2 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x100)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) m' s6u_rom) /\ DPOST m X v R regs m'.
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X v HF HK HD P15 Hv. pose proof HF as HF0. open_fi HF. kd HK. drd HD. open_ubt HUB.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME6u, dsl_SIZE in HaS, HaP, Hasp.
  assert (MSt : forall x, p_strm p + 88 <= bv_unsigned x < p_strm p + 92 -> m x <> None) by (intros x Hx; apply HGR; apply Hmst; lia).
  run_open dC 8%nat NoDirs NoReads (DRP ++ [(15, EVar 46)]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; v] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- ?g => idtac "DSTORE" g end.
  exists R, (wbytes m (zw (p_strm p + 88)) (Z_to_le_bytes 4 v)). split; [exact Hms|].
  apply (dstore_fin m1 m X v R regs HF0 ltac:(lia)); [kregs HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition dt_st (X : deflate_state) : deflate_state :=
  if cs_data_type (ds_strm X) =? 2 then set_strm X (cset_data_type (ds_strm X) (detect_data_type X)) else X.

Lemma dt_st_data_type : forall X,
  cs_data_type (ds_strm (dt_st X)) = (if cs_data_type (ds_strm X) =? 2 then detect_data_type X else cs_data_type (ds_strm X)).
Proof using . intros X. unfold dt_st. destruct (_ =? 2); [|reflexivity]. destruct X as [st]; cbn. destruct st; reflexivity. Qed.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

Lemma dt_phase : forall regs m1 m X,
  FI m1 m X -> KR regs ->
  cell s6u_segs m (p_strm p + 88) 4 (cs_data_type (ds_strm X)) -> - 2 ^ 31 <= cs_data_type (ds_strm X) < 2 ^ 31 ->
  (cs_data_type (ds_strm X) = 2 -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) k < 65536) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x58)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) m' s6u_rom)
    /\ FI m' m' (dt_st X)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ cell s6u_segs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (dt_st X)))
    /\ KR R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X HF HK Cdt Hdt Hty.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & _).
  assert (Hstrm : 0 <= p_strm p < 2 ^ 64) by lia.
  rewrite dt_st_data_type. unfold dt_st.
  destruct (d0_blk regs m1 m X _ HF HK Cdt Hdt) as (R0 & Hms0 & HK0 & HQ10 & HS0 & Hfr0).
  destruct (Z.eqb_spec (cs_data_type (ds_strm X)) 2) as [Cd|Cd].
  2:{ exists R0, m. split; [exact Hms0|]. split; [exact (FI_self _ _ _ _ _ _ _ m1 m X HF)|].
      split; [intros; assumption|]. split; [exact Cdt|]. split; [exact HK0|]. fr_weak Hfr0. }
  specialize (Hty Cd). destruct (HS0 Cd) as (HD0 & Q12 & Q13 & Q14 & Q15). rewrite detect_data_type_eq.
  destruct (mloop 32%nat 0 R0 m1 m X DMASK ltac:(lia) ltac:(lia) ltac:(lia) HF HK0 HD0 Hstrm ltac:(unfold DMASK; lia) Hty Q12 Q13 Q14 Q15)
    as (R1 & Hms1 & HK1 & HD1 & HZ1 & HC1 & Hfr1).
  destruct (detect_loop1 32 X 0 DMASK) as [r|].
  - (* [comment removed for export] *)
    destruct (dstore R1 m1 m X 0 HF HK1 HD1 (HZ1 r eq_refl) ltac:(lia)) as (R2 & m2 & Hms2 & (HF2 & HC2 & Cd2 & HK2 & Hfr2)).
    exists R2, m2. split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1 | exact Hms2]. }
    split; [exact HF2|]. split; [exact HC2|]. split; [exact Cd2|]. split; [exact HK2|].
    intros r' Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (probes_blk R1 m1 m X HF HK1 HD1 Hstrm Hty (HC1 eq_refl)) as (R2 & Hms2 & HK2 & HD2 & HS2 & Hfr2).
    destruct (dt2 X).
    + destruct (d_li1 R2 m1 m X HF HK2 HD2 Hstrm) as (R3 & Hms3 & HK3 & HD3 & Z3 & Hfr3).
      destruct (dstore R3 m1 m X 1 HF HK3 HD3 Z3 ltac:(lia)) as (R4 & m4 & Hms4 & (HF4 & HC4 & Cd4 & HK4 & Hfr4)).
      exists R4, m4. split.
      { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
        eapply msteps_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HF4|]. split; [exact HC4|]. split; [exact Cd4|]. split; [exact HK4|].
      intros r' Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + destruct (HS2 eq_refl) as (P12 & P13 & P14).
      destruct (dloop 224%nat 0 R2 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK2 HD2 Hstrm Hty P12 P13 P14) as (R3 & Hms3 & HK3 & HD3 & Z3 & Hfr3).
      replace (32 + 0) with 32 in Hms3, Z3 by lia.
      destruct (anynz X 32 224).
      * destruct (d_li1 R3 m1 m X HF HK3 HD3 Hstrm) as (R4 & Hms4 & HK4 & HD4 & Z4 & Hfr4).
        destruct (dstore R4 m1 m X 1 HF HK4 HD4 Z4 ltac:(lia)) as (R5 & m5 & Hms5 & (HF5 & HC5 & Cd5 & HK5 & Hfr5)).
        exists R5, m5. split.
        { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
          eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HF5|]. split; [exact HC5|]. split; [exact Cd5|]. split; [exact HK5|].
        intros r' Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
      * destruct (dstore R3 m1 m X 0 HF HK3 HD3 (Z3 eq_refl) ltac:(lia)) as (R4 & m4 & Hms4 & (HF4 & HC4 & Cd4 & HK4 & Hfr4)).
        exists R4, m4. split.
        { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
          eapply msteps_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HF4|]. split; [exact HC4|]. split; [exact Cd4|]. split; [exact HK4|].
        intros r' Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
