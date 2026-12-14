                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1 TFB6u_2 TFB6u_3 TFB6u_4.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_TFB6u_5 () := KReplay.lz_vm "#$AcI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t=G1!t=,4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tP25Logic2or!s@:3and!s[;eq00K!x9D1!x9>Z!wl/!t%-4True01C!t'@4BvWfC!vMU4D17b3D6U7TFB6u_12FI!smg3KRWC9!snT2E17BitsLib2BR!tW_6Segs6u8s6u_segs!sr_:TreesRod6uAtrees_rod_clear6u!u\Y6MemRel9!s7$_out!w;hGFB!t]`6mappedC56Stdlib6ZArith6BinInt1Z3subC!|$8notK!~,C2!|H:x00I8!u+T6CatSim6msteps00C!siU8PropExec4mkst!z+f7s6u_rom!tZ`getr!x4Y:SymEx2Expr2zw!#6];4bool00!t2Y9!t2%Tac6reg_in!xe<4list!#5&3!sF31K!tuA2!#3L`3BRH!{5<2le!#76?1!{o=add!tgY8DSLayout8dsl_SIZE!t3=pow!t3b=p_pending_buf!~z`;sub_franges!wZa6BR_out!uQb;dsl_scalars!sqb:dsl_array!#8uV!#?X29TreeM!s0$tree_len!toc9dsl!x7$A!w@a8BR_cells!xx`4cell!}m<3na!~T?!sE$1C!#C_q:ds!{O'!t%s9ds_bi!|M$!t$r;!t$%valid!wW`5!xB%!tme6ZIface7arr_get!ugs>!wl,!#4=\7!|m$em9!}g%_fcK!tur7!}m$id!zeh!~l,4toff!sxp5tsizeC!uuxfc!weidl!tnydl!xe|2!t$|3!#>&;>pow_pos_nonneg!#@A=tI!#P3<0!s^<:pow!t&&I4!sJ&9micromega:ZM!s1';!s_%!ul$!#RJ3!#CC20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#H0>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#Wp72eq!#IfC1!t:A=!t:0C!yw<4find!#Qa78eq_ind_r!#4Fr?ds_dyn_l!#4N%!t-{d!t-z=ds_bl_!t+]!#W6,rApi6u;TFB_FRAME6u!sv_!#Yv$!sy$:call_fram!#Ny,5Lists7ListDef6Forall01I!#B2X!#R?$8sidecond!#S/Z!sn+c_denot!#Sub3mkEC!#G|;app!#T~cNoVal!#^g_!#\w'tfF!ufdF0'!w@`9scs!wAi=!yh%_of_rev!#5173and01!t7Y!#ZU-edK!sjc4expr!#Y-Z!uk,7pins_ok!#<#<prod00I!t~i0K!t6A1C!~M:3nth!#?1E8!sJF5!#<?H3!sqF!#=xE7!t<I!tc7!#C6:2!syD5Psatz06!sOK2!tLN!#?v6!#Cv+3!sD@1!vrF6!vrE4!y<,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#H2;;le_preorder!|D<:comparison!{Z>!sL/2!#3\dvv!~lc8vb_goals!uO<3nat00!#?{e;LmatchModel8pb_range!#C3~e_fc!#B'~!t+h8TreesTab>bl_!yy$_bound!y3d3vf1!y4df!y4&!sodrg!y}&!#>8^6region!#oId;symex!#L@$C<!srT!#AN253FXG4Walk2aC!#C5eDirsK!#AY`ym!$%B%1!#?^i!#HD`6sentry!#?<Z!uM5!#I3`3run!yZd!uH$!t]%!#I6;6length!$0O=N00!$+0@;bv_unsigned!sPA5bv_eq!v7`7regs_ok!sk`6s_reg!#3:c7changed!sndsr_pi!#qbZ!uJ&5sr_!#l<[!v5&inv!vyc4s_pc!sh`9mem!#MT^!v-+_log!#[T9x!#IL-!#ZA1tra!wQb6s!#o'$!y,b:!$$u$_sub!#8Qo3LPC!#Dy;8eqb_spec!#BM;7reflect!#fr=3eqb!#XsB2!#96_!#Xs+1K!$=t?5Instr;branch_!sXZ2!#JBE7!#j<75False00".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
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
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_1.FBv.
Local Abbreviation KPN := TFB6u_1.KPN.
Local Abbreviation KRW := (TFB6u_1.KRW S sp last).
Local Abbreviation KPW := TFB6u_1.KPW.
Local Abbreviation KR_W := (TFB6u_1.KR_W S sp last).
Local Abbreviation HS8 := (TFB6u_1.HS8 F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation KR3 := (TFB6u_4.KR3 bufp len).
Local Abbreviation K3P := TFB6u_4.K3P.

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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.VB in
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition X6of (X : deflate_state) (mb : Z) : deflate_state :=
  set_opt_len X (wrap64 (ds_opt_len X + 3 * (mb + 1) + 5 + 5 + 4)).
Definition OLB (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3.
Definition SLB (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3.
Definition OLB0 (X6 : deflate_state) : Z :=
  if (SLB X6 <=? OLB X6) || (ds_strategy X6 =? Z_FIXED) then SLB X6 else OLB X6.

Lemma opt_len_set_opt_len : forall s v, ds_opt_len (set_opt_len s v) = v. Proof using . intros; destruct s; reflexivity. Qed.
Lemma static_len_set_opt_len : forall s v, ds_static_len (set_opt_len s v) = ds_static_len s. Proof using . intros; destruct s; reflexivity. Qed.
Lemma strategy_set_opt_len : forall s v, ds_strategy (set_opt_len s v) = ds_strategy s. Proof using . intros; destruct s; reflexivity. Qed.

Lemma strategy_X6of : forall X mb, ds_strategy (X6of X mb) = ds_strategy X.
Proof using . intros. unfold X6of. apply strategy_set_opt_len. Qed.

Lemma OLB_eq : forall X mb, 0 <= ds_opt_len X -> 0 <= mb ->
  OLB (X6of X mb) = ((ds_opt_len X + (mb * 2 ^ 1 + mb) + 27) mod 2 ^ 64) / 2 ^ 3.
Proof using .
  intros X mb H0 Hmb. unfold OLB, X6of. rewrite opt_len_set_opt_len. rewrite !wrap64_mod. rewrite Z.shiftr_div_pow2 by lia.
  set (A := ds_opt_len X + 3 * (mb + 1) + 5 + 5 + 4). rewrite <- (Z.add_assoc (A mod 2 ^ 64) 3 7).
  rewrite Z.add_mod_idemp_l by lia. f_equal. f_equal. subst A. lia.
Qed.
Lemma SLB_eq : forall X mb, SLB (X6of X mb) = ((ds_static_len X + 10) mod 2 ^ 64) / 2 ^ 3.
Proof using . intros X mb. unfold SLB, X6of. rewrite static_len_set_opt_len, wrap64_mod, Z.shiftr_div_pow2 by lia. f_equal. f_equal. lia. Qed.
Lemma OLB_range : forall X6, 0 <= OLB X6 < 2 ^ 61.
Proof using .
  intros X6. unfold OLB. rewrite wrap64_mod, Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (ds_opt_len X6 + 3 + 7) (2 ^ 64) ltac:(lia)). split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 3 * 2 ^ 61) with (2 ^ 64). lia.
Qed.
Lemma SLB_range : forall X6, 0 <= SLB X6 < 2 ^ 61.
Proof using .
  intros X6. unfold SLB. rewrite wrap64_mod, Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (ds_static_len X6 + 3 + 7) (2 ^ 64) ltac:(lia)). split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 3 * 2 ^ 61) with (2 ^ 64). lia.
Qed.

Definition zC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.FBv [] [EVar 50%nat] [(addr! (AddrU.f__tr_flush_block + 0x32c)); (addr! (AddrU.f__tr_flush_block + 0x338)); (addr! (AddrU.f__tr_flush_block + 0x38c)); (addr! (AddrU.f__tr_flush_block + 0x464))] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ZR (R : bvmap 5 word) (mb slb olb0 : Z) : Prop :=
  KR R /\ KR3 R /\ getr R 10 = zw mb /\ getr R 12 = zw slb /\ getr R 13 = zw olb0.

Local Ltac szside EO ES mb X := replace (mb * 2 ^ 1 + mb + ds_opt_len X + 27) with (ds_opt_len X + (mb * 2 ^ 1 + mb) + 27) by lia; rewrite <- ?EO, <- ?ES.
Local Ltac sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP :=
    lazymatch type of Hms with
    | msteps _ _ (mkst ?R _ ?M _) =>
        lazymatch M with
        | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 8 ?v1) =>
            rewrite (Z_to_le_bytes_eqm 8 v1 (wrap64 v1)) in Hms by (rewrite wrap64_mod; cbn [Z.of_nat Z.mul Pos.mul]; rewrite Z.mod_mod by lia; reflexivity);
            let H1 := fresh "HBR" in
            pose proof (BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb HFS M0 _ (wrap64 v1) HB) as H1;
            exists R, (wbytes M0 (zw a1) (Z_to_le_bytes 8 (wrap64 v1))); split; [exact Hms|]; clear Hms;
            split; [ split; [eapply BR_eqst; [exact H1|]; clear H1; unfold X6of; f_equal; f_equal; lia
                          | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                   | split; [ ag_tower HAG
                                            | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                     | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                   | ]
        end
    end.

Local Ltac zreg HR Hfr EO ES mb X :=
  lazymatch goal with |- getr ?R ?r = _ =>
    tryif (rewrite (Hfr r) by reflexivity) then assumption
    else (let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal; try (szside EO ES mb X);
          first [reflexivity | lia | symmetry; exact ES | symmetry; exact EO])
  end.
Local Ltac zregs HR Hfr EO ES mb X :=
  split; [ unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; repeat split; zreg HR Hfr EO ES mb X
        | fr_weak Hfr ].

Lemma sz1_blk : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw mb -> 0 <= mb <= 18 ->
  0 <= ds_opt_len X < 2 ^ 64 -> 0 <= ds_static_len X < 2 ^ 64 -> 0 <= ds_strategy X <= 4 ->
  let X6 := X6of X mb in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x32c)) : word) m' s6u_rom)
    /\ FI m1 m' X6 /\ ZR R mb (SLB X6) (OLB0 X6)
    /\ (forall r : reg, reg_in r [11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HFS HLb HPBL HUB Hlast Hlen Hsp.
  intros regs m1 m X mb HF HK (P18 & P19) Hbufp P10 Hmb Hol Hsl Hst. cbv zeta.
  open_fi HF. kd HK. open_ubt HUB.
  pose proof (dsl_opt_len _ _ _ _ _ _ _ _ Hsc) as Col. pose proof (dsl_static_len _ _ _ _ _ _ _ _ Hsc) as Csl.
  pose proof (dsl_strategy _ _ _ _ _ _ _ _ Hsc) as Cst.
  pose proof (OLB_eq X mb ltac:(lia) ltac:(lia)) as EO. pose proof (SLB_eq X mb) as ES.
  pose proof (OLB_range (X6of X mb)) as RO. pose proof (SLB_range (X6of X mb)) as RS.
  unfold OLB0. rewrite strategy_X6of. unfold Z_FIXED.
  destruct (Z.leb_spec (SLB (X6of X mb)) (OLB (X6of X mb))) as [C1|C1]; cbn [orb].
  - run_open zC 30%nat [true] [RVal (EVar 45); RVal (EVar 46)] (K3P ++ [(10, EVar 43)])
        [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; ds_opt_len X; ds_static_len X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (szside EO ES mb X; exact C1).
    all: match goal with |- ?g => idtac "SZ1A" g end.
    sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP. zregs HR Hfr EO ES mb X.
  - destruct (Z.eqb_spec (ds_strategy X) 4) as [C2|C2].
    + run_open zC 30%nat [false; false] [RVal (EVar 45); RVal (EVar 46); RVal (EVar 47)] (K3P ++ [(10, EVar 43)])
          [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; ds_opt_len X; ds_static_len X; ds_strategy X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (szside EO ES mb X; lia).
      all: match goal with |- ?g => idtac "SZ1B" g end.
      sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP. zregs HR Hfr EO ES mb X.
    + run_open zC 30%nat [false; true] [RVal (EVar 45); RVal (EVar 46); RVal (EVar 47)] (K3P ++ [(10, EVar 43)])
          [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; ds_opt_len X; ds_static_len X; ds_strategy X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (szside EO ES mb X; lia).
      all: match goal with |- ?g => idtac "SZ1C" g end.
      sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP. zregs HR Hfr EO ES mb X.
  all: match goal with |- ?g => idtac "SZ1LEFT" g end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SZPC (sto sta : bool) : word :=
  if sto then ((waddr! (AddrU.f__tr_flush_block + 0x338)) : word) else if sta then ((waddr! (AddrU.f__tr_flush_block + 0x38c)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x464)) : word).
Definition ZRP : list (Z * expr) := K3P ++ [(10, EVar 43); (12, EVar 45); (13, EVar 46)].

Lemma sz2_blk : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> (bufp = 0 \/ 0 < bufp < 2 ^ 64) -> 0 <= mb <= 18 ->
  0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 -> 0 <= ds_bi_valid X <= 16 ->
  let sto := (len + 4 <=? olb0) && negb (bufp =? 0) in
  let sta := slb =? olb0 in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x32c)) : word) m s6u_rom) (mkst R (SZPC sto sta) m s6u_rom)
    /\ ZR R mb slb olb0 /\ (sto = false -> getr R 11 = zw (ds_bi_valid X))
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb slb olb0 HF (HK & (P18 & P19) & P10 & P12 & P13) Hb Hmb Hslb Holb Hbv. cbv zeta.
  open_fi HF. kd HK. unfold SZPC.
  destruct (Z.eqb_spec bufp 0) as [Eb|Eb]; cbn [negb andb].
  - rewrite Bool.andb_false_r.
    destruct (Z.eqb_spec slb olb0) as [Es|Es].
    + run_open zC 20%nat [true; false] [RVal (EVar 35)] ZRP [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "SZ2A" g end.
      exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
      split; [intros _; reg1 HR Hfr | fr_weak Hfr].
    + run_open zC 20%nat [true; true] [RVal (EVar 35)] ZRP [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "SZ2B" g end.
      exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
      split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - rewrite Bool.andb_true_r.
    destruct (Z.leb_spec (len + 4) olb0) as [Cl|Cl].
    + run_open zC 20%nat [false; false] NoReads ZRP [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: match goal with |- ?g => idtac "SZ2C" g end.
      exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
      split; [intros X0; discriminate | fr_weak Hfr].
    + destruct (Z.eqb_spec slb olb0) as [Es|Es].
      * run_open zC 20%nat [false; true; false] [RVal (EVar 35)] ZRP [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: match goal with |- ?g => idtac "SZ2D" g end.
        exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
        split; [intros _; reg1 HR Hfr | fr_weak Hfr].
      * run_open zC 20%nat [false; true; true] [RVal (EVar 35)] ZRP [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: match goal with |- ?g => idtac "SZ2E" g end.
        exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
        split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  all: match goal with |- ?g => idtac "SZ2LEFT" g end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma low_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xc0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x32c)) : word) m s6u_rom)
    /\ ZR R 0 (len + 5) (len + 5)
    /\ (forall r : reg, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X HF HK (P18 & P19) Hbufp. open_fi HF. kd HK.
  run_open zC 20%nat NoDirs NoReads K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- ?g => idtac "LOW" g end.
  exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6u_4.KR3; regs_of HR Hfr|]; regs_of HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition aC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.TFB6u_5.FXG.Walk.FBv [] [EVar 50%nat] [AddrU.f__tr_stored_block; AddrU.f_init_block; AddrU.f_compress_block; (addr! (AddrU.f__tr_flush_block + 0x358)); (addr! (AddrU.f__tr_flush_block + 0xa1c))] [].

(* [comment removed for export] *)
Definition LPC : word := if last =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0xa1c)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x358)) : word).

Lemma cells_prefix : forall m P st w n n' f, cells s6u_segs m P st w n f -> n' <= n -> cells s6u_segs m P st w n' f.
Proof using . intros m P st w n n' f H Hn i Hi. apply H. lia. Qed.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma stb1_blk : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> 0 <= bufp < 2 ^ 64 -> 0 <= mb <= 18 -> 0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x338)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw bufp /\ getr R 12 = zw len /\ getr R 13 = zw last /\ getr R 1 = zw (addr! (AddrU.f__tr_flush_block + 0x34c))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb slb olb0 HF (HK & (P18 & P19) & P10 & P12 & P13) Hbufp Hmb Hslb Holb. open_fi HF. kd HK.
  run_open aC 12%nat NoDirs NoReads ZRP [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: match goal with |- ?g => idtac "STB1" g end.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma ibg_blk : forall (pc : word) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrU.f__tr_flush_block + 0x34c)) : word) /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x354))) \/ (pc = ((waddr! (AddrU.f__tr_flush_block + 0x57c)) : word) /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x584))) \/ (pc = ((waddr! (AddrU.f__tr_flush_block + 0xa10)) : word) /\ ra' = (addr! (AddrU.f__tr_flush_block + 0xa18))) ->
  FI m1 m X -> KRW regs ->
  exists R,
    msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! AddrU.f_init_block) : word) m s6u_rom)
    /\ KRW R /\ getr R 10 = zw S /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_5 ()) [] "#+\,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;g002YQ!sz$3ES1<!sq$!si&=O1S1>Q1:O2S1?Q!s[$3jS1@Q10Q11Q15!sN%AO1S1BpB1!tu$CQ1Cg004Lg005lS1Dg006FS1Eg006aS1FQ1:f5g007;S1GQ19g007^S1H!uB-<Q!tX&<!s%-2!s+'!s%%!tl$IO1S1JO1S1KO1S1LO1!s$'S1M!s3,!s7%Ng008<S1Og008XS1PQ19Q1NO2dO3Q1:eO3Q1FQ1;f4Q!t\0!tb+!sx4QO3O2Q1DQ1EQ!uO&Q!uJ$Q!uE3!ss5<Q!t}/O1S1R!s51SQ1OQ!ts&S!tsG<Q!si3T!tn%!tk=!v{/2!w+4<Q1J!sw/O1S1U!s73V!tu-V!tuA!t#/!sn4WO3O2O2O2g009;S1Xp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g00:BS1Y!sI%2spp,4lastf5O4f1Q!ssJ5f4f3O:Q!zj$;JS1Zg00<KS1[!w272!s%4!vf5!|X&\!s,%]!uh1^O1S1_!u~3`!t:7<Q!sO5a!tc:<Q1^!sR1O1S1b!ux0!ur/f5f4O;!uk%=WS1cf5O1!s5%?0S1dg00@7!vM6O4S1ef6f5O3!sT%A?S1f!~9$BCS1gQ1g!sN$!tu$8O1S1hO2S1i!u,75O1S1j!u$-2S1k!sO7I!uD%l!uO,m!z/$g00B`S1n!z4$B!xQ%f0O1g00C9S1oQ!#4T$pO3O1S1qQ!sP'f7f1O1Q!s?%!#4q$i201xpB1120!zO+C[S1rQ1?!s%$Eg00D5S1sQ1[g00E8S1tp,2fxf9f;f7g00F9S1uO5Q!s>'0!~t:!#5;4!s%24O1S1vO1S1wO1S1x!xF3!s$,S1yQ1OO3S1zf7Q1uO!w]%Q!{z60O4S1{!~u+g00GDS1|!tt&>!tt$IO1!su&}!uw$HES1~p,1SO1O3S20!sd+Q!s_23!s_'21O2S22Q1~f:O1O3Q10Q1>O1S23Q1Fg00IIS24g00IiS25f0g00K0S26Q23Q21Q!s/%1}g00KPS27Q23O1O3O3S28!t`$L0S29O3S2:!tW,2f!tC$;Q1|f;f1O2O3!xB'11r!xB$1!xB%O2i221RpB0122O2f0Q1ZQ1[Q1`Q1aQ!|<?7f6!|<$Q1cf8!|7$Q1dQ1ef9f8!w9&ff8Q1kQ!zY&Q!z,/:!z,4!z$/!s}&9!s}/:f9!s}+9!s};;!s}>Q!zx-Q!zs$!zV+=f?f;Q!zi3z!s:&!tE&!y@$!x`/!xC%>!xC$23Q!wG+!w>%?!w>/!w91!w4/cf;!u\/=f<!u\+<!u\;>!u\@!sq'>f=!sq+=!sq;?!sq<!vM>AfCf?!vM6?!vMFB!vM:C!vMI!uP$@f?!uP+@!uP;B!uP>!s`$A!s`;C!s`:!v0>EfGfC!v06C!v0FF!v0:G!v0IffC!u?;F!u?:p,3HLbg00LP!~>%!~7/O4!to$Eg00MRS2<g00MnS2=p,1SO2S2>Q!s:$NLS2?p,1Sg00NiS2@O2S2Ag00P1S2B!#80&!#>6$2C!s6$!#7z1!sB&DO1S2E!s2%FO1S2GO2S2HO2O2S2I!tZ%Q2<Q2=g00PNS2Jp,1pO1O2S2K!s?$?Q!s:'!u8&2S2LQ2HO2S2MO2S2N!sl$D!sS$A!sS+O2!s7$L!uO%O2S2O!um%Q[S2!v7$Q!uX%!u3$K!t@%Q!s3$5O1S2R!xE%!sQ52!#:{6!s2+=!#:F%2S!#:Q'2T!#:^'2S2UQ2C!t%A<Q!sX1V!sB$4O1S2WO3!s]+!v31!#E+%S2XO2S2YO2S2Z!{8>JfLfH!{86H!{8FK!{8:L!{8H2IQ2Z!t#$NQ2Y!tq>NfPfL!tq6L!tqFO!tq:P!tqI!th%EQ2OQ2X!tq>RfTfP!tq6P!tqFS!tq:T!tqIOQ2Xg00Rd!#=eHRfQfJO<!{h%SiS2[!s^/fR!sU'fQO8!sK%U4S2\Q1[!sB%fQO4!s>%V>S2]fQ!#Gb&WUS2^!sM'p!sM&Q1d!tY-fR!#7u'!sr$Q2@!s7,!{-4Q1:!#59'!sg'0!#5>'S2_!#5W+T!#?L?!s$'!wE$!ue1S!ue+R!ue$Q!u`%!s=$fR!u9%2]fR!#=Q$!uV%!sV'!uV6S!uE+S!uV3S!uV8!u;/U!u;F!zA>WfYfU!zA6U!zAFX!zA:Y!zAI!vr1U!vr+T!vr/V!vr$U!vr+U!vr/V!sV$U!vr7V!va+V!vr3V!vrDX!vrH!tq'W!tq$V!tq+V!tq/W!tq$V!tq7W!t`+W!tq3W!tqDY!tqD!xc>[f]fY!xc6Y!xcF\!xc:]!xcI!vP$Y!vP$X!vP+Y!vP/Z!vP$Y!vP7Z!v?+Z!vP3Z!vPD\!vPF!t\$Z!t\/[!t\$Z!t\7[!tK+[!t\3[!t\D]!t\B!x+>_faf]!x+6]!x+F`!x+:a!x+I]f\!v;/^!v;$]!v;7^!v&+^!v;3^!v;D`!v;D!tP'_!tP$^!tP7_!t?+_!tP3_!tPDa!#Q7A!wc<cfefa!wc6a!wcFd!wc:e!wcI!v/$a!v/$`!v/7b!uv+b!v/3b!v/Dd!#T@D!t;0c!t&+c!t;3c!t;De!#TVXgfife!wB6e!wBFh!wB:i!#Q/I!ur/e!ua+f!ur3f!urDh!#TlBffg!s|3g!s|Di!#TwVkfmfi!vn6i!vnFl!vn:m!#QmJi!u[3j!u[Dl!#U&Bk!siDm!#U3Tofqfm!vD6m!vDFp!vD:q!vDKm!uHDp!uH:g00X^!#IsHofnfg!#Is&YeS2`Q1[foQ2Qg00ZgS2aQ!s%7g00[FS2b!#Q{$cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2ig00[eS2jfnO1O5!vL$!t4'!#R>+6!#R/$kQ2i!un+!sS2UQ2cg00]@S2l!sr6VQ2eg00^ZS2m!sE%g00`6S2n!sG&!s|&!#e{'2aQ2b!v|'g00a9S2oQ1;g00bKS2p!sk$2O7O!#:9-!t<$pQ2Q!tw$jfo!tV1pQ!u9=p!u9%Q2l!s\6VQ2eQ2m!s@&!u&%p!u&BQ!t}$Q2p!s\$!tx+!{7>tfvfr!{76r!{7Fu!{7:v!#:aH!u_$r!vW,q!uy1s!vW>s!vW,r!s@4!vW'r!vW-s!vWLr!vW1!s~'t!t\>t!t\,s!s@4!t\'s!t\-t!t\Ls!t\,!x3>xfzfv!x36v!x3Fy!x3:z!x3Nv!v;>w!v;,v!s@4!v;'v!v;-w!v;Lv!v;/!s|'x!t>,w!t>1x!t>,w!t>-x!t>Lw!t>'!wQ>|f~fz!wQ6z!wQF}!wQ:~!wQNz!uu,y!uu1{!uu,z!uu-{!uuLz!uu,!sz'|!sz,{!sz-|!szL{!sz%!vo=p+01Ap+01Cf~!vu6~!vuEp+01!#n$9!s~%!v{M~!ue,}!ue,p+01@!uhL~!uh%g00cjS2q!sf&Ap,1S!so$g00e2S2rfVO6!t-,AQ!#k$'fLS2sQ2r!#;e$tQ2W!#;L$g^S2u!s>$Q!#:S&i1S2v!tm&r!uJ$7g00jIS2w!s~&B!tF'AQ2rfW!tA/BQ2?Q2tQ2CO2!t3%Q!t-3kQS2x!sd'!t-%Q!t%+C!t%'Bg00liS2yfX!t-/C!t-$!#>-$2sQ2y!#kM$!t<1y!t<'Q!t7%BQ2y!t7'!vZ'D!t7'Cg00nCS2zfY!t7/D!t4/!{'$S2{!t2-z!t2,v!tg&z!uC3E!t2'DQ2zfZ!t,/E!u>${!u03z!u02D!s|+g00o]S2|Q2CQ2GO2g010ES2}Q2=!sk$S2~!#oK$!sD$Q!s?&HO2!zb+000!sH'CO2S30g010aS31g011=S32!t%%f1O3pB0000i232Ha!{6$3Q30Q31!sf'!s}/123Q!te%1HQ17O1S33O2Q!t]+!s4%!t]%BQ2C!s7$S34!th2!t-%!tS%33!tS,!tM6!sb0123Q1Oi246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S35Q31!w>$7g011aS36O1g012MS37Q!s3'mS38Q1;f1O2S39g013KS3:Q1;!sE$3iS3;g014MS3<!s;'58S3=g015WS3>Q3>g0167S3?g016WS3@!{z$17BS3A!s1&eS3BQ1;Q1!vF$Cg018HS3D!s9$H!#rf,]O1S3E!#r`%3FO2O3g018kS3GQ!ss$!s+'CQ!sd02Q!s\,HO2O3!sE&!y+%IO3O4g019RS3JO7g01:2Q!uE&Q3?O2S3Kg01:Tf0f2g01;FS3LQ24g01;`S3MO2S3NQ1F!s9%<@f0f2O2Q3MO3dg01<l!t9$=f1O3O4S3Oi284__ff!wN$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y,$;!uL$F!sx$?f0Q3FO2!~~%f0Q3H!~w&O3!y=$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~c$3FO2S3P!#4',!t,+S3Q!w?$=KS3R!w6$Q!s_$!~H'Hf0!~?&1H!#wr&!#za'!$6h-1S3S!#5{&1=iS3Tp+01G!#8H$i2>1z!uk$>f4Q3Pf0!#3T-GQ3P!t3&!sj'Q!se%F!#;q%!{F-!{4$Q!{<&Q39Q!{$&Q3;!xW,=Q!zl$Q3?Q!zb$!yb:!$@61!$5m'S3!$?=%S3V!yy%!zRD!sW+W!sW%!zG$Q3JO7Q3KQ3O!y7%!y'%!xz%!xr9V!xr/W!xr:!xg%!xX8VO2S3X!xX/!sk'S3YO3Q!xS&Y!xS0J!xS52!|s+Z!xD+?IS3!sV$I!w]%!x?&5Q3X!x?1IQ3X!x?'!se&Q!s`%H!x?~!x?%!s%/!$=u+3\!s/']!x?J!sW+^!x?a]!x?/^!x?U]O2S3_!x?/!sk'S3`!x?,`!x?0L!x?0xO1S3a!x5+@iS3bp+0!$'Z$!x5/_!x51KQ3_!x5'!se&Q!s`%J!s`&,3HspQ1EQ2<g01BGS3c!$CZ$2S3dQ2<!$C?$2HO2S3eO2S3fp,4HPBL!#<A$!#Zq%2p,3Hcfg01CW!#ZC$!$H$&!#[C1!su%3cO7Q1EQ3f!tH$!$'t$!$DS&3cO2S3gQ3cO3S3hQ1EQ1f!sw%Q!s=+i!s=$!$/7&3gO2!tz'p!$/3&3j!sG'L!sG0!#OV+!sL$kO2S3lO2S3mO2S3n!#IK@Sp+01Up+01Q!#IN4!s=,!#IQCT!#IQ<U!#IQG3fQ3n!vb$hQ3m!u'AWp+01Y!t&$!u'9U!u'IX!u'=!#|>H!tz&EQ3iQ3l!u'A!z~$]!t&$!u'9Y!u'I\!u'=!#x^H!tz&EQ3jQ3k!u'A_p+01a!t&$!u'9]!u'I`!u'=!#u]H!tz&!t#'!sa&!$Hl%2R!$Hg$3oO!t?$!$IC%!sU;1HQ1vO1S3p!s]&q!s]&4last!s`%!t47C!sU&r!sU$Q1iO1S3s!$W/$!vc?cp+01e!sq&!vc7a!vcId!vc=!#t]Ep+01[!uO0cQ!vOBdQ!v9BdQ!v'$!u{'!sd1e!sdCe!sd,!v_Agp+01i!sY%!v_8e!v_Ih!v_=!#szI!u4-g!uUCh!uU/!$_/+p+01k!$S<&N!yi&t!sb&;p+01jQ!$_e4!s\0S!s\&u!s\2!$^S0!sY0V!sY&v!sY2!$]2%!wFAkp+01m!vE$!wF9i!wFIl!wF=m!{#Ie!uT0lQ!vW1k!vW+!sK-m!sK2l!sK$!ugA!ub$o!sy&!ug7k!ugIn!ug=o!ugES3w!z2'!sX$!u?%3RQ1:Q3t!z#$!uK&20!uKE21f!va$o!uH9!s=%S3x!uKC22!uK<23!uK5S3y!x74!sE$i2?2pc!s:$?!wd,o!u?%!#Dq$1Q!s+$!uK@Q3t!uL-!u5Bf1O1O3S3zQ!td5i2@3ra'!s5$@g01DiS3{g01EJS3|g01FRS3}!#E]%mg01GXS3!xS$og01H\Q1;Q26Q1;!#DS$6!s6$!#bk&!s5&=!s/;!#3I%!sN<1iQ27Q1;O1O3!s$3S40g01I9S41O3S42g01J@S43!{R$O1g01KHS44O4S45O3O2g01LLS46!uA'Q45Q27Q3|O1O4S47eQ47g01MSS48Q3|Q!uk+nQ!uf$20Q42Q!t-%mO1Q!t%%9O3!sl'f0O4Q!t-+nQ49!t-/:eQ4:g01NaS4!#K]$!#6-%21Q3oO2S4<!#:0<21Q3qO2S4=!#6v0S4>!sP6rO2S4?Q3sO3S4@Q31O2S4AO2f=Q4;Q4>Q4Af9!s1$@Q31f8Q1OO4O4!$1>%!sr$!t[$g01O<S4B!uv&1!uv,n!uv+Cg01P@S4DQ!#}09!s%UiO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O2!wF1!w9$Q4BQ4CQ!u\5!s[%^O1S4_O1S4`O1S4aO1S4bO1S4c!st4?!st9!sU%dO1S4eO1S4fO1S4g!sd&3!#5x%S4heQ4heg01QHS4iQ4C!w^%26g01RPS4j!#Pe$S0S4kO2S4lg01T8S4mQ1;Q4kQ2RQ4]O4Q26Q4lQ!s=+3pQ4c!s=52CQ4gO4Q27Q4l!}9'S4nO3S4oeQ4oQ4;Q1EQ2>Q2}p,!$V25!s%~!s%g8O1!s$5S4p!s=7!sI1q!sIC!s$AS4rO1S4sO2S4tO2S4u!y9$EQ2KQ2}!#6>+!sH%vO2S4w!sH'!#jW$=O2S4x!#j,%!sM%yO2S4z!sM&!sB+1HQ1jO1S4{O2S4|O2S4}!sJ64pO1S4~O2S50O2S51!t=/!#3x&2S52!xY$!#7\%CO2S53O2S54!sy7qO1S55O2S56O2S57!ti72Q4r!v0$58O2S59O2S5:!ua01iO2S5;Q2}Q1i!ua%5<O2S5=!sM/g01TXS5>Q1;Q2bQ41Q2=O4S5?O2S5@Q2}Q5?!z]1!$]f'v!wb25AO2S5BO2S5C!tX0!t+&!#vW$!t1,DO2S5E!t1$DQ!sc%FO2S5G!sc7c!s^,HO2S5I!s^$H!ti$wO1S5JO2S5KO2S5L!sf7d!sf,MO2S5N!sf$MQ!v]%OO2S5P!s^7e!s^,QO2S5R!s^$Q!s^&SO2S5T!s^7f!s^,UO2S5V!s^$U!s^&WO2S5X!s^7g!s^,YO2S5Z!s^$Y!s^&[O2S5\!s^7h!s^,]O2S5^!s^$]!s^&_O2S5`!s^7i!s^,aO2S5b!s^$a!s^&cO2S5d!s^64E!s^,eO2S5f!s^$e!s^&gO2S5h!s^7F!s^,!z^$j!s^$i!s^&kO2S5l!s^7G!s^,mO2S5n!s^$m!s^&oO2S5p!s^7H!s^,qO2S5r!s^$q!s^&!{{$t!s^7I!s^,uO2S5v!s^$u!s^&wO2S5x!s^7J!s^,yO2S5z!s^$y!s^&{O2S5|!s^7K!s^,}O2S5~!s^$}!s^%60O2S61!s^7L!s^+62O2S63Q2}Q62!s^&4O2S65!#@X$66O2S67O2S6!sB$9O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NQ4;Q2>Q4t!#jR$p-0!z9$!#jU;g01U4S6O!#jZ6g01UXS6P!#jv8!#k5?!#vb$!uY$Qg01V<S6RQ3C!#j1%S6Sg01VcS6T!sk7f3O6S6UO7Q1oQ3>O1Q6SO8!#jf@i2A4__p!#v%$AS6V!up&!x2'f0O2f!$nC&=f1!#|C/;!s+$AS6Wf!#~t$!$mt;!$l}$S!#;r36XO2!#i/$6!%%0$+01YO3!#ko/!wWIQ!wR9Q!wM:6U!#o_O6XO2S6ZO3Q6Rg01WG!sD$IQ11Q2FO1O3S6[!wk&!wE-!t0ACg01WjS6\!t2&4sO2S6]!xZ+^!x&C!wz'_!wz+f!$%4$?f0Q!vx+O2Q2}f!#?V$!x&7`f0Q2>!wC:O4Q4;Q4wQ6M!|0$KQ4v!#s\%6VQ!xf%M!#mU++01U!x+:!s%%!tu$!s%'26Q36g01XQg01Y=S6a!#Fa$YfS6b!sG$eO2Q!s<$Q!s7&cO2!s1'bO2O3O3g01ZOO2S6c!sv%Q6c!y<'O3O3Q!$&w+[;S6d!sr$!s+$!$''$2O2f4!s2&3O2O4f1!sF%g01[Y!x&$!sF+4O2O4O4!z0Bg01\7!~YV!z/%B!uR$DO2S6eQ6ZO3S6f!z2%\[S6g!sJ,1\O2S6h!#vO&mO2S6i!#v;,!t:?6hQ6RQ6e!zp5!|S:!stAQQ6\!td'4O2S6j!tT'!s}B!}R;!#5486O6!uMH[!uML!tNQ7!tNC!#3:'6jO3!tY~?f8!v%Df!tN<^O8!s$'!#8iBB4__x!#\;$Bi2C4__x3!s4$Ci2D4__x4!s4$D!#47$i2E4__p!sV%Ei2F4__p!sV%FS6k!~b9!#xL%?f3!#4`$1gf2!{4$O2Q2<f2!}K$!$8%%f!$Gt$f6Q2<f4!#53&1Ef8!sj'f4!#5K+1Ef:!s>&7!#5d25!#5d0!s+;!#5|&B!s+$C!s+$D!#66$!s+$E!s+$FS6lf0Q2>Q!%'p$1m!#}3&6!%EN%2s!$Wi%!#6$'fDfTfUp!#zF&YO<!#6t5zQ6L!s/$xQ4yg01]>S6n!~~$<g01]l!s1+^aO3S6o!#BB%pQ3Lg01_Fg01_lO2S6qO4S6r!sq$}Q6K!sz'|Q6pQ!sC%sQ4;Q51Q6J!sC&50!sC,t!sC$4Q6I!s/$2Q53!#8R2<!#PF&1!$E9$O2!s7&p,5Hlast!#=j~!#=jKCQ6R!$,X,!tv$!#=LSQ6\Q3I!s]'!#=9G!#=60f0!tL-!#=3%2C!#=36f0Q5!vgAO4S6u!w\$7Q6H!x&'6!x&,v!sC$:Q6G!sC'9!sC,w!sC$=Q6F!s/$;Q5<!w`y!#4Z@iQ!#Fc-Q!#F@/!#9pCRQ!#;\%!$2z'hO2O3S6x!wiPS6y!#Fx/1m!#Fx0Q1gf1!t&$S6z!#B#8{f0Q3e!%Pj$U!{V~!{VR!#EoS6xQ6\Q!#E_'!{IZ!#6k'Q6z!#ER9f0Q3d!#5t&Hsp!vR1S6|!#5^$5CQ6E!s/$@Q5BQ!#5Y&Q6oQ5?O4!{2$!sE$GQ6D!s/$EQ5F!sN1D!sN/LQ6C!s/$IQ5K!sN1H!sN/PQ6B!s/$NQ5O!sN1M!sN/TQ6A!s/$RQ5S!sN1Q!sN/XQ6@!s/$VQ5W!sN1U!sN/\Q6?!s/$ZQ5[!sN1Y!sN/`Q6>!s/$^Q5_!sN1]!sN/dQ6=!s/$bQ5c!sN1a!sN/hQ6<!s/$fQ5g!sN1e!sN/lQ6;!s/$jQ5k!sN1i!sN/pQ6:!s/$nQ5o!sN1m!sN/tQ69!s/$rQ5s!sN1q!sN/xQ68!s/$vQ5w!sN1u!sN/|Q67!s/$zQ5{!sN1y!sN-61Q66!sN$~Q60!sN1}!sN/5Q31!s/$3Q64!sN062!sN'!#pu&!s$?S6}!s;5!#Y#-g01`RS6~!#qK%2!#qK+o!#qK&70Q4\O2S71!|k%7!#O?$!#~^%!#Yo&6~Q70Q4^O2S7!}<&72!sO>_O2S7!$SI%73!sO>`O2S74!sO&4Q4{!sO;aO2S75!sO&5Q4~!sO;bO2S76!sO&6!$BU$!sO8dO2S77!sO&7Q55!sO;eO2S78!sO&8Q58!sO;fO2S79!sO&9!ul=2aQ4fO1S7:O2S7;!sW&;Q5A!sW=7:O1S7<O2S7=!sW&=!sWA<O1S7>O2S7?!sW&?Q5J!sW>>O1S7@O2S7A!sW&A!uc=2aQ7@O1S7BO2S7C!sW&C!sWABO1S7DO2S7E!sW&E!sWADO1S7FO2S7!$[e%7G!sWAFO1S7HO2S7I!sW&I!sWAHO1S7JO2S7K!sW&K!sWAJO1S7LO2S7M!sW&M!sWALO1S7NO2S7O!sW&O!sWANO1S7PO2S7Q!sW&Q!sWAPO1S7RO2S7S!sW&S!sWARO1S7TO2S7U!sW&U!sWATO1S7VO2S7W!sW&W!sWAVO1S7XO2S7Y!sW&Y!sWAXO1S7ZO2S7[!sW&[!sW'!#zq&!s$QS7\eQ7\eg01aVS7]!t7$6Q4jg01b_S7^Q1;O2S7_Q4mQ!s4$Q4\Q4sO4S7`Q26Q!s@0^!s@&a!s@4_!s@&b!s@4`Q4{O4S7c!s@4aQ4~O4S7d!s@4bQ2CO4S7e!s@4dQ55O4S7f!s@4eQ58O4S7g!s@4f!tj&h!s@37:Q5AO4S7i!s@4<!s@&j!s@4>Q5JO4S7k!s@4@!tP&l!s@4B!s@&m!s@4D!s@&n!s@4F!s@&o!s@4H!s@&p!s@4J!s@&q!s@4L!s@&r!s@4N!s@&s!s@4P!s@&t!s@4R!s@&u!s@4T!s@&v!s@4V!s@&w!s@4X!s@&x!s@4Z!s@&yQ27Q7_O1S7z!$4E4!s$ES7{O2S7|eQ7|Q4!#Xp$!}3'43!$+@%bf0O3S7}!}/&}!#<L%S7~pB!%2C$E!s_9!#z|$!sd$80!sd%80!sd'81!sd%S82!sg<c!sb%!#>h%83!sb+4!sb'5!sb<d!sb%!#>%%86!sb+7!sb'8!sb<e!sb%!#=B%89!sb+:!sb';!sb<f!sb%<!sb&<!#<C%S8=!sb'>!#t'$8?O2S8@O2S8AO2S8BO2!#g-$c>S8Cg01dVS8D!s|$!vc$2Q7~epB0120Q4;Q82Q8BQ1;Q8C!$dE$!sM+81!sM/5Q8A!sM'[!sM04!sM/8Q8@!sM%g01f6S8E!sR07!sR/;Q8?!sy'b!sM0:!sM/>!$`[$g01gTS8Ff0O1Q8=!sH'!#F@0!vm2g01hoS8G!#Ep%4!#Ep'21!#Ep&8H!zX'8!#=b%8I!wn&!zU98GQ8H!zS1J!s_&J!s_G!zK&!#>F%8K!sZG!zC&L!sZ&L!sZG!z;&!#>}%8M!sZG!z3&N!sZ&N!z3&!sZ&!#;h0S8OeQ8Oeg01j4S8P!w&&3!w&,0!w&+Q!#4$22bQ4~!$7E$!s=0!$-G&!sB7c!s=9d!s=9e!s=9fQ5JO4Q!#5=0S8RO2S8SeQ8SQ1Og01k=S8T!$A,$22!v9$7!#=j$lFS8UQ24O2O1S8VO4S8WeQ8Wg01mLS8Xp,2fxQ1[g01nXS8YQ2ig01ohS8ZQ27Q1@Q4kO1O1S8[Q4nQ7{Q8Vp+025Q40Q41!vX&2!vX$Q1N!$G9$23Q1ug020oS8\g0228S8]Q1yO1S8^Q26Q4kQ4D!vY%!s4%8]Q1Q!s4+4g!sK-d!s=,DQ2e!s40f!s40g!s40h!s4,]!s/'c!s84DQ4G!s]/4H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[O1!y]$k!$Iq6!s$MS8_!s,%`Q27g023@S8aO1Q7:Q!{S%!#E-'!#Du'!#Dd'!#DS'!#DB'!#D1'!#Cx'!#Cg'!#CV'!#CE'!#C4'!#B{'!#Bj'!#BY'!#BH'!#B7'!#A~'!#Am'!#A\'!#AK'!#A:'!#A%'!#@p'!#@_'!#@N'7y!s/&!#3U-58!#3U<!sB8c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=84E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=%!#HZX!s$cS8bQ27Q8U!#4]%jQ8UQ8U!#;7$c!sA2!s%&kQ1;O2Q7^O2Q4k!sQ%dO9S8e!$V-&Q3LQ4jg024FS8fQ3!$VD%2S8gQ4mQ!s9,Q!sZ,O4S8hO2Q1FQ8gg025OS8iQ1[Q8YQ2iQ3MQ8ZQ8[g026PS8jQ1N!#<A$g027\!vg$0O2S8kQ8VO!$Xg+8Q8hO3dQ3Ng028<S8lQ1!%tR%0!%T[$!$R8$0f2O1f1f0!$bP&g028ZS8mf3f2O2Q!s/$1O2O3S8n!#m<$!sN%Q8m!&7J$!s/%0O2!sh&0f3O1!sA$!$_=%S8oQ8!%V$$0f4O1!t$$!sB&g029Df2!tO%f0n20010!s#$12!s-%0i2G2b!$$F$Gi2H2b!$:m$Hi2I1n!s1$IS8pQ!uW48opB112G!s+$H!s+$IS8qf0Q19Q3tQ1~Q1NO1S8rQ3LQ1;Q1N!wL%!uR$!sK%!uT$Q19Q8rO2O3dO4i2J1HpB212Jf4!&F1$f0OL!$a&-g029hS8s!#DY%6!#DY+3!#DY'tg02:mS8uQ8eO1S8v!wG%EQ2!vc$24Q!&<6$2<1S8wg02=9Q4ng02>AO2S8xQ8vO2O2Q29O3S8yQ!$c]18!$c]4!tg%?DS8z!#Cx%4Q8tQ8eO4!$c'46!#Bp%4!$eQ3~Q4BQ!u5$@HS8{!u5&|O2O1g02AJS8}Q8!sb%g02BQS8~!sJ%9!uW$uO5!&+4&!x%$2O!$l80!vT+7!vT,4!vT'91Q!vG0!un59!un8Q!ui+5Q91!ui:7!ui&5!ui991Q!u\%Q8}Q91!ss&!uJ9!$g#@8!t7&6!$iM7!s=&!$g;?Q1QO1S92O3S9!$iN9:!}j&94!v&/!#LC&!wA'f0!w=39!w=,6!w=+5!w=C!&B~%S96!w@<7Q95!w@:9!v/&7!w@:5!w@/5!ss&!w@3!u<0:!u<,7!u<+7Q8vf1!u<51|!#58$S98!uE&<!s5%9!y_>8Q97!uE::!uE&8!uE11!uE'7!uE/7!ss&!uE1!yWA<!t/&:!yW9:!yW:!yA;>!ud%:!$yBC!v}+<!v},9!v}+;Q8vf3!v}86!t0%<!t?&?!}[B;!t5&=!t5,:!t5+=!w<:=!v3&!&G%14!w<'=!w</=!sP%!w<4!u047!u0%>!u0&@!s5%?!u3><!u3&>!u3,;!u3+@!u3:>!u3&<!u315!u3'@!u3/@!sP%!u30!yGA@!t,&>!yG9>!yGRB!u|%A!yGD!vk29!s^%BQ!sa3!v_0?!v_&A!v_,>!v_+C!v_:A!uX&!&IH18!v_'C!v_/C!sP%!v_2!tQ-@!tQ&B!tQ,?!tQ+D!tQ:B!tQ&@!tQ19!tQ'D!tQ/D!sP%!tQ-!x0AD!t'&B!x09B!x0RF!}85!~N7!v-'!$sN&D!v-,A!v-+E!v-:E!u%&!&Jq1<!v-&!sx%E!sx,B!sx+F!vH/F!sj%!vH0!t93F!t9&D!sH$S9G!t<+=Q1~!#\0$9H!sH,O3S9If0!#e1&!su$!s[3!tq+F!tq,C!tq+JQ8^!tq+J!t$%27Q8a!$s;$!tv:G!tv&E!v11>Q!tk%!s=%!w]'ef0O1Q9IQ8pQ!#F4&1zQ9H!#F+&y!#F+11z!#F+'9H!#F+%!#F#$S9K!}<'!%0&$y!&ff,y!&ff$9HO3S9L!%'3%9H!sT$!u73I!u7&G!w/&M!u:+@f0!s?,O3i2K1b!v~$Kf1Q1zf0O6!su5H!su&F!v-1?!{<&!s=%O3g02CTS9N!|->J!sp&H!|-9H!|-R!&I[Cf@Q4;!yP'!u|-!t>&G!t>/!&`C4@O4S9OQ!#C['1|f@Q1}O2S9P!%#1,S9Q!sJ221O2S9RQ!#D%$S!u301|f!#7?%T!u<&K!u<5S9UO2S9VO2S9W!~C$4;Q9OQ9WQ!%$j,f@!%$g$9X!t\0Y!t\23qO2S9Z!%$g19[!sJ0rO2S9\!%$a$9]O2S9^!yz&!ts%I!%=%%!u=&f0!tA-!yW%S9_fUQ9Xf8Q3oQ3L!#M3$Q3oQ28!wZ%S9`O6!u@$[Q9]!t,3q!t,5!t|+!t0'afQQ9Zf8Q3q!t0-q!t0-bO6!t#3r!t#13s!sv,cfPQ9\f8Q3r!sv-r!sv-dO6O4O4Q9Oe!u0$QQ9Vg02CnS9e!}8$P!#44/I!#44+F!#44'fg02DLS9gQ8`!yV$O2O1!v^+f<Q1}O1S9hQ3L!tw$!vw'2S9iO6Q9Q!uH'!s?&Q9_Q9i!x,'!s;'!wV,eQ1|fA!t8$f0O6S9ji2L1ApB212L!u<$SQ9UQ!u7&R!#;@&fQ!tp%!|S&1Q92f<Q21O1S9k!tj&9!v3$lO6Q9S!#42&!v|092!v|'Q9l!tq&92!s=$!te&!|'%mf0O6!t`&!|,$f:f1g02EPf1Q28Q28Q3Nf0O5O2i2M2Hr!s{$M!s+$1S9n!#vc+i2N3Hms!sr$N!#6G$i2O4__rc!s4$O!sZ$Ni2P4Hinv!s4$Pf1f0O2n211100001012!#Wv%!sF$Ji2Q3Hf!tC%Q!sSER2H!&iN$R!sRC!#4F%!sL&0!sL-!#Y?$i2S1e!u-$Si2T4Hsok!s4$Ti2U3Hfb!s3$Ui2V3Hv!s3%Vi2W5Hpin!uy%Wi2X4Hsc!%Xv$Xi2Y4Hsc0!s4$Yp+020!w@%!t[$!s51!u2+0!u29!#ZT$!%D%0lQ!%Cs0k!%Cs6lQ!%Ce0k!%Ce,!su1m!su2l!su7m!su2l!su&Q!%?}$!sP-n!su2m!su7o!sK2n!sK$!%Bf@op+021!sy&!#:i51!&7WE!wD$O!%@A;1!#D'DS9of!%Bf+21!u?%!%Bf%u!}M';p+022!uKE23f2!sm%!#=37!s=%S9p!uKD4!uK=5!#;26q!uN5r!sH'!%Bc/21!u<%!%Bc%T!s+$!uH@Q3u!uI-!u273zQ!tO'S9s!tR,!s-$@Q3{!%?Q/oQ4C!yW$!%?,'oQ4C!#gI,9teS9uQ9tQ!%@3020Q70!%?q9!sB$!sj/veS9wQ9vQ!%?o13!#>-%x!%?o=3!#>-%y!#>-2z!sP6rO2S9{!#>4%|!$18$9}O2f?Q4;Q9zQ9}f;!s1$|Q31f:!%?o5!t[$Q4BQ8QQ!%=34!tU$!sD'!%<[39{!sD-!%<;39~eQ9~eQ4iQ8Q!u#%4nO3S:0eS:1Q:0Q4;Q4uQ!$~v3!$d@'!$zm+[O!$[Q5Q6_Q!$vx1!sN2!$Q2$!$vxNW!t79kQ!$hm,!$h`=FfVfWp!%b$&[!$h`<!$gp-!$g_-!$gN-!$bs-!$bb-!$bQ<Q6yQ!$_%/!uE36|O4Q!$SHBQ6~Q8H!$S%$:2!$14$:!$RX:8H!$S%$:!$:n%:3!sO>_O2S:!$RX%:4!sO>`O2S:!$RX%:5!$S%98H!$S%$:!$;U%:!$;U&!sO7bO2S:!$RX%:7!$S%98H!$S%$:!$RX%:8!$S%98H!$S%$:!$<<%:9Q!$I`88H!$S%$::!sO&:!ul=7:O2S:!$Ry%:!$Ry:8HQ7<O2S:!$<{%:<!sO>>O2S:!$SB%:=!$Ri98HQ7@O2S:>!sO&>!uC=7BO2S:!$Sc%:?!sO>DO2S:@!sO&@!sO>FO2S:!$T+%:A!sO>HO2S:B!sO&B!sO>JO2S:!$TM%:C!sO>LO2S:D!sO&D!sO>NO2S:!$Tn%:E!sO>PO2S:F!sO&F!sO>RO2S:!$U7%:G!sO>TO2S:H!sO&H!sO>VO2S:!$>t%:I!sO>XO2S:!$>d%:J!sO>ZO2S:!$>Y%:!$Uy'!$QQY:LeQ:LeQ7]!t&${O2S:MeS:NQ:MQ!$Ht73!$AB&:!$VC%:O!$F2&:PpB!$Ht<3!$AG/:!$VP%:Q!sd+R!sd%S:S!sg<!$AO$:T!sb&T!sb+U!sb'V!sb<!$AW$:!$V5%:W!sb+X!sb'Y!sb<!$A_$:Z!sb&Z!sb+[!sb'\!sb<!$Ag$:]!sb&]!$Ht&:^!sb'_!#>b$:`O2S:aO2S:bO2S:cO2Q!$Fy$!$Hj$3!$Fy%:P!$Fy,:SQ:cQ!$Hj-!sM+R!sM/VQ:bQ!$Hj-!sM+U!sM/YQ:a!tC'E!sM0X!sM/\Q:`Q!$He-!sM+[!sM/_!&&B%!$H`%:^!$H`GQ8GQ8t!y}+d!vW&d!$EtCt!yx1e!s_&e!s_G!yp&f!sZ&f!sZG!yh&g!sZ&g!sZG!y`&h!sZ&h!sZG!yX&i!sZ&i!$HA?:jeQ:jeQ!$H<'5!#Y4+!$Db$O4Q8RO2S:keS:lQ:kQ1OQ!$FI'!$%O$VO4S:meS:nQ:mQ!$F2+!$0f%8ZQ!$Es17!$Es/!$$D$Q1S!#JI%5Q1uQ8\Q!$Ea=TO1Q!$@E%:o!#gv&Q7:Q!$3r,!$3b,8dO9S:p!$3B-!$3,3!sE,O4S:qO!$3,%Q!$3$6Q8jQ1S!uI'!$2n3:q!$2n$!#h_-3uQ1~Q1SO1S:!$/m'SO!$/m1u!#hg':r!#hg/!$/h:!#ya+8!x$,5!#^6&:sQ8uQ:pO1S:t!$/^7Q8wQ8xQ:tO2O!$/J%:uQ!$%B0Q!#rP-6Q:sQ:p!#o-68!x-&!$'54~Q4BQ:sQ8{!t[&v!#m%&:s!sX%8~!s@&wO!$-zH95Q!uI0:uQ!$&2B!u+99!u+&!$&2<!t|,!$&2&!tt:!#Rh@:!t7&8!#U38!s=%S:!%nd@!{a$S:yO3S:z!#U72!$&f2S:{!~H'!ve'f!$-F3;!yN,8!yN+|!v{4!#VD1=!$-F%:}!w:<9Q:|!w::;!v%&9!y@:|!w:-:|!ss&!w:3!xw';Q:t!$-+,!tz+98Q9:O3S:~!tq<:!sd$!tq8<!tq&!$+i1!$,r';!y,/;!sP%!tq2!x}A>!t/&<!x}9!s=%S;0!x}5!xg6!$&F1S;!$,l99@Q:t!$,R,!vK,!$,I&A!xG&;2!vT<=!yP&?!yP,<!yP';3!vn:?!ue&=!ue1!$,L&;3!vn-;!sz$=!vn5!u&2>Q9AO3S;!#4\<>!ty&@!ty,=!ty+!~p;@!ty&!$+31!$,:&;!~p/;!~p$>!ty1!xgAB!t,&@!xg9!s=%S;6!xgG!wz%Df1O2S;7!xs38!xs6!v_0BQ;7O3S;9!v_<A!v_&C!v_,@!v_+:!v_:C!uX&A!uX1!$,:&;:!v_/:!sP%!v_2!tQ-BQ9E!t7:D!t7&!$'s1!$+x'E!}[/E!sP%!t7-!wnAF!t'&D!wn9!$%y%;;!wnMH!#eQ5;<!}`7!ur'DQ9J!ur:G!tm&!$%Y1!$+d0G!w},D!w}+=!wE/=!sj%!v40!t93H!t9&!$#M$S;>!t<+=!$&o%!s@'?O3S;@!$+_1!sV0!tl/H!tl,E!tl+A!$+_,;A!t'%!$+_0S;B!tt7I!tt&G!v/1!$+b&!$&h%;CO!$+e/;@Q9KQ!$'UBK!t&&I!sk&D!t,+!$'U%!s?'E!#vz&!$'S=J!ss&!$&a1?!$&a/S;FO3Q!$'Q?L!sn&J!z_9!s=%S;G!z_MN!z_7H!z_1!$'W-!u~/!tD&!v#'I!tD%!$'C$!$&}-9RQ:yO3S;J!tR0!$&j'M!tR7KO2S;LO2S;M!$&j,;M!s/$YQ!$%`1K!$%`$9_fWQ9XQ!$%&<K!$%&$9afSQ9ZQ!$$I3K!$$I$9cfRQ9\Q!$#q-S;N!sz$QQ;LQ!$#o7K!{D,H!{D+OQ9gQ:o!$#j4Q9hQ!$#R&9jpB!#~g&;JQ;K!#~g2!sm+!#~g':yQ!#~`':yO2S;PO6Q;J!uE&:yQ!#~`,:y!#~`';P!wF&:y!s=$eQ!#~V/!#}|-!s9$!#}u%!s+$!#}m%!s+$P!#|dGQ!sLH!#}Xc!tl$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Yp+022!#||02!#||R!#{30!#{]/m!#{]&1!#{30!sK0n!sK$Q!#y?3v!#y?+vQ!#y?1!sW$!#wH<W!#wH+WQ!#wHEvp!#wH1!#w,5!#vQ$!#uk$!#rZ$!#a-$!#Uk$!#UQaV!tR&!#UQEW!#UQ+;Q!#UQI;R!#UQ?!sE,O4S;S!#UQDV!#UQ;;S!#UQ5vQ1~Q1VO1S;T!#UQ&V!#UQ2v!#UQ';T!#UQK!#U7$;RO1S;U!#U7>;UO!#U7';V!#U7C;R!#U79!wl$!#U7?!t[%W!#U75!s@%XO!#U7K!uI0;V!#U7C!u+99!u+&!#U7<!t|,!#U7&!tt:!#U7C!t7$!#U7%!#TxCWO1S;YO3S;ZQ!#TX@:|!v&4!#T#B!v&9;!tq&!#T#<!x$-!#T#%!v&4!wg';Q;U!#T#,;VQ!#SqB!tc9<!tc&!#Sq<!wg-!#Sq%!tc2!#SqC!t/$!#Sq%!#SZ6;ZQ!#S:=;U!#S:,;VQ!#R{?;3!u^:?!tU&!#Ra<!u^,!#Ra&!u^4!tQ+!#RS>;!{r;@!tQ&!#R9<!tQ-!#R9%!tQ0!#R9C!t,$!#R9%!#Qz6;ZQ!#QN:;VQ!#Q@?;:!uL:C!tE&!#P~<!uL-!#P~%!uL2!#P~2!t79D!t7&!#P~<!zh-!#P~%!t7-!#P~C!t'$!#P~%!#Pg6;ZQ!#P>E!u29G!t,&!#P>9;=!vC/!#O|%!u20!sw3H!sw&!#Ob&[Q!#Oe$\!#Oe2[Q!#No;!sg$!#No%!#NX3\!#NXI!sk$!#K>&]Q!#NBJ!s]$!#NB%!#N'G!sW$!#N'%!#Ml6;ZQ!#MC?]Q!#M+?!#8Y$^Q!#L[$_O2S;`!#L[-`Q!#K9+_!#K92!#J0$;Q!#JwM^!#Jw;;Q!#Jw+;Y!#Jw+;YO2S;aO6Q;!#N/&;Y!#Jw-;Y!#Jw+a!uP&;Y!s=$!#Jw~!#Jw~!#Jw~!#Jw?!tt-2!s/$!s'$!sFCi2Z2K!z;%Zi2[2K9!s2$[!uJ+!t@:i2\2K8!s2$\!uv7!sR%i2]3HfP!sM$]i2^3HfS!s3$^!t-E_3_H!%#6$_!sSE`3_H!s3%`!sSEa2_H!s2$a!sR=i2b4Hcf'!wd$bi2c5HPBL!s5%ci2d4Hsp!s4%di2e3BLd!s3$!$O-$Ji2f3TD!s9%f!s9'g3T!sL&g!s9%!sX%i2h3BL!$Qo$h!sX-gi2i3T!s?&ii2j3Cp!$`G$ji2k5C594!uH%k!uhEl5C593!yc%l!wu=!sU'm3C1!sS%m!sSEn3C!tW&n!xw?o1a!u@$oi2p3_H!z1%pi2q2M!y6%q!t9Er2M!yU%r!sRC!s+$_!sLH`!sLHa!tlEs3Ha!$V=$s!sSEt3Hs!&h?$t!sS'!#3k6212o!tN%i2u2H!&1h$u!t,Ev4HPB!&gf$v!sTEw3HS!sS%w!x1?x3H!{h&xi2y3HG!$XO$yi2z2MF!s2$z!t;E{3HAG!s3${!sSE|3HRC!s3$|!sSE}2HB!s2$}!vq=i2~3HF!u<%~i302HKpB0130i312H!u;$31i325Hcase!s5$2i331X!s1$3i341m!s1$4i352m1!s2$5i364regs!s4$!|H%@!s+$?o").
Qed.

(* [comment removed for export] *)
Lemma lt_blk : forall (pc : word) regs m1 m X,
  (pc = ((waddr! (AddrU.f__tr_flush_block + 0x354)) : word) \/ pc = ((waddr! (AddrU.f__tr_flush_block + 0x584)) : word) \/ pc = ((waddr! (AddrU.f__tr_flush_block + 0xa18)) : word)) ->
  FI m1 m X -> KRW regs ->
  exists R,
    msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R LPC m s6u_rom)
    /\ KRW R /\ (forall r : reg, reg_in r ([] : list reg) = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_5 ()) [] "#,-^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002YQ!sr$3ES1;!si$!sa&<O1S1=Q1:O2S1>Q!sS$3jS1?Q10Q11Q15!sN%@O1S1ApB1!tm$BQ1Bg004Lg005lS1Cg006aS1DQ1:f4g007;S1EQ19g007^S1F!u52Q1;!s%12!s+'!s%%!td$GO1S1HO1S1IO1S1JO1!s$1S1K!s1,Lg008<S1Mg008XS1NQ19Q1LO2dO3Q1:eO3Q1CQ!to&Q!tj$Q!te3;!tq7!tE4!tB,OQ1MQ!t8&O!t80!t5:;!s/1;!s;4H!t57P!s3/Q!tB-Q!tB-O2O2g009;S1Rp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g00:BS!sE$S!s?$p,4lastf5O4f1Q!ssJ5f4f3!ss$6FS1Tg00;JS1Ug00<KS1V!w0C!v<;!zb&W!s,%X!v51YO1S1ZO!vK2[!t:7;Q!sO5\!tc:;Q1Y!sR1O1S1]!u}0!uw/f5f4O;Q!uk$=WS1^f5O1!s5%?0S1_g00@7!vR6O4S1`f6f5O3!sT%A?S1af5g00BCS1bQ1b!sN$!tu$!~'$cO2S1d!u,7!~Y$e!u$-2S1f!sO7G!uD%g!uO,h!yW$g00B`S1i!zx$A!xV%f0O1g00C9S1jQ!~^%kO3O1S1lQ!sP'f7f1O1Q!s?%!~{%i201xpB1120O2!zT&C[S1mQ1>!s%$Tg00D5S1nQ1Vg00E8S1op,2fxf9f:f7g00F9S1pO5Q!s>'0g02F[S1qf7Q1pO!vP%Q!zr60O4S1rQ10Q1=O1S1sQ1Dg00IIS1tg00IiS1uf0g00KPS1vQ1sO1S1w!tq$L0S1xO3S1y!}t%g00GDS1z!|4$2S1{Q1zf;f1O2O3!u_'11r!u_$1O2O2i221RpB0122O2f0Q1UQ1VQ1[Q1\Q!yU?7f6!yU$Q1^f8!yP$Q1_Q1`f9f8!u_&af8Q1fQ!wr&Q!wF/:!wF4!wA/!s}&9!s}/:f9!s}+9!s};;!s}>Q!x9-Q!x4$!wo+=f>f;Q!x&1Q1q!s:&!tE&rQ1sQ!w,'Q!vw%?!vw/!vr,!vm/^f;!u=/=f<!u=+<!u=;>!u=@!sq'>f=!sq+=!sq;?!sq<!v->AfBf?!v-6?!v-CC!v-E!u1$@f?!u1+@!u1;B!u1>!s`$A!s`;C!s`:!ui>EfFfC!ui6C!uiCG!uiEafC!tx;F!tx:p,3HLbg00LP!}9%!}2/O4!t\$Tg00MRS1|g00MnS1}p,1SO2S1~Q!s:$NLS2!}l$g00NiS21O2S22g00P1S23!#6e&!#:J$24!s6$!#@l1!sB&5O1S26!s2%7O1S28O2S29O2O2S2:!tZ%Q1|Q1}g00PNS2;p,1pO!t>$<Q1|Q20Q!s:'!u8&2S2=Q29O2S2>O2S2?!si$C!sS$2!sS+O2!s7$=!uO%O2S2@!um%Q[S2Ap,1FQ!uX%!u3$I!t@%B!s3$!u&$C!w~%!sQ5!#<V4!s2/<!#9[%2D!#9f'2E!#:B,2FQ24!t%A;Q!sX1G!sB$4O1S2HO3!s]+!v313!#5T$S2IO2S2JO2S2K!zq>JfKfH!zq6H!zqCL!zqD2:Q2K!uV$?Q2J!tR>NfOfL!tR6L!tRCP!tRE!tI%TQ2@Q2I!tR>RfSfP!tR6P!tRCT!tRE@Q2Ig00Rd!#;[HRfQfJO<!zc%SiS2L!s^/fR!sU'fQO8!sK%U4S2MQ1V!sB%fQ!~:$g00V>S2NfQ!#Bq&WUS2O!sM'p!sM&Q1_!tY-fR!#6Q'!sr$Q21!s7,!z%4!u|$!#An'!sg%0!#49'S2P!#4R+T!#=B?!s$'!wp$!ue1S!ue+R!ue$Q!u`%!s=$fR!u9%2NfR!#;f$!uV%!sV'!uV6S!uE+S!uV3S!uV8!u;/U!u;F!yz>WfXfU!yz6U!yzCY!yzE!vS1U!vS+T!vS/V!vS$U!vS+U!vS/V!sV$U!vS7V!vB+V!vS3V!vSDX!vSH!tq'W!tq$V!tq+V!tq/W!tq$V!tq7W!t`+W!tq3W!tqDY!tqD!xD>[f\fY!xD6Y!xDC]!xDE!v1$Y!v1$X!v1+Y!v1/Z!v1$Y!v17Z!ux+Z!v13Z!v1D\!v1F!t\$Z!t\/[!t\$Z!t\7[!tK+[!t\3[!t\D]!t\B!we>_f`f]!we6]!weCa!weENf\!ut/^!ut$]!ut7^!uc+^!ut3^!utD`!utD!tP'_!tP$^!tP7_!t?+_!tP3_!tPDa!#N$A!wD<cfdfa!wD6a!wDCe!wDE!uh$a!uh$`!uh7b!uW+b!uh3b!uhDd!#PjD!t;0c!t&+c!t;3c!t;De!#Q$Xgfhfe!v{6e!v{Ci!#MxE!uS/e!uB+f!uS3f!uSDh!#Q>Bafg!s|3g!s|Di!#QIVkflfi!vO6i!vOCm!#N^Fi!u<3j!u<Dl!#QTBk!siDm!#Q]Tofpfm!u}6m!u}Cq!u}Gm!u%Dp!u%:g00X^!#GJHofnfg!#GJ&YeS2QQ1VfoQ2Bg00ZgS2RQ!s%7g00[FS2S!#NM$TO1S2UO1S2VO1S2WO1S2XO1S2YO1S2Zg00[eS2[fnO1O5Q1TQ!t4+!#Nh+6!#NY$\Q2!#<B+!sS2FQ2Tg00]@S2]!sr6GQ2Vg00^ZS2^!sE%g00`6S2_!sG&!s|&!t=$3O1!u@$S!v|'g00a9S2`g002;S2ag00bKS2b!sp$2O7!#8r/!tA$pQ2B!t|$[fo!t[1pQ!u>=p!u>%Q2]!s\6GQ2VQ2^!s@&!u/%p!u/BQ2`Q2aQ2b!s\$!tx+!zu>tfufr!zu6r!zuCv!#9BD!u@$r!v8,q!uZ1s!v8>s!v8,r!s@4!v8'r!v8-s!v8Lr!v81!s~'t!t\>t!t\,s!s@4!t\'s!t\-t!t\Ls!t\,!wl>xfyfv!wl6v!wlCz!wlJv!ut>w!ut,v!s@4!ut'v!ut-w!utLv!ut/!s|'x!t>,w!t>1x!t>,w!t>-x!t>Lw!t>'!w2>|f}fz!w26z!w2C~!w2Jz!uV,y!uV1{!uV,z!uV-{!uVLz!uV,!sz'|!sz,{!sz-|!szL{!sz%!vP=p+01Ap+01Bf~!vV6~!vVBp+01C!vYJ~!uC,}!uC,p+01@!uFL~!uF%g00cjS2c!sf&Ap,1S!so$g00e2S2dfVO6!t-,AQ!#f0'fLS2eQ2d!#:C$fQ2H!#:&$g^S2g!s>$!t;%g00i1S2h!tm&dO2!tF&jIS2i!s~&B!tF'AQ2dfW!tA/BQ20Q2fQ24O2!t3%Q!t-3kQS2j!sd'!t-%Q!t%+C!t%'Bg00liS2kfX!t-/C!t-$!#<d$2eQ2kO1O2!t<3k!t<'Q!t7%BQ2k!t7'!vZ'D!t7'Cg00nCS2lfY!t7/D!t4/l!vU%m!t2-l!t2,h!tg&l!uC3E!t2'DQ2lfZ!t,/E!u>$m!u03l!u02D!s|+g00o]S2nQ24Q28O2g010ES2oQ1}!sk$S2p!#jS$!sD$Q!s?&9O2!z^+000!sH'!sV$qg010aS2rg011=S2s!t%%f1O3pB0000i232Ha!{6$3Q2qQ2r!sf'!s}/!sC$!te$1FQ17O1S2tO2Q!t],t!t],3!t1$tO2S2u!th2!t-%!tS&t!tS,!tM7u!tM21Mi246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S2v!tM$aQ1vg011aS2wO1g012MS2xQ!s3'mS2yQ2af!x|$zg013KS2{Q2a!sE$3iS2|g014MS2}!s;'58S2~g015WS30Q30g0167S31g016WS32!{z$17BS33!s1&eS34!tX$3O2S35g018HS36!s9$F!#mn,XO1S37!#mh%38O2O3g018kS39Q!ss$!s+'5Q!sd02Q!s\,:O2O3!sE&!y+$3;O3O4g019RS3<O7g01:2Q!uE&Q31O2S3=g01:Tf0f2g01;FS3>Q1tg01;`S3?O2S3@Q1D!s9%<@f0f2O2Q3?O3dg01<l!tX$}f1O3O4S3Ai284__ff!wN$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y,$;!sr$D!u3$0f0Q3!{`$0!s3&:!~w&O3!y=$;f!~-$O1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~c$38O2S3B!#4',!t,+S3C!w?$=KS3!sY$3C!s_$!~H'Hf0!~?&1F!$0+,!s%%!$-+-1S3E!#5{&1=iS3Fp+01G!#8H$i2>1z!uk$>f4Q3Bf0!#3T-GQ3B!t3&!sj'Q!se%F!#;O%!{F-!{4$Q!{<&Q2zQ!{$&Q2|!xW+2~Q!zl$Q31Q!zb$!yb:!$6z4!s%%4O1S3GO1S3HO1S3I!uY,!$8W%S3K!z9%!zjD!sW+L!sW%!z_$Q3<O7Q3=Q3A!yO%!yC%!y:%!y29K!y2/L!y2:!y#%!xp8KO2S3M!xp/!sk'S3NO3Q!xk&N!xk0J!xk5!#{A$O1S3O!x\+?IS3Pp+0!#yk$O7!xW&5Q3M!xW1IQ3M!xW'!se&Q!s`%H!xW~!xW%!s%/!$5Q+3Q!s/'R!x?J!sW+S!x?aR!x?/S!x?URO2S3T!x?/!sk'S3U!x?,U!x?0L!x?/3IO1S3V!x5+@iS3Wp+01K!x53T!x51KQ3T!x5'!se&Q!s`%J!s`&,3HspQ1TQ1|g01BGS3X!$;6$2S3YQ1|!$:s$29O2S3ZO2S3[p,4HPBL!#<Y$!#Yg%2p,3Hcfg01CW!#Y9$!$?a&!#Z91!su%3XO7Q1TQ3[Q1!$#s'!$</&3XO2S3\Q3XO3S3]!tj$a!sw%Q!s=+^!s=$!$&W&3\O2!tz'p!$&S&3_!sG'=!sG0!#O,+!sL$`O2S3aO2S3bO2S3c!#IA@Sp+01Tp+01Q!#ID4!s=,!#IG@U!#IGC3[Q3c!v@$]Q3b!taA!x=$X!s~$!ta9U!taF!#x>D!tX&TQ3^Q3a!taA[p+01\!s~$!ta9Y!taF!#t[D!tX&TQ3_Q3`!taA_p+01`!s~$!ta9]!taF!#qWD!tX&T!s`'!s]%Q1EQ1=Q2CQ1MO3S3dO2g00HES3e!#3D$!tE&!sZ61FQ!#:~$f!sb&gO2Q3e!$Ay%!s`%!t974!sU&h!sU$Q1dO1S3iO3!#U4>p+01cp+01d!sq&!vF7a!vFF!#pYAp+01[!u,0cQ3d!uN&!v,9dQ!uoBdQ!ua%!uY&!sd1e!sdCe!sd,!v=Agp+01h!sY%!v=8e!v=F!#osE!tj-g!u3Ch!u3,g02Gl!sN&Q1}O2g02HNS3jQ1DQ2a!s@-3S3kg02I1!sT/S3lO2Q3lQ1tQ3jQ3k!v'Anp+01op+01l!v'4tQ1:f2!$Th6;Q!$S%/3m!zh&n!$T-6!$V1+3o!sN&pn010!s#$20000!tM,!w;@20!w;B1!ue$!$Vr%!uT$!t^'L!tG&qO3S3r!sJ9O!sJ&s!wb'!sD0Q!sD&tO3O2S3u!vuAo!t}$p+01!#p,$S3v!vx-3n!s@,!uhA1!uh7S3w!}?1i!t~,oQ!uZ%xQ3!sp$3q!sv$!tz>21f1!s`%!tw%y!tw4!s@'z!tzA3!tz9{!tz,i2?2pc!s4$?g02INS3|g01EJS3}g01FRS3~!#A+%mg01GXS4!vb$og01H\!#[X$K0S41!{n$1SQ!s0$!#^W+!s5%1}!s/;!|6'!sN<dQ1vQ2aO1O3!s$3S42g01I9S4!s3$4g01J@S45!zz$O1g01KHS46O4S47O3S48g02IoS49Q3?g02K7S4:g01P@S4;Q!#so9!s%dZO1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4Yg0228S4ZQ1}O1O4S4[Q1vQ3}O1f2!#5+$g01O<S4\Q47Q4YO2Q!s1&!sY&2O3S4]eQ!y5,!sD$[O4eg01DiS4^Q3}Q48O2S4_O6g01LLS4`!sT01!sI$!tI+O3S4aO4S4beQ4bg01MSS4cQ3}!t4,nQ!z>$20Q44Q!xY%mO1Q!xT%dO3S4eQ4af0O4Q!t:+nQ4dQ!t#%feQ4fg01NaS4g!#8=-21Q3dO2S4h!#;u<21Q3gO2S4i!#9,0S4j!sP6hO2S4kQ3iO3S4lQ2rO2S4mO2f=Q4gQ4jQ4mf9!s1$lQ2rf8Q1MO4O4!$/#%!sr$!t[$!w>$!uj$1!uj,n!uj+nQ4;Q!x\%oO2!u+1!tw$!sf$n!x1$S4p!sG2k!sG-!{j-!y;%qO1S4rO1S4sO1S4t!t,&2rO2O2O2S4ueQ4ueg01QHS4vQ4n!tt&1g01RPS4w!y]%S0S4xO2S4yg01T8S4zQ2aQ4xQ2CQ4oO4Q41Q4yQ!s=+3fQ4Y!s=524Q4tO4Q1vQ4y!~n'S4{O3S4|eS4}Q4|Q4g!uT$~Q2op,!$N^5!s%~!s%g8!#=Y+!#=c,4~!s=7!sI050!sIC!s$AS5!s'$2O2S53O2S5!$Ul%Q2<Q2!$$J,!sH%5O2S56!sH&!#fT$1}O2S57!#gQ%!sM%8O2S59!sM&!sB+1FQ1eO1S5:O2S5;O2S5<!sJ64~O1S5=O2S5>O2S5?!t=/!}4'2S5@!xY$!#9<$24O2S5AO2S5B!sy650O1S5CO2S5DO2S5E!ti72Q5!v0&FO2S5GO2S5H!ua1dO2S5I!sZ$d!ua&JO2S5K!sM/g01TXS5LQ2aQ2SQ43Q1}O4S5MO2S5NQ2oQ5M!#CI3;Q12Q3G!wb3OO2S5PO2S5Q!tX0!t+&!#s{$!t1,RO2S5S!t1$RQ!sc%TO2S5U!sc7T!s^,VO2S5W!s^$VQ1FQ3HO1S5XO2S5YO2S5Z!sf7U!sf,[O2S5\!sf$[Q!v]%]O2S5^!s^7V!s^,_O2S5`!s^$_!s^&aO2S5b!s^7W!s^,cO2S5d!s^$c!s^&eO2S5f!s^7X!s^,gO2S5h!s^$g!s^&iO2S5j!s^7Y!s^,kO2S5l!s^$k!s^&mO2S5n!s^7Z!s^,oO2S5p!s^$o!s^&qO2S5r!s^64<!s^,sO2S5t!s^$s!s^&uO2S5v!s^7=!s^,wO2S5x!s^$w!s^&yO2S5z!s^7>!s^,{O2S5|!s^${!s^&!~4$~!s^7?!s^+60O2S61Q2oQ60!s^%62O2S63!s^7@!s^,4O2S65!s^$4!s^&6O2S67!s^7A!s^,8O2S69!s^$8!s^&:O2S6;!s^7B!s^,<O2S6=!s^$<!s^&>O2S6?!s^7C!s^,@O2S6A!s^$@!s^&BO2S6C!#=l$6DO2S6EO2S6!sB$GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\Q4gQ1~Q53!#g^$p-0Q!#ga?g01U4S6]!#gf6g01UXS6^!#h&7!#hA@!#gH$}O2S6_g01V<S6`Q35!#g=%S6ag01VcS6b!sk7f3O6S6cO7Q1jQ30O1Q6aO8!#gr@i2@4__p!#sM$@S6d!up'!x2&f0O2f!$fo%1}f1!#yg/;!s+$@S6ef0Q1|!$fH=!$eQ$D!#;r36fO2!#f;$6gp!#~b%YO3!#h{/!wWIQ!wR9Q!wM:6c!#lkO6fO2S6hO3Q6`g01WG!sD$;Q11Q27O1O3S6i!wk&!wE-!t0A5g01WjS6j!t2&5!~H$k!xZ+l!x&C!wz'm!wz+f1!wM%f0Q!vx+O2Q2of!#?V$!x&7nf0Q1~!wC:O4S6oQ4gQ56Q6[Q4gQ2<Q55!#pk%6dQ!xi$2>!#jd++01U!sj1S6p!x2+!s%%Q2a!s%,41Q2wg01XQS6qg01Y=S6r!#Fm$YfS6s!sM$VO2Q!s<$Q!s7&TO2!s1'!~G$tO3O3g01ZOS6uO2S6v!t#%Q6v!yK'O3O3Q!$$R+[;S6w!sx$!s+$!$$^$2O2f4!s2&3O2S6xO4f1!sI%g01[YS6y!x?$!sL+4O2S6zO4O4!zHBg01\7!~qV!zG%4!tr$5O2S6{Q6hO3S6|!zJ%\[S6}!sJ,1WO2S6~!#3Q&hO2S70!#s_+!t:@6~Q6`Q6{!{0+S71!#3R+]!u3U6_Q6j!tg'4O2S72!{E'73!t$C!}p;!#5R86O6!uSH!}]'S74!#6#-!tQg7O6S75!#3^I72O3!t_26!t_s8O6S7!xbC|!tT28!tT/lO8!s$'!#9>BA4__x!#^L$Ai2B4__x3!s4$Bi2C4__x4!s4$C!#4d$i2D4__p!sV%Di2E4__p!sV%ES79!#318!#v,%0f3!#55$1bf2!{I$O2Q1|f2f3!#5E%Q1}f!$E+$f6Q1|f4!#5`&1Tf8!sj'f4!#5x+1Tf:!s>&7!#6925!#690!s+;!#6Q&A!s+$B!s+$C!#6c$!s+$D!s+$ES7:f0Q1~Q!$|q$1h!#zl&7;p!%3F+!$@C$!#6R%fDfTfUp+01!s'$YO<!#7I0Q4gQ59Q6Z!s/$7Q58g01]>S7<!vS$|g01]l!s1+^aO3S7=!#Bo$7>Q3>g01_Fg01_lO2S7?O4S7@!sq$<Q6Y!sz';Q7>Q!sC%A!s:$?Q6X!sC'>!sC,B!s:$BQ6W!s/$@Q5A!#8|11|!#lA'!$C2$O2S7C!s:&p,5Hlast!#>B~!#>BK5Q6`!$'<,!ty$!#=|SQ6jQ3;!s]'!#=iG!#=f0f0!tL-!#=c%24!#=c6f0Q5@!vg@O4S7D!w_$EQ6V!x,'D!x,,E!s:$HQ6U!sC'G!sC,F!s:$KQ6T!s/$IQ5J!w`y!vq@70Q!#G;-Q!#Fp/!#:,C`Q!#;t%!$0^'cO2O3S7G!wiPS7H!#GP0h!#GP0Q1bf1!t&$S7I!#BW77Jf0Q3Z!%F/$U!{V~!{VR!#FGS7GQ6jQ!#F7'!{IZ!#6n'Q7I!#F&9f0Q3Y!#5w&Hsp!#E=17K!#5a%QQ6S!s/$NQ5PQ!#5\&Q7=Q5MO4!{2$!sE$UQ6R!s/$SQ5T!sN1R!sN/ZQ6Q!s/$WQ5Y!sN1V!sN/^Q6P!s/$\Q5]!sN1[!sN/bQ6O!s/$`Q5a!sN1_!sN/fQ6N!s/$dQ5e!sN1c!sN/jQ6M!s/$hQ5i!sN1g!sN/nQ6L!s/$lQ5m!sN1k!sN/rQ6K!s/$pQ5q!sN1o!sN/vQ6J!s/$tQ5u!sN1s!sN/zQ6I!s/$xQ5y!sN1w!sN/~Q6H!s/$|Q5}!sN1{!sN-63Q6G!s/$1Q62!sN060!sN/7Q6F!s/$5Q66!sN14!sN/;Q6E!s/$9Q6:!sN18!sN/?Q6D!s/$=Q6>!sN1<!sN/CQ2r!s/$AQ6B!sN1@!sN'!#na&!s$?S7L!s73!s\$!#YZ-g01`RS7N!#o?%2!#o?+o!#o?&7OQ4SO2S7P!|n&P!|n$!$,\%!#ZJ&7NQ7OQ4TO2S7Q!sO&Q!sO>UO2S7R!sO&R!sO>VO2S7S!sO&SQ5:!sO;WO2S7T!sO&TQ5=!sO;XO2S7U!sO&U!$@<$!sO8qO2S7V!sO&VQ5C!sO;rO2S7W!sO&WQ5F!sO;sO2S7X!sO&X!ul=2RQ4sO1S7YO2S7Z!sW&ZQ5O!sW=7YO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^Q5X!sW>]O1S7_O2S7`!sW&`!uc=2RQ7_O1S7aO2S7b!sW&b!sWAaO1S7cO2S7d!sW&d!sWAcO1S7eO2S7f!sW&f!sWAeO1S7gO2S7h!sW&h!sWAgO1S7iO2S7j!sW&j!sWAiO1S7kO2S7l!sW&l!sWAkO1S7mO2S7n!sW&n!sWAmO1S7oO2S7p!sW&p!sWAoO1S7!{5$r!sW&r!sWAqO1S7!zl$!$[|%7t!sWA!zl$uO2S7v!sW&v!sWAuO1S7wO2S7x!sW&x!sWAwO1S7yO2S7z!sW&z!sW'!#{O&!s$QS7{eQ7{eg01aVS7|Q7OQ41Q4wg01b_S7}Q2!zy$~Q4zQ!s4$Q4SQ52O4S80Q41Q!s@0T!s@&1!s@4U!s@&2!s@4VQ5:O4S83!s@4WQ5=O4S84!s@4XQ24O4S85!s@4qQ5CO4S86!s@4!x[$4S87!s@4s!tj&8!s@37YQ5OO4S89!s@4[!s@&:!s@4]Q5XO4S8;!s@4_!tP&<!s@4a!s@&=!s@4c!s@&>!s@4e!s@&?!s@4g!s@&@!s@4i!s@&A!s@4k!s@&B!s@4m!s@&C!s@4o!s@&D!s@4q!s@&E!s@4s!s@&F!s@4u!s@&G!s@4w!s@&H!s@4y!s@&IQ1vQ7~O1S8J!$6X4!s$ES8KO2S8LeQ8LQ4gQ2!#l'+!#>H$21Q2Sf0O3S8M!}/%8M!#<L%S8NpB!%-Y$T!s_9!#{W$!sd%O!sd&O!sd+P!sd%S8Q!sg<T!sb%!#>h%8R!sb+S!sb'T!sb<U!sb%!#>%%8U!sb+V!sb'W!sb<V!sb%!#=B%8X!sb+Y!sb'Z!sb<W!sb%[!sb&[!#<C%S8\!sb']!#t^$8^O2S8_O2S8`O2S8aO2!#gO$c>S8bg01dVS8c!s|$!vc$2Q8NepB0120Q4gQ8QQ8aQ2aQ8b!$bD$!sM,P!sM/TQ8`!sM'P!sM0S!sM/WQ8_!sM%g01f6S8d!sR0V!sR/ZQ8^!sy'W!sM0Y!sM/]!$^B$g01gTS8ef0O1Q8\!sH'!#FC0!vm2g01hoS8f!#Ep%4!#Ep'21!#Ep&8g!zX+!#=b%8h!wn&!zU98fQ8g!zS1i!s_&i!s_G!zK&!#>F%8j!sZG!zC&k!sZ&k!sZG!z;&!#>}%8l!sZG!z3&m!sZ&m!z3&!sZ&!#;h0S8neQ8neg01j4S8o!w&&3!w&,0!w&+p!#4$22SQ5=O!#:73!$-z&!sB8T!s=9U!s=9V!s=9WQ5XO4Q!#5=0S8qO2S8reS8sQ8rQ1Mg01k=S8t!$>r$22Q8gQ1v!#=m$lFS8uQ1tO2O1S8vO4S8weS8xQ8wg01mLS8yp,2fxQ1Vg01nXS8zQ2ZQ41Q1tQ3?Q1vQ1!$>h$8{!s3$?Q4xO1O1S8|Q4{Q8KQ8vp+025Q42Q43!vl&2!vl$Q1LQ3q!w/%1pg020oS8}Q4ZQ3mO1S8~Q41Q4xQ4;!$2d%!s4+!vy%!s9,t!sB-U!sP0V!s40W!s40X!s40Y!s4,o!s/'Y!sF,4=!sT/4>!s40?!s40@!s40A!s40B!s40C!s40D!s40E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40RO1!ys$x!$LE6!s$QS90Q1vg023@S91O1Q7!wU$7~Q!#ED'!#E3'!#Dz'!#Di'!#DX'!#DG'!#D6'!#C}'!#Cl'!#C['!#CJ'!#C9'!#C$'!#Bo'!#B^'!#BM'!#B<'!#B''!#Ar'!#Aa'!#AP'!#A?'!#A-'!#@u'!#@d'8I!s/&!#3k/F!#3k=F!#3k8F!#3k8F!#3k8F!#3k8!s=7X!s=9Y!s=9Z!s=84<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=%!#HpX!s$cS92Q1vQ8u!#4Z%wQ8uQ8uO2O1S93!sA2!s%&xQ2aO2Q7}O2Q4x!sQ%4O9S95Q4aQ3>Q4wg024FS96Q2x!$UJ$2S97Q4zQ!s9,Q!sU$O4S98O2Q1DQ97g025OS99Q1VQ!#<K$3?Q8{Q8|g026PS9:Q1L!#<9$g027\!v]$2O2S9;Q8vO5S9<Q!$Vc&8Q98O3dQ3@g028<S9=Q1!%nm%0!%QG$!$R}$0f2O1f1f0!$b[$2ag028ZS9>f3f2O2Q!s/$!$XW$9?!#mN$!sN%Q9>!&/W$!s/%0O2!$cE%0f3O1!sA$!$_y%S9@Q9?!sB&4O1!t$$!sB&g029Df2!tO%f0n20!$ew&12!s-%0i2F2b!$$[$Fi2G2b!$;W$Gi2H1n!s1$HS9AQ!uW49!#~Z$F!s+$G!s+$HS9Bf0Q19Q3qQ3eQ1LO1S9CQ3>Q2aQ1L!wO%!uR$!sK%!uT$Q19Q9CO2O3dO4i2I1HpB212IS9Df4!&;c$f0OL!$cs-g029hS9E!#Dk%6!#Dk+3O!#Dk%9Fg02:mS9GQ95O1S9H!wJ%TQ1s!vJ$tQ!&40$2<1S9Ig02=9Q4{g02>AO2S9JQ9HO2O2Q1xO3S9K!$dD28!w|'L!$dG-!tj%?DS9M!#D2%4Q9FQ95O4!$ew46!#Bq%4!$e^$9N!$ex-eQ4\Q!u;$@HS9O!u;&PO2O1g02AJS9QQ9F!se$g02BQS9R!sJ&SO3!$hP%!#H@$!x2$!u@$!$gT,!vZ+7!vZ,4!vZ+TQ!vM0!ut59!ut'U!ut2Q!uo+5Q9T!uo:7!uo&5!uo&V!uo5TQ!ub%Q9QQ9T!sv&!uP9!$i|@8!t:&6!t:&W!$i}2!s@&!$iz@:!uf'X!$i}19YO!$r{/!v{19!v{,6!v{+Z!v{&S9[!v~<!&:}%S9\!t>/S9]!w%07Q9Z!w%$S9^!up59!up&!&=@$S9_!w+5Z!w+/Z!sy&!w+'S9`!w/'!uK0:!uK,7!uK+aQ9Hf1!yH6z!#56$S9b!uQ&<!s5%cO3S9d!yT<8Q9a!yT::!uN&8!tt&e!uN+1!uN'a!uN/a!sv&!yT1!yLA<!t2&:!t2&f!yL4:!yLF>!ua%g!$pK39h!yL0!vy+<!vy,9!vy+iQ9Hf3!vy86!t/%j!t>&!&=R%S9k!vv<;!t8&=!t8,:!t8+l!w8:=!v+&!&>{$S9m!v++4!w8'l!w8/l!sS%!w84!u647!u6%n!u6&@!s5%oO3S9p!u9<<!u9&>!u9,;!u9+q!u9:>!u9&<!u9&r!u9+5!u9'q!u9/!sS&!u90!yIA@!t0&>!t0&s!yI4>!yIFB!uy%t!yI5u!#3o0!vg19!s]%vQ9tO3S9w!v[<?!v[&A!v[,>!v[+x!v[:A!uQ&!&Ac$S9!$yA+8!v['x!v[/!s[$?!v[3!tT-@!tT&B!tT,?!tT+z!tT:B!tT&@!tT&{!tT+9!tT'z!tT/!yi%!tT/!x/AD!t-&B!t-&|!x/4B!x/FFf!${t69}!~O1!v#'B!v#&D!v#,A!v#+~!#8&$:0!tz5E!tz&!&CR$S:1!tz+<!$rL/E!s~,B!s~':2!vD-:2!sm%!vD0!t<3F!t<&D!t<&3!t<+=Q3e!#\1$:4!sH,O3S:5f0!#eA&!su$!s[3!tq+F!tq,C!tq+6Q8~!tq+6!t$&vQ91O1O3S:7!ty<G!ty&E!ty&8!tD+>Q!tq%!s@%!wh'!#g>$:5Q9AQ!#F;'nQ:4!#F3%3m!#F32n!#F3':4!#F3%!#F-%:9!x{'E!sP$m!&[g+3m!&[g$:4O3S::!%'K%:4!sT$!u:3I!u:&G!u:&;!u:+@f0!s?,O3i2J1b!w+$JS:<f1Q3nf0O6!sx5H!sx&F!sx&=!sx+?!{A&!s@%O3g02CTS:>!|6>J!ss&!&Bs$S:?!|64H!|6F!&C87S:@!|6'f@Q4g!yR'!ux-!t1&G!t1/!&V}4@O4S:A!tH1zf!#6[$:B!tQ&K!tQ5S:CO2S:Df0Q4gQ:AQ:CQ!$}z,f@!$}w$:E!$}w,S:F!tT$!sJ-gO2S:G!$}w1:H!sJ0hO2S:I!$}q$:JO2S:K!y,&!tl%I!%;~$1:!s\%f0!tA-!xb'LfUQ:Ef8Q3dQ3>!#LB$Q3dQ1w!#k3%:MO6!u@$HQ:J!t,3g!t,5!t|+!t0'NfQQ:Gf8Q3g!t0-g!t0-OO6!t#3h!t#2i!sv,PfPQ:If8Q3h!sv-h!sv-QO6O4O4Q:Ae!x-%f:f1g02EPf1Q1wQ1wQ3@f0O5O2i2K2Hr!t%$K!s+$1S:RO4S:SO4O4i2L3Hms!}S$L!}Y%i2M4__rc!s4$M!sY$Li2N4Hinv!s4$Nf1f0O2n211100001012!#S7%!sF$Ii2O3Hf!tB%O!sSEP2H!&\x$P!sRC!{\&!sL&0!sL-!#TX$i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!%R,$Vi2W4Hsc0!s4$Wp+020f0O6!t[%!#U>$!%;S,oQ!%;E0oQ!%;7%:T!sN/20!sN$S:U!s90tO3S:V!%9dAp+022p!%9M+:WQ3zO3Q!%8w-!%Au&!sW$!t9&X!%:p&s!z2$!t2?3f!t4$1!t/&Y!#4g31!#4gE5!#4g8Z!tt,!s-$?S:[Q3|!%3>/oQ4nO3S:\Q49Q1xg02KiS:]Q4Y!%5$'4S:^!#\S&f4!#9p%4p!%0,&!%5N,:_e!t$1Q:^O4eQ!%5I$:\O2S:`O6!%40+!sJ$!%5D$!t2,O3S:aO4S:beS:cQ:bQ!%5B020Q7OO3S:dQ:!%5$0!s@$Q!sc%eeS:fQ:eQ!%4~13!#6,%g!%4~=3!#6,%h!#6,2i!sP6hO2S:j!#63%k!$$X$:lO2f?Q4gQ:iQ:lf;!s1$kQ2rf:!%4~5!t[$Q4\Q8pQ!%4\4:h!sD-Y!sD4j!sD-!%493:meQ:meQ4vQ8p!u#%4{O3S:neS:oQ:nQ4gQ54Q!$vq3!$[f'!$rh+[!$Rt6Q6mQ!$ns1[!$X33:p!t5$!$nsMW!$P\1:q!sV&79Q!$`A,!$`4=FfVfWp!%WW&[!$`4<!$_D-!$_3-!$^z-!$ZD-!$Z3-!$Yz<Q7HQ!$VR/!uH2Q7KO4Q!$Jq3:r!$Jq2Q7NQ8g!$JR$:s!$$]$:s!$Fj98g!$JR$:!$?M%:t!sO>UO2S:u!sO&u!sO>VO2S:!$?n%:v!$JR98g!$JR$:w!sO&wQ!$JR88g!$JR$:!$@7%:x!$JR98g!$JR$:y!sO&y!$JR98g!$JR$:!$@X%:!$@X'!sO6sO2S:{!sO&{!ul=7YO2S:|!sO&|!$Iq98gQ7[O2S:}!sO&}!sO>]O2S:~!sO&~!$J:98gQ7_O2S;0!sO%;0!uC=7aO2S;1!sO&1!sO>cO2S;2!sO&2!sO>eO2S;3!sO&3!sO>gO2S;4!sO&4!sO>iO2S;5!sO&5!sO>kO2S;6!sO&6!sO>mO2S;7!sO&7!sO>oO2S;!%~u%;8!sO>qO2S;9!sO&9!sO>sO2S;:!sO&:!sO>uO2S;;!sO&;!sO>wO2S;<!sO&<!sO>yO2S;=!sO&=Q!$Hz`;>eQ;>eQ7|Q8gQ8KO2S;?eS;@Q;?Q!$@E73!$8k&;A!tR&A!$=[&;!$pm$!$@E93!$8p/;C!sd&C!sd+!$qA$0S;E!sg<!$8x$;F!sb&F!sb+G!sb'H!sb<!$9$$;I!sb&I!sb+J!sb'K!sb<!$90$;L!sb&L!sb+M!sb'N!sb<!$98$;!$C,%;O!$@E&;!$C,&;Q!#>k$;RO2S;SO2S;TO2S;UO2Q!$>J$!$@;$3!$>J%;B!$>J,;EQ;UQ!$@;-!sM+D!sM/HQ;TQ!$@;-!sM+G!sM/KQ;S!tC'd!sM0J!sM/NQ;RQ!$@6-!sM+M!sM/Q!%wR%!$@1%;P!$@1GQ8fQ9F!y}+!$[p%;V!$=EB9F!yx1!$\$%;W!s_G!yp&!$Eo%;X!sZG!yh&Y!sZ&Y!sZG!y`&!$\j%;Z!sZG!yX&!$Fw%;[!$?j?;\eQ;\eQ!$?e'5!#][+!$;w$O4Q8qO2S;]eS;^Q;]Q1MQ!$=o'4Q9FQ8vO4S;_eS;`Q;_Q!$=U+Q!$=P-1x!$=P,;aQ!$=C17!$=C/!#wh$Q1OQ3s!te%1pQ95Q:aQ3>Q!$%Y6:aO4S;bO2S;cQ1DQ97Q!$%W1!tB%9:Q1O!tH&!$%E&;d!$%E,;b!$%E$!#_//sQ3eQ1OO1S;e!#~D&OO!#_71s!#_7';e!#_70;f!#~?:!#pA+8!w@,5!#au&;g!#va&;h!xW$sQ9KQ!#wb0S;iQ!#ha-6Q;g!#eF$;j!#PH48!vo&!#y<%;k!#PI-eQ4\!sd$!#e+';g!sS%!#vJ+;l!#|}@[!s+$!#x,$!#wr8!tN$!#wr%;mQ!#wC+!sw%!#RX@:!sf&!#v2%;n!#RY3!s@'o!#R\:9c!#RS3;p!#{C>;!w`,8!w`+q!w`+r!w`,!#Sh1=!#tu%;s!ww1t!ww09Q;!#rK$S;u!ug5;!ug&9!uM&v!ww5!#rN-;q!sS%!ww-w!#{C1!#w-$!}<$x!u139bQ9gO3S;y!u$1z!u$0:!sj$!u$${!u$5<!u$&!#yi%;!#n=+!#zu'i!#oE-i!sy&!u$,}!#zxF>!t5&!#u_%;~!xx4!s@&<0!xx<o!xx4<1!#zo29q!#zU%S<2!vM4!#zO&A!xX&<!#e[0<4!vV0=!yg&?!yg,<!yg'<5!vp%<!#il5?!ua&=!uG&7!ua+!#zU&<5!vp-<!t$$=!vp-<8!#zX89n!#vf$<9!u,1:!u,0>!u,&@!u,,=!u,+;!u,&<!u,5@!u,&!#y?%<!#ks+!#zI&<;!u,/;!sS%!u,->!#zLDB!t3&!#vK%<!#l34!s@'@!#^M@Df!xn$A!y%5B!#zO;9vQ<AO3S<C!v^1D!v^0A!v^&C!v^,@!v^+E!v^&F!uQ5C!uQ&A!u7&G!uQ+!#zL&<E!v^/E!sS%!v^-H!#zO&!#vy6D!t,&!#xu%<I!t,+!#y}'~!}^/~!sS%!t,-JO!#z$AF!t1&!#vn%<K!wc4!s@'L!wcAH!#c27<M!#z'8DQ:6!vu&N!tc5G!tc&!#vX%<O!tc+!#yi0G!wu,D!wu+P!w7/P!sm%!v0-QO!#wq5H!t?&!#tc%<R!t?+=!#wq%!s@'SO3S<T!#yg1!sV0!to/H!to,E!to+U!#yg,<U!t'&!#yg'<V!t8&W!tw7I!tw&!#wV%<X!tG+!#yj&!s@'Y!#ym0<TQ:9Q!#x]BK!t,&I!sk&Z!t,+!#x]%!s?'[!#pu'<\!#x[=J!sv&!#wf%<]!sv+?!#wf/S<^O3Q!#xY?L!sq&J!sW&_!zg4!s@'`!zgAN!zg9a!#x\6!uw/!t4&!ux'!&|S%!#xH1!#x?'M!#x?5<cO2S<d!#x?'<c!s/$FQ!#w51K!#w5$:LfWQ:EQ!#vW<K!#vW$:NfSQ:GQ!#uv3K!#uv$:PfRQ:IQ!#uF/:RO4S<eO4!#G%%!#te%!s+$!#t]%!s+$N!#sTGO!sLH!#tHc!tl$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wp+022!#sl2D!#r-+tO3S<f!#r-&tQ:[Q!#nR$!#ms$!#jb$!#Y,$!#Mj$!#MP9!#M=JQQ3tp!#M=0!#LtDQ!#Lt1<g!#LtBtQ3eQ1QO1S<h!#Lt&Q!#Lt2t!#Lt'<h!#Lt0<i!#Lt;!#LM$!#L8$!#K}9!uW$!#K}%<jQ!#KNd!sw$!#KN%<k!#KNT!sf$!#K4%<lQ;oO3Q!#Jg7!#J@$!#Il$!#IY9!sr$!#IY%<mQ!#I&0!#Hu$!#HR$!#H?9!sf$!#H?%<nQ!#GhK!s^$!#GN&oQ<0O3Q!#G%1!#Ft$!#FH$!#Es9!sl$!#Es&pQ!#ED-!#Dy$!#DL9!s^$!#DL&qQ!#CuI!s\$!#C[&rQ<@O3Q!#C&1!#B_$!#B29!sf$!#B2&sQ!#A[C!sV$!#A[&tQ!#A+G!sZ$!#@j&uQ<LO3Q!#@<1!#@%9!s`$!#@%&vQ!#?8;!sN$!#>v&wQ!#>y$x!#>y2wQ!#>$;!sg$!#=f&yQ!#=i3x!#=iI!sn$!#:V&zQ!#=S-{!#=S@!s`$!#=9&|Q!#=<G!sZ$!#<z&}Q<`O3Q!#<L9zQ<bO3Q<df0Q!#:%~!#:%~!#:%W!tE-2!s/$!s'$!sFCi2X2El!sL$X!#:o$iQ3k!$/e$3rQ!&CW7!&C;0pp!&C;-!&Bb4!&BRC!&B90p!$/j,<~!$/g1!s-$?!$,n%48!$,^$Q4:!$,Y0=0Q!&<6,iQ4]O1!&;k2=0O4eQ4_!$,8-!&;V,!si,O3S=!s{$2eQ=2!$,5%4eQ=1!&;#5!sP%3eQ=3Q!&5b'!$%i$!%p[7!%p-3!%c~22!%p4%Q6q!%ol0W!%o}2UO2Q!%or$Q6uO2S=4!s`&=4Q!%om5Q!%oh-6xf2Q6z!%oW+Q!%oR&5!%oR%5O2O!%oOF2L[!%ZuT!%m<%!'cA%2S=5Q39Q6_!%VU&6!%j:B!%njD!%n2[75Q!%mE]77Q!%lJt9O6Q!%kr0!%_Hl!%^f$=!%_H+!tQ9:O6!%mB9!%mFD!s+$A!s+$B!s+$Ci2Y4__x5!s4$Y!s+$@!s+$D!s+$Ei2Z4__p!%m\$ZS=6!|=?1DQ2af1Q1}O3g02M!$ml'!%mX&5!%mX'4!%mX,4!{I$2Q!%mX$4O2!%mG&f6!%m@54f6O!%mX-!'j2%f9!%mX/1!#qZ%f7O2f>!t'$f7!%miH!s+/!%mu<!%:o$!%m{/!s+$ZS=7f0Q7C!$4i:!&=B'!$4p&7!%n$2!%gk'@!x&$!$4z+!%W/%!%HO%Q!%?d%!%1x$8xQ8w!#L>F!%0rDQ!%0m%oO1S=8Q90!#Wu&Q7YQ!$vT,!$vD,94O9S=9Q=1!#s47!s@$O4S=:!#L&$!#M;;!$u<-=:!#M#&D!#r&>9FQ9GQ=9O1S=;f!$pw6Q9IQ9JQ=;!y0%xO3S=<Q!$pL3Q!$pG0=9!$[P'!$p,7Q9O!tD&=!#`?'!$o{$Q9R!s@&>O!$bd-!#MO:EQ9TQ!u20=<Q!$oEB!tm/V!tm5TQ!te-!$o'%!t]:!#>U5!$ni0pp!$ni-!$n5:9Z!u:&S=?!u=-!$m\0=@!u@07!s\$9O4S=A!tI'!$mB7!uC-!$mB%!uC+S=B!#p}2aQ=;!$m$,=<Q!$l]B!vl/!$lC7!tO-!$lC%!vl2!vd7f!vd4!$l%'!$kM49iQ=;!$k3,=<Q!$jk?9l!u+0!$j77!u+-!$j7%!u+4!t:+!$il>9q!t:0!$i87!t:-!$i8%!t:0!v>7s!v>4!$hv'!$hB4=<Q!$h'?9x!tr0!$gO7!tr-!#SP%!tr2!$gO/9z!sx0!$fs7!sx-z!s\%!sx-!uj7|!uj4!$fY'!$f$<9~!|4&C!sm&!$eL5:2!t[-!$e2&!t[0!s`%!$dp2oO1S=Dp!$dp-=E!$dpD:6Q=8!t=$!$dA2!$d#/!t$%!$d#6=E!#^$/pQ=D!$d#&oO!#]x1p!#]x'=D!#]x0=F!#g6&!$d#$o!$d#,o!$d#$=DO3S=G!#Lx%=DQ!$c6$p!#S+,!$bt0!w\$!$bt&!#R~5!$bU0!sT$!$bU'!$a|F!sX$!$a|':Df0Q!$[}$!#S4~!#S4~!#S4B!$Z}2!$ZX$:UQ!$Z87:WQ!#Q33f0Q!$YdC!$YK0!w'$!$YK'!$Xr5=H!#R&%!$Xb$3?Q!$X]2=I!$X]-iQ:_!#R&/oQ4nQ=IO4eQ!$X<;!si,O3S=JO4S=KeS=LQ=K!#R,%:dQ=J!$X+5!sS%MeS=NQ=MQ!$Ts1!$Sp7!$SC'=6Q!#E[R9!$SO2!#E[;!$Qq%!$E0&;?eS=O!#jvC8{!$95U=9Q=J!#E#;!v?$PO2S=Q!#E&8!tB%!$8y/=P!#E&%!$8-@;g!#@Z'R!#;i,!$7l0=S!#8~/6!s\$9O4S=!zP'!$7R8!#7L+!$7R&!#@Z,U!#DY?!#B8$!#A{$!#Ah';mQ!#A9+!s]%!|+6!$6v0!|+$!#jh%=V!#je:9EQ;q!v$+W!v$,!$5u1=X!v$09!s\$!v$$Y!tL'!$5[7!v$-!$5[%!v$-Z!#C\2i!#C\%S=[!tX-!$5M0=\!tX0:!s\$!tX$]!tX'!$537!#=],!$53%!tX-^!#Ch;!$4q0!vs$!#lI%=_!#lF4!$4I$!#Ck$S=`!u;,!$421=a!u;0=Q<5!u;&b!tF&!$3V8!u;,!$3V&!u;-c!#Cw2!$3H1=d!tC0>Q<;!tC&e!tC'!$2l7!tC-!$2l%!tC-f!#D$9<!#<04!#mu%=g!#mr4!t~&!$1h0=h!t~0AQ<E!t~&i!t3'!$147!t~-!$14%!t~-j!#D4&!#BG'!$0r8!yE-!$0r%!sk-k!#D#7!$0X0!ui$!#nl%=l!#ni4!$0#0!uN%m!sp'!$/e4<P!uN/!$/K%!ta-n!#B{'!$-Y/!#B{$!#o9%=oO3S=p!$/1D<U!#D$&!$-Z&=q!t-,!$-@-!t-%!#oX%=r!#D-1pQ=FQ!#Bv-!$,Q$!#Bv-!$,70!#BH,S=s!#By7!$+u0!sW$!#ny%=t!#nv<!$+D/!s[$!#pl%=u!#o5~!#o5~!#o5_Q!$&$-=HQ!#@>$!#?o-!#>0m!$&$/!#>0$!#=g@!$%l/!#=g'!$$y=!#=Z$!#=E$!#=2'<jQ!#<[V<k!#<[F<lQ!#<D<!#<7$!#;z$!#;g'<mQ!#;80!#;'$!#:n$!#:['<nQ!#:+=<oQ!#9m6!#9`$!#9K$!#98+pQ!#8a-!#8L$!#89+qQ!#7b<rQ!#7K6!#76$!#6{+sQ!#6L6tQ!#5u:uQ!#5^6!#5K+vQ!#4t-wQ!#4]$v!#|m4!#4;-yQ!#3|3v!#3|3{!#3|3|Q!#3e:}Q!#3N>zQ!#37~!#37~!#37a!#{FX!sF$X!sF$10212J121!sH%12Q1112!%YD$J!s+$1!yK6!#7\%p+01jp+01kp+01hQ1!'G$6!s=%O!$>I>1l!$>I6!zN,ei2[2K!s5%[i2\2K9!s2$\!vt+0!wB9i2]2K8!s2$]!wH7!sR%i2^3HfP!sM$^i2_3HfS!s3$_!t-E`3_H!%^;$`!sSEa3_H!s3%a!sSEb2_H!s2$b!sR=i2c4Hcf'!wo$ci2d5HPBL!s5%di2e4Hsp!s4%ei2f3BLd!s3$!'ik$Ii2g3TD!s9%g!s9'h3T!sL&!'ht$!|L%fi2i3BL!%5[$i!sX-hi2j3T!s?&ji2k3Cp!%?E$ki2l5C594!uH%l!uhEm5C593!{D%m!wu=!sU'n3C1!sS%n!sSEo3C!tW&o!xw?p1a!u@$pi2q3_H!z1%qi2r2M!y6%r!t9Es2M!yU%s!sRC!s+$`!sLHa!sLHb!tlEt3Ha!%:%$t!sSEu3Hs!'H2$u!sS'!#5=6212p!tN%i2v2H!#z`$v!t,Ew4HPB'!s4$w!sTEx3HS!sS%x!x1?y3H!{h&yi2z3HG!%<;$zi2{2MF!s2${!t;E|3HAG!s3$|!sSE}3HR!&ko$}!sSE~2H!#~A$~!vq=i303HF!u<$30i312HKpB0131i322H!u;$32i335Hcase!s5$3i341X!s1$4i351m!s1$5i362m1!s2$6i374regs!s4$!'gK$?o").
Qed.

Lemma stored_arm : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> 0 <= bufp < 2 ^ 64 -> 0 <= mb <= 18 -> 0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 ->
  BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL -> ds_window X = ds_window ds -> (len <> 0 -> buf <> None) ->
  let X7 := tr_stored_block X buf len last in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x338)) : word) m s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI m1 m' (init_block X7) /\ KRW R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb slb olb0 HF HZ Hbufp Hmb Hslb Holb HBI Hroom EW Hb. cbv zeta.
  destruct (stb1_blk regs m1 m X mb slb olb0 HF HZ Hbufp Hmb Hslb Holb) as (R0 & Hms0 & HK0 & A10 & A11 & A12 & A13 & A1 & Hfr0).
  destruct (call_tsb _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m X ((waddr! (AddrU.f__tr_flush_block + 0x34c)) : word) HF HBI Hroom EW Hb ltac:(apply ret_ok_even; reflexivity)
              A10 A11 A12 A13 (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & _ & Hfr1).
  assert (HK1 : KR R1).
  { destruct HK0 as (K8 & K9 & K20 & K21 & K2). unfold KR.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 20%bv eq_refl), !(Hfr1 21%bv eq_refl), !(Hfr1 2%bv eq_refl). repeat split; assumption. }
  destruct (ibg_blk ((waddr! (AddrU.f__tr_flush_block + 0x34c)) : word) (addr! (AddrU.f__tr_flush_block + 0x354)) R1 m1 ma _ ltac:(left; split; reflexivity) HF1 (KR_W _ HK1)) as (R2 & Hms2 & HK2 & B10 & B1 & Hfr2).
  destruct (call_ib _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 ma _ ((waddr! (AddrU.f__tr_flush_block + 0x354)) : word) HF1 ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mb' & Hms3 & HF3 & _ & Hfr3).
  assert (HK3 : KRW R3).
  { destruct HK2 as (K8 & K9 & K2). unfold KRW.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 2%bv eq_refl). repeat split; assumption. }
  destruct (lt_blk ((waddr! (AddrU.f__tr_flush_block + 0x354)) : word) R3 m1 mb' _ ltac:(left; reflexivity) HF3 HK3) as (R4 & Hms4 & HK4 & Hfr4).
  exists R4, mb'. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HF3|]. split; [exact HK4|].
  intros r Hr. rewrite (Hfr4 r eq_refl). frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sta1_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 11 = zw (ds_bi_valid X) -> BINV PBL X -> sb_room PBL X 3 ->
  let X1 := send_bits X (Z.shiftl STATIC_TREES 1 + last) 3 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x38c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_compress_block) : word) m' s6u_rom)
    /\ FI m1 m' X1
    /\ (KR R /\ getr R 10 = zw S /\ getr R 11 = zw AddrU.d_static_ltree /\ getr R 12 = zw AddrU.d_static_dtree /\ getr R 1 = zw (addr! (AddrU.f__tr_flush_block + 0x57c))
        /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X HF HK P11 HBI Hroom. cbv zeta. change (Z.shiftl STATIC_TREES 1 + last) with (2 + last).
  open_fi HF. kd HK. open_ubt HUB. destruct HBI as (Hbv & Hbb & Hpd).
  pose proof Hlast as Hlast'.
  assert (Hchk : zaluw ALU_SRL ((last + 2) mod 2 ^ 16) (Z.lxor (ds_bi_valid X) (-1)) = 0).
  { rewrite Z.mod_small by lia. apply SendTree6u_1.srl_check0u; lia. }
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - 3) (ds_bi_valid X)) as [CF|CF]; [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run_open aC 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (EVar 36); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] (KPN ++ [(11, EVar 35)])
        [S; PB; ds_pending X; ds_bi_valid X; ds_bi_buf X; last; 0; 0; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "STA1F" g end.
    site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
  - run_open aC 60%nat [true; false; false] [RVal (EVar 36)] (KPN ++ [(11, EVar 35)])
        [S; PB; ds_pending X; ds_bi_valid X; ds_bi_buf X; last; 0; 0; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "STA1K" g end.
    site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
  all: match goal with |- ?g => idtac "STA1LEFT" g end.
Qed.

Lemma static_arm : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 11 = zw (ds_bi_valid X) -> stat_ok PBL X last ->
  let X1 := send_bits X (Z.shiftl STATIC_TREES 1 + last) 3 in
  let X7 := compress_block X1 static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x38c)) : word) m s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI m1 m' (init_block X7) /\ KRW R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X HF HK P11 (HBI & Hroom & Hcb & Hsn & HLB). cbv zeta.
  destruct (sta1_blk regs m1 m X HF HK P11 HBI Hroom) as (R0 & ma & Hms0 & HF0 & HK0 & A10 & A11 & A12 & A1 & Hfr0).
  set (X1 := send_bits X _ 3) in *.
  assert (HT : forall m'' s', BR6u (Fmin S PB PBL SP 96) ma S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X1 t) -> (forall t, tree_dl s' t = tree_dl X1 t) -> trees_rod_clear6u m'' ->
     cells s6u_segs m'' AddrU.d_static_ltree 4 2 286 (arr_get static_ltree_fc) /\ cells s6u_segs m'' (AddrU.d_static_ltree + 2) 4 2 286 (arr_get static_ltree_dl)
     /\ cells s6u_segs m'' AddrU.d_static_dtree 4 2 30 (arr_get static_dtree_fc) /\ cells s6u_segs m'' (AddrU.d_static_dtree + 2) 4 2 30 (arr_get static_dtree_dl)).
  { intros m'' s' _ _ _ HRC''.
    destruct (static_ltree_cells R6u _ _ trod_ok6u HRC'') as [L1 L2]. destruct (static_dtree_cells R6u _ _ trod_ok6u HRC'') as [D1 D2].
    cbn [tr_static_ltree tr_static_dtree R6u] in L1, L2, D1, D2.
    split; [eapply cells_prefix; [exact L1 | lia]|]. split; [eapply cells_prefix; [exact L2 | lia]|]. split; [exact D1 | exact D2]. }
  destruct (call_cb _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 ma X1 AddrU.d_static_ltree AddrU.d_static_dtree static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl ((waddr! (AddrU.f__tr_flush_block + 0x57c)) : word)
              HF0 ltac:(apply ret_ok_even; reflexivity) Hcb HT ltac:(lia) ltac:(lia) Hsn HLB HPBL
              ltac:(split; [lia | reflexivity]) ltac:(split; [lia | reflexivity])
              ltac:(intros i Hi; pose proof (static_ltree_fc_bound i); lia) ltac:(intros i Hi; pose proof (static_dtree_fc_bound i); lia)
              A10 A11 A12 (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & mb' & Hms1 & HF1 & _ & Q2 & Hfr1).
  assert (HK1 : KR R1).
  { destruct HK0 as (K8 & K9 & K20 & K21 & K2). unfold KR.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 20%bv eq_refl), !(Hfr1 21%bv eq_refl), Q2. repeat split; assumption. }
  destruct (ibg_blk ((waddr! (AddrU.f__tr_flush_block + 0x57c)) : word) (addr! (AddrU.f__tr_flush_block + 0x584)) R1 m1 mb' _ ltac:(right; left; split; reflexivity) HF1 (KR_W _ HK1)) as (R2 & Hms2 & HK2 & B10 & B1 & Hfr2).
  destruct (call_ib _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 mb' _ ((waddr! (AddrU.f__tr_flush_block + 0x584)) : word) HF1 ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mc' & Hms3 & HF3 & _ & Hfr3).
  assert (HK3 : KRW R3).
  { destruct HK2 as (K8 & K9 & K2). unfold KRW.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 2%bv eq_refl). repeat split; assumption. }
  destruct (lt_blk ((waddr! (AddrU.f__tr_flush_block + 0x584)) : word) R3 m1 mc' _ ltac:(right; left; reflexivity) HF3 HK3) as (R4 & Hms4 & HK4 & Hfr4).
  exists R4, mc'. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HF3|]. split; [exact HK4|].
  intros r Hr. rewrite (Hfr4 r eq_refl). frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
