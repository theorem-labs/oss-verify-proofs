(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the head blocks.
   The cfg [drCu] (block boundaries of deflate_rle at deflate_fast+0x6c, size 0x614), the callee-saved register invariant
   [HREGS] (s0 = S, s1 = flush, s2..s11 constants and table bases), the two stack locals [LOC] (dyn_dtree's base and
   its complement), and the blocks up to the run scan: the lookahead test, the return from fill_window, the no-fill
   path, and the scan of the first three bytes. Same kit and style as DeflSlow6u_1 / DeflHuff6u_1. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_5 DeflRle6u_M.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflRle6u_1 () := KReplay.lz_vm "#%$8C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!sue;DeflRle6u_M<DRLE_FRAME6u!t%q9!t%&6uC<!s~n13FXG4Walk5HREGS!xU25Logic2eq00C8!xM[PropExec4getrK!z%D!{>>1Z!{7/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!{Vx;ds_strstartC56Stdlib6ZArith6BinInt1Z2le!sB>!s^=3add!u,y9MAX_MATCH!tK=mul!tKzds_w_sizeI!yQ?0!{C83and00!z2@1!u,l6ZIface7arr_get!v,~indow!{S_7BitsLib2BR!#4xd6Segs6u8s6u_segs!#7loF!{:z>ds_lit_bufsize!u&pRZ!u&y7ds_prev!t+}head!t+}strm!t+y<ds_hash!#3-1!#;,/x00I!#;,Z6CatSim6msteps!#;vgmkst!}2l7s6u_rom!#>}y8scan3_pc!#DW;4bool!#CGf!#AM-5r_ok3K!tBA1!#5^^8DSLayout8p!#6T&!#;$;sub!t9_9!#?F$Tac6reg_in!uN=list!#AB3!sF31!v6B2!#8nf6BR_out!w%h;dsl_scalars!swh:dsl_arrays!#3\k9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!|Uidsl_SIZE!sth=p!vP$ing_bufC!#Cg7notK!#QtB2!vDf5cells!t9<3na!}i?!sE$!#E@xlen!w3h6p!#?B$!srjhea!yiaZ!#3=&z!#3=q6p!#?o$!tkg9zsl_inpu!#=ae<DeflBlkApi6u:zsl_outA!#Vif!#Eq+6RZmisc!syo3CST!usr5rod!unq3GDo!#3F75proj1!t9e:TreesRod6uAtrees_rod_clear!u@g!v=0;got6u!t'%!uK=2!#3tr3arr!#I4x8cs!|S&!#B[:6of_natC!#88;length!tmy:cs_out_!#N8{<cs_avai!~P$!x@86eq_ind!{yo<region_facts!#Ft<p!#Vg`!#6$'6zp!#Dxc!sr'5zp_i!#;<`!}e'@!#A3$!}d$apart!~ip3R!~[g!sw-9trod_ok6u!#RC7!#dX$0I4!x<&9micromega:ZM!s1';!xQ%!tY$!#li=!#K+$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#P^=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#lb72eq01!srA=!sr0C!zH<4find!v>E!vaF7!#\H8or00!#4;g5tr_lo!sqlhi!sqh8tr_sdesc!st\3D6S@DeflSlow6_1_free6wf_lbs!#3f?3!sD@!|MF5!u&k2!u&$4hide!syq6hidden!#=pn9dsh_flush!s|o8!#;p%i!|x6;ZifyClasses;rew_iff_rev!#@Z2Peano2lt!siB5mkrelI!#SS?0!#@A24Znat5Nat2Z6inj_lt!#69H5!#E';3fs!#Bl,5Lists7ListDef3nth!#9g<prod!~r^!y?+!#Ih%!y?$3ZRFK!t@A1!uA=snd!#|-@;bv_unsigned!#Kvq6zrh_S8!#IS<modulo!tDx1!s|r9zrh_strm!t#|8!t#r7zrh_PB!t~s5zrh_O!tzwHD2!uyxV2!uywI!zuwHD!s|wPV!uwwW!~6<4lxor!$&Z?3!#?9twsz!u\e4DS6u;ds6u!$&Je!#gg%4cel!$/Il;LmatchModel6wb_ge!#V788!#V7$_r!tHx2wb!#BbD4!#<vH1!#W&<eqb!sC<8eqb_spe!#z9<7reflect!$1~-!#=c06Forall02I!xU_!#x-$8sidecond!#J2`!st+c_deno!#Y-_!#yp+3mkE!#>b<app!t5i6NoVals!~;q3dfF!{'l!#_e/?ds_dyn_ltree_fc!t4~yn_d!t4'!x@iF0'K!zto5!st_!$A:,4e!#Vs$!tjo1K!$MZ?5Instr;branch_!uDv3!tNT1!tNp!stq;!stp>!v:T!#}+f<cell_read_a!#mT<9mod_smallK!#\@?!#dH/2!#:UC5Psatz06!sOK2!tLN1!$8pd3rd!#jB_!$L?-ed!$&CC1!$X/:?!s<26BvBase=bytes_le_to_Z!#b[E!#_d85False!#f\7!wK84!#@?=3P!$8^b7TreeMem8wb!zT$!#@c<7add_0_r!#?zB1!#?+e9scs!#?,n=!tj%_of_rev!#f>73a!#5Ts8!u3i7pins_okI!tjo!z=L5!sOK7!}qkvv!vVi8vb_goals!#Jhw!|?$ange!t+yp!t+'!vsi3vf1!vtjf!vt'!{Cirg!su$!#L7e6!#~^$00K!srm!#4{f7flat_ok!sqf6sok!spb!x8-!wA&!x8j;symex!#ux$C;!sxZ!#Ww'!$NT3drCu!xGf9sym!$kC%1!z2gsentry00I!tip!#T8f3run!xHj!uZ$!ti%!$bq=N00!#kx@5bv_eq!|`gregs!|`k_reg!#4{jchang!$Jx`!st-sr_pi!$NL`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#DYd!vF+_log!$'f9x01!$\\y9HREGS_via!#dA;tra!xxh6s!$kq$!z`h:!$Zv$_sub!u/89False!$=^_!#A[2:!#]8%Blk8rle_cmpk".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: every block boundary of deflate_rle, the three callees, and the UBSan trap (+0x610). The scan loop's two
   exits meet at +0x1bc (+0x1b4, the 8th byte's exit, runs into it and is not a stop). *)
Definition drCu : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrU.f_deflate_rle + 0x8c)); (addr! (AddrU.f_deflate_rle + 0x9c)); (addr! (AddrU.f_deflate_rle + 0xc0));
       (addr! (AddrU.f_deflate_rle + 0xcc)); (addr! (AddrU.f_deflate_rle + 0x124)); (addr! (AddrU.f_deflate_rle + 0x1bc));
       (addr! (AddrU.f_deflate_rle + 0x1d8)); (addr! (AddrU.f_deflate_rle + 0x304)); (addr! (AddrU.f_deflate_rle + 0x3f8));
       (addr! (AddrU.f_deflate_rle + 0x464)); (addr! (AddrU.f_deflate_rle + 0x474)); (addr! (AddrU.f_deflate_rle + 0x490));
       (addr! (AddrU.f_deflate_rle + 0x498)); (addr! (AddrU.f_deflate_rle + 0x4e4)); (addr! (AddrU.f_deflate_rle + 0x550));
       (addr! (AddrU.f_deflate_rle + 0x560)); (addr! (AddrU.f_deflate_rle + 0x5bc)); (addr! (AddrU.f_deflate_rle + 0x5cc));
       (addr! (AddrU.f_deflate_rle + 0x5e8));
       AddrU.f_fill_window; AddrU.f__tr_flush_block; AddrU.f_flush_pending; (addr! (AddrU.f_deflate_rle + 0x624))] [].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DRLE_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).

Let HL : ZRH6u DRLE_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant: s0 = S, sp, s1 = flush, s2 = 0xffffffff, s3 = -1, s4 = S + 212 (dyn_ltree), s5 = 259, s6 = 3,
   s7 = 1, s8 = S + 5888, s9 = ~s4, s10 = -3, s11 = 250 *)
(* ------------------------------------------------------------------ *)

Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw flush /\ getr R 18 = zw 4294967295 /\ getr R 19 = zw 18446744073709551615
  /\ getr R 20 = zw (S + 212) /\ getr R 21 = zw 259 /\ getr R 22 = zw 3 /\ getr R 23 = zw 1 /\ getr R 24 = zw (S + 5888)
  /\ getr R 25 = zw (Z.lxor (S + 212) (-1)) /\ getr R 26 = zw 18446744073709551613 /\ getr R 27 = zw 250.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  HREGS R'.
Proof using .
  intros R R' L (A8 & A2 & A9 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X18 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

(* the two stack locals: dyn_dtree's base and its complement (the UBSan pointer-overflow bound) *)
Definition LOC (m : word -> option byte) : Prop :=
  cell s6u_segs m (SP + 8) 8 (S + 2504) /\ cell s6u_segs m (SP + 16) 8 (Z.lxor (S + 2504) (-1)).

Lemma LOC_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof using HH.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DRLE_FRAME6u in Hsp.
  unfold LOC. split;
    (eapply (cell_agree_out s6u_segs (GDo (ds_strm X)) m1 m);
      [exact HAG | intros x Hx Hin; exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold DRLE_FR6u; lia)) | lia | cbn; lia | assumption]).
Qed.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295); (19, ELit 18446744073709551615);
   (20, EAdd (EVar 32%nat) (ELit 212)); (21, ELit 259); (22, ELit 3); (23, ELit 1); (24, EAdd (EVar 32%nat) (ELit 5888));
   (25, EXor (EAdd (EVar 32%nat) (ELit 212)) (ELit (-1))); (26, ELit 18446744073709551613); (27, ELit 250)].

(* s4 / s8 / s9 left to the block's own variables (the tally blocks) *)
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295); (19, ELit 18446744073709551615);
   (21, ELit 259); (22, ELit 3); (23, ELit 1); (26, ELit 18446744073709551613); (27, ELit 250)].

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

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
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia].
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
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs drCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs drCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac runT_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINST fuel dirs rds pinsx vbx pvx X.
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DRLE_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DRLE_FRAME6u, DRLE_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* ------------------------------------------------------------------ *)
(* +0x8c: the loop head, lookahead <= MAX_MATCH ? fill_window : +0xc0  *)
(* ------------------------------------------------------------------ *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <=? 258 then ((waddr! AddrU.f_fill_window) : word) else ((waddr! (AddrU.f_deflate_rle + 0xc0)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m s6u_rom) (mkst R (head_pc X) m s6u_rom)
    /\ HREGS R
    /\ (ds_lookahead X <= 258 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_deflate_rle + 0x9c)) : word))
    /\ (258 < ds_lookahead X -> getr R 10 = zw (ds_lookahead X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi].
  - run_open 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [intros _; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x9c: back from fill_window: need_more / break / match_length := 0 then literal or scan *)
(* ------------------------------------------------------------------ *)

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <=? 258) && (flush =? 0) then ((waddr! (AddrU.f_deflate_rle + 0x490)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrU.f_deflate_rle + 0x498)) : word)
  else if (ds_lookahead X <? 3) || (ds_strstart X =? 0) then ((waddr! (AddrU.f_deflate_rle + 0x304)) : word)
  else ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word).

(* the state at fillr_pc: match_length := 0 stored, except on the need_more / break exits *)
Definition fillr_st (X : deflate_state) : deflate_state :=
  if ((ds_lookahead X <=? 258) && (flush =? 0)) || (ds_lookahead X =? 0) then X else set_match_length X 0.

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x9c)) : word) m s6u_rom) (mkst R (fillr_pc X) M s6u_rom)
    /\ DI m1 M (fillr_st X)
    /\ HREGS R /\ getr R 10 = zw (ds_lookahead X)
    /\ (3 <= ds_lookahead X -> ds_strstart X <> 0 -> negb ((ds_lookahead X <=? 258) && (flush =? 0)) = true -> getr R 11 = zw (ds_strstart X))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hlk Hstr. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  unfold fillr_pc, fillr_st.
  Local Ltac fr0_fin HRG Hms HR Hfr :=
    ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros; exfalso; lia | let Hn := fresh "Hn" in intros _ _ Hn; discriminate Hn | intros _ _ _; reg1 HR Hfr] | fr_weak Hfr].
  Local Ltac fr1_fin HDI HRG Hms HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros; exfalso; lia | let Hn := fresh "Hn" in intros _ _ Hn; discriminate Hn | intros _ _ _; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec flush 0) as [F0|F0]; destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi]; cbn [andb orb].
  - run_open 8%nat [false; true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    fr0_fin HRG Hms HR Hfr.
  - replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
    + run_open 12%nat [false; false; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
    + run_open 12%nat [false; false; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
  - destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0].
    + rewrite L0 in C180.
      run_open 8%nat [true; true] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|].
      split; [rewrite L0; reg1 HR Hfr|]. split; [intros; exfalso; lia | fr_weak Hfr].
    + destruct (Z.ltb_spec (ds_lookahead X) 3) as [L3|L3]; cbn [orb].
      * run_open 10%nat [true; false; true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        fr1_fin HDI HRG Hms HR Hfr.
      * destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
        -- run_open 12%nat [true; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
             [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           fr1_fin HDI HRG Hms HR Hfr.
        -- run_open 12%nat [true; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
             [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           fr1_fin HDI HRG Hms HR Hfr.
  - destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; [lia|].
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
    + run_open 12%nat [true; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
    + run_open 12%nat [true; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xc0: no fill (lookahead > MAX_MATCH): match_length := 0, strstart == 0 ? literal : scan *)
(* ------------------------------------------------------------------ *)

Definition nofill_pc (X : deflate_state) : word :=
  if ds_strstart X =? 0 then ((waddr! (AddrU.f_deflate_rle + 0x304)) : word) else ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word).

Lemma nofill_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0xc0)) : word) m s6u_rom) (mkst R (nofill_pc X) M s6u_rom)
    /\ DI m1 M (set_match_length X 0)
    /\ HREGS R /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hstr. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  unfold nofill_pc.
  Local Ltac nf_fin HDI HRG Hms HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
  - run_open 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. nf_fin HDI HRG Hms HR Hfr.
  - run_open 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. nf_fin HDI HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xcc: the first three bytes against prev = window[strstart - 1]; a mismatch goes to the literal (+0x308), a match
   sets up the run scan (+0x124: a1 = window + strstart, a2 = a1 + MAX_MATCH, a3 = prev, a4 = 0) *)
(* ------------------------------------------------------------------ *)

Definition scan3_pc (X : deflate_state) : word :=
  if r_ok3 X then ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) else ((waddr! (AddrU.f_deflate_rle + 0x304)) : word).

Lemma scan3_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw (ds_strstart X) ->
  1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word) m s6u_rom) (mkst R (scan3_pc X) m s6u_rom)
    /\ HREGS R
    /\ (r_ok3 X = true -> getr R 11 = zw (W + ds_strstart X) /\ getr R 12 = zw (W + ds_strstart X + 258)
                          /\ getr R 13 = zw (arr_get (ds_window X) (ds_strstart X - 1)) /\ getr R 14 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  ltac2:(KReplay.run1z (kr_t_DeflRle6u_1 ()) [] "#5iNp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg008>S1Ef2f1f0O<g009VS1Ff4O1g00;3S1G!tV%;MS1Hf5g00<TS1IQ!u`$=7S1JQ11Q!us%KO1S1Lg00=US1Mg00>1S1NQ15Q1LO2dO3O2g00>TS1Og00?^S1Pf2O1O1O3g00A@S1QQ1J!vC$Q1Pf3O1!sW$A\S1Rg00B8S1SQ1P!tk&BU!sD$D5S1T!s]$!v},Ug00DRS1V!uh$O1O2S1W!sT$F2S1Xg00FPS1YQ1Qg00FkS1Zf0O2S1[Q1Rf0Q1WO2O2S1\Q!sJ$Q1Zg00GIS1]Q!sc$HaS1^f7O1f1O3S1_O2Q1RQ1_!tT'2Q!x;%`O1S1aO1S1bO2O2!ww%i201jpB1120f5Q!wtHQ1DQ1Ef8f7f6O<Q1Yg00JAS1cg00KHS1d!tG-!s%%1!z:71!s/11!vM+eO1S1fO1S1gO1S1h!wY$!s$$S1iO1S1j!s8,!s<%k!t@71Q!sO5l!ti:1Q1i!sR1O1S1mg00LZ!u|=O6S1n!vI1Q1Tg00MiS1o!x[&!t@$!|o$pO2S1qf8f7O;!vT%ONS1r!w8M9f8Q!xX%g00P]S1s!s2&R;S1t!s2&SYS1uf7O1O?!yF$GQ1XQ1Vf7O1Q!z@,3!sB+g00U7S1v!sG%v!sG-!s`%o!s?%!uE'O3O2O2!z{$VZS1wQ1>!s%$Yg00W4S1xQ1dg00X=S1yp,2fxf<Q1IQ1<!wi:!s%+a!wF3!wJ%zQ1MO3S1{f:g00YDS1|O5Q!t&'0g00ZUS1}f9O1f:Q1|O5!uR&Ff0O1!u\%g00\5S1~g00\US20f9!vH$]iS2!v$-=Q1Hf1!t{$5Q1L!tF%22O2S23Q1OQ1Sg00^IS24p,1p!~r%:!~'$25O!sn<!uk%eO1S26O1!s{&7O2S28!s{%Q2!sL+1!}_%29O1S2:O1S2;O2!t%@fO1S2<!s|&=O2S2>!s|$]!x%$^f:!u_$_WS2?!t}&!#5$&O2O3!xU+!u%71!}I-2@O1S2A!u6+BO2!t5$ZO1O3S2C!y%%!#3W$Q16Q15O1S2D!t&$~g00`4S2E!ws$aAS2FQ2DQ22Q!s/&7!s/'=!s/'Bg00aaS2GQ2DO1S2HO3!s$%S2I!z8$bAS2JO3S2K!u5,2f!wQ$LQ1Hf>f!uV$!#58&11rpB1121!tv%i221RpB0122O2f0Q1cQ1dQ1kQ1lQ1mQ!~15qf:f9!}j$Q!}eO<f;!wJ&Q1s!s,%t!s,%u!yO$!}V1:!}V:Q1v!sB%!}Q7:!}Q7!tvS=f<Q1^f;!tv%!s,$t!s,%uf;!tv4;!tv>;!tv;;!tv5Q!#3B,Q1x!wI$!~4&@Q1{f>Q!~H1Q1}f=O1!s>&!~C5Q1~Q20f=O1Q!~41!}t'Q!}o/>!}o%M!|l1!}J,MQ!}25!|j2>O1Q!|e%>!|e6!{{22DQ!zk+!zb%B!zn%N!ze'!z`/!z[/!x7N?f>Q1^!uy$1s!s,%t!s,%uf=!x74>!x7>>!x7;>!x77!s{-?!s{>?!s{;?!s{3!y2>DQ1{fB!y26AO1!s>&!y2<A!y2IB!y2%O!y2;O!y2EB!y2+B!y2WF!#4n-!y/;!w9'A!w9>B!w9;B!w95!s]-C!s];C!s]1!wn>HQ1{fF!wn6EO1!s>&!wn<E!wnIF!wn%P!wn;P!wnEF!wn+F!wnWJ!wnMv!uL$!vs8F!vs1g00ba!#:0CHfGf=!#HL&clS2Q!sY/fH!sR'fGO8!sK%e=S2RQ1d!sB%fGO4!s>%fMS2SfG!wJ$g00gjS2T!sM'p!sM,i9S2U!tY+fH!vt$g00jFS2V!sz%g00kPS2W!w7%2VfHg00l^S2X!w{'qO3!#N~$n1S2!wZ%A!sw&0O1g00nJS2ZQ1@O1S2[O3O1S2\Q!sP'!w6$1Q!s?%!#=s&31x!w@$!#;C%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!u^$Q2SfH!zL%!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!|g>MQ1{fK!|g6JO1!s>&!|g<J!|gIK!|g%]!|g;]!|gEK!|g+K!|gWO!|gF!xL2K!xL+J!xL/L!xL$K!xL+K!xL/L!sV$K!xL5L!x;+L!xL3L!xLAN!xLH!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!z8>QQ1{fO!z86NO1!s>&!z8<N!z8IO!z8%^!z8;^!z8EO!z8+O!z8WS!z8G!x&$O!x&$N!x&+O!x&/P!x&$O!x&5P!wq+P!x&3P!x&AR!x&F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!yY>UQ1{fS!yY6RO1!s>&!yY<R!yYIS!yY%_!yY;_!yYES!yY+S!yYWW!yYGS!uF$!wm+T!wm$S!wm5T!w\+T!wm3T!wmAV!wmD!tK'U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!y8>YQ1{fW!y86VO1!s>&!y8<V!y8IW!y8%`!y8;`!y8EW!y8+W!y8W[!y8G!wa$W!wa$V!wa5X!wP+X!wa3X!waAZ!waB!t61Y!s}+Y!t63Y!t6A[!t6>!xo>]Q1{f[!xo6ZO1!s>&!xo<Z!xoI[!xo%a!xo;a!xoE[!xo+[!xoW_!xoG!wL-[!w;+\!wL3\!wLA^!wL@!sh$]!sy3]!syA_!sy<!xE>aQ1{f_!xE6^O1!s>&!xE<^!xEI_!xE%b!xE;b!xEE_!xE+_!xEWc!xEGVf_!w73`!w7Ab!w7>!sf$a!sfAc!sf:!wu>eQ1{fc!wu6bO1!s>&!wu<b!wuIc!wu%c!wu;c!wuEc!wu+c!wuWg!wuIc!v|Af!v|:fV!#`KOffeQ1^fdO1Q1s!s,%t!s,%ufd!#`K%g00nlS2dQ1dff!vk-!uo%g0105S2eg010TS2f!s8$13S2g!vM&eO1O2!v\,!s5$O7!yZ$!sy%g012KS2h!s~'UQ2e!s%$f!#lu$iQ!sr&s!sr1s!sr93WS2j!sr-!se+t!se1t!se-g014cS2k!sj'64S2l!sj%!vV&1SQ1u!sX$6!sV%7@S2m!sV$!sH$!sD'!#W^$18OS2n!sA23!sA%9iS2o!whMgff!sg'<g01;<S2!sK%!vk&!u~&!uF&!sQ'5!yi%O!#A/BjQ1{fh!}$6gO1!s>&!}$<g!}$Ih!}$%q!}$;q!}$Eh!}$+h!}$Wl!}$G!yV$h!{E4!zG'!y['^fg!{61g!zB3iQ!{10!z|-h!z|1h!s`6!zw:!s`0t!s`0k!s`&!zm7h!zm&Q!zh%i!zM+h!zh&Q2n!s<2!#8k$!z^Njfi!sb'<Q!zY-!wp$!u[$!u$&!sL'!zY2!us'j!vU<i!vU1i!vU3j!vU<!s`0t!s`0k!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!~-HnQ1{fl!~-6kO1!s>&!~-<k!~-Il!~-%r!~-;r!~-El!~-+l!~-Wp!~-Ll!yk<k!yk1k!yk3m!yk<l!yk1l!yk3m!yk9l!yk1m!yU+l!yk-!s<1!ykTnfm!sb'!yk0!w+$s!s,%!u$$!sL'5!}@7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!|\FrQ1{fp!|\6oO1!s>&!|\<o!|\Ip!|\%s!|\;s!|\Ep!|\+p!|\Wt!|\Lp!y/<o!y/1o!y/3q!y/9p!y/1q!xq+p!y/-!s<1!y/Trfq!sb'!y/0!u<$s!s,%t!s,%!sL%5!{x0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$t!s,%!sL%5!{<DvQ1{ft!{<6sO1!s>&!{<<s!{<It!{<%t!{<;t!{<Et!{<+t!{<Wx!{<G!xK$t!xK9s!xK1u!x5+t!xK-!s<1!xKTvfu!sb'!xK0!uh$s!s,%t!s,%!sL%5!zX-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$t!s,%!sL%5!z0BzQ1{fx!z06wO1!s>&!z0<w!z0Ix!z0%u!z0;u!z0Ex!z0+x!z0W|!z0G!w{$x!we+w!w{-y!s<+x!w{Wzfy!sb'!w{0!uB$s!s,%t!s,%!sL%5!y`+nfz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$t!s,%!sL%5!yE@~Q1{f|!yE6{O1!s>&!yE<{!yEI|!yE%v!yE;v!yEE|!yE+|!yEVp+01A!yHGnf|!wc+{!wcW~f}Q1u!uh$!wc0!u+$s!s,%t!s,%!sL%5!y,&!t2Mp+01@f~Q1uf}!t53}!t5%!s,$t!s,%!sL%5!xp=p+01CQ1{!vC$!xv5!t=$O1!sD,!x|;!sO&!y#F!sr$!y&%w!y&;w!y&D!sl&!y,%!s3'!y0WE!y0G!wfQB!vM&u!v3&!$7+%1<LS2!w7$B!vZ$!sz&!s6+Q2Ug01=aS2y!t1@!t#&AO1O8!x,$!si%!zl%V!s3$Q2?!sW'O2S2zQ1DO!#c^2p+01D!#s1@!yr,!tt+s!s0+t!s0+u!s0&!y~CG!y~&E!y~9D!y~%E!y~DD!y~LE!y~%{!y~;{!y~HE!y~/E!y~ZI!y~C!s@%f0Q!y:%D!y:2E!y:'Q!y5ID!y5'F!sd%!y5-EQ!y$=G!#y3B!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#u7>!z`1F!z`+F!z`+F!z`+F!z`EK!z`&I!z`9H!z`%I!z`DH!z`LI!z`%|!z`;|!z`HI!z`/I!z`ZM!z`K!xq,H!xqRH!xq'J!tw%!xq-I!xq>K!#{&B!tNKI!tN'K!tS$!tN/J!tN>L!#wF<!z?1J!z?+J!z?+J!z?+J!z?EO!z?&M!z?9L!z?%M!z?DL!z?LM!z?%}!z?;}!z?HM!z?/M!z?ZQ!#5yL!x_KK!x_'!zm$L!x_/M!x_>O!#}#Ap+01N!sf>P!#}#:!yE1N!yE+N!yE+N!yE+N!yEES!yE&Q!yE9P!yE%Q!yEDP!yELQ!yE%~!yE;~!yEHQ!yE/Q!yEZU!yEM!ww$P!ww>S!wwIQ!ww+Q!ww+Q!ww+QO1O5g01?1g01?LS3!vz$SO1g01@kS31!s5&f>O3Q!sC/BF!s5&TO1Q!sM%TO1f?O3!s4-!#3r2T!tZ+T!tZ+T!tZ+T!yS%!uY%X!#vQ'p+01UO1O2Q1W!wi,!sF+s!sF-!$[x6!#bd&!sM-v!sM2g01BaS32g01D5S33!t^&UO1O1Q!s5%!sW&1S34!t'/1Sg01ETS35g01F4S36Q1Xg01FTS37!sm/O2O1S38g01H5S39!sA/S3:O2Q1SQ35Q!sf$Q!sa%!tA'!sa%;Q!s\%!s<,S3<!tY&QQ1ZQ!sl%QQ3;Q38!yk%!s$%!}EAZ!}E&X!}E9W!}E%X!}EDW!}ELX!u3%=!}E:3=!}EHX!}E/X!}EZ\!#M_E!zK5W!zKBX!zKIX!zK9Q32Q!zA+X!zA%!z22!y@3!sO'!y@%>Q!yv+!s<$S3?O2Q!yC2?!yC,>!yC1!uH7Y!uHIY!uHFY!uHKY!uH,@!uH,!s<$S3A!uH5A!uH,@!{cK^!{c&\!{c9[!{c%\!{cD[!{cL\!{c%B!{c;B!{cH\!{c/\!{cZ`!{cSs!ua&!xyG\!xyF\!xyK\!xy,C!xy,!s<$S3D!xy5D!xy,C!{A>!tw$]!twF]!twK]!tw,E!tw,!s<$S3F!tw5F!tw,E!zpIb!zp&`!zp9_!zp%`!zpD_!zpL`!zp%G!zp;G!zpH`!zp/`!zpZd!zpSt!ua&!xPD`!xPK`!xP,H!xP,!s<$S3I!xP5I!xP,H!zG2!tN/a!tNKa!tN,J!tN,!s<$S3K!tN5K!tN,J!yvGf!yv&d!yv9c!yv%d!yvDc!yvLd!yv%L!yv;L!yvHd!yv/d!yvZh!yvI!x#/c!x#Kd!x#,M!x#,!s<$S3N!x#5N!x#,MO!#4n1!t/8e!t/,O!t/,!s<$S3P!t/5P!t/,O!y-Ej!y-&h!y-9g!y-%h!y-Dg!y-L!$C_$3Q!y-;Q!y-Hh!y-/h!y-Zl!#3~K!w`8g!w`'!w],!s9&!wZ3!sE'!%Ce$!wf+!sx4!sF&!s&$2!sf6i!sfBi!sf,!xeAn!xe&l!xe9k!xe%l!xeDk!xeL!$>>$3R!xe;R!xeHl!xe/l!xeY20!xeG!w?1k!w?Bl!w?,g01IXS3SQ!#J|1!$;L%X!$5l$p+01o!vB-!u=%!$JU&f0!ul0n!t&$7i241z!tr$4ftQ1WfEO6!st,n!st<Q1W!su0!$<o&!tr0s!t7+!tr/20!$AA1!th,!sW$!$7Y%!tc&q!#Dn+fB!tj/o!$B/2!sN+!st0n!tg7t!t6+!tg01!$9L1!tg,t!u-$!tg0n!#>e+f?!tg-20!$::2!sN+!st/!u]'g01J4!#v}B5flushp,2ra!#w2-,2HHO<!{B$!~5%D!sD$!yj$!s0$g01KMS3TQ1U!x/$!%JK&2@!#89$UO1S3V!|T%WO2S3XO2S3Y!sx-Zp,1SO2S3Z!s5$S!$4B$!%Oj:!s+%KO1S3[O1S3!#H[$!s$-S3]O2S3^Q!t=%_O2S3`!t='RQ1Z!z/+O2S3a!tB%!zC-!s\$b!sd&cO2S3d!t{/!y%+!|e%1S!y:-!sY$e!sa$O2S3f!s^1j!s^3!x1+!v[%!#D@'!sc$g!sm+h!sm1X!u3,i!sp'!$^z,2S3j!u3&kO2S3l!sd1l!tS3l!}3-!w4'2A!vm+2S3m!tX+n!sr/g01KjS3o!y[$!sx-!s8+Q3<O2!sb+p!s_/M6S3q!s_-R!s_$!s8'!|Q&34O2S3r!sj-sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3z!#9w$3YQ3z!#9B?26!#9B$24!#9B723O1!sD,!#9B=23!#9BJ24!vn%!#|9:3!#|9G24!#9B,!s3$!#9BV8!#9BE!vb&YQ3`Q3y!vkA:!vk&8!vk97!vk%8!vkD7!vkL8!vk%!#xD:3!#xDG28!vk/8!vkZ<!vkG!vb%YQ3dQ3x!vkA>!vk&<!vk9;!vk%<!vkD;!vkL<!vk%!#tp:3!#tpG2<!vk/<!vkZ@!vkG!vb%YQ3fQ3w!vkAB!vk&@!vk9?!vk%@!vkD?!vkL@!vk%!#r>:3!#r>G2@!vk/@!vkZD!vkG!vb%YQ3hQ3v!vkAF!vk&D!vk9C!vk%D!vkDC!vkLD!vk$40!vk:40!vkHD!vk/D!vkZH!vkG!vb%YQ3lQ3u!vkAJ!vk&H!vk9G!vk%H!vkDG!vkLH!vk%1!vk;1!vkHH!vk/H!vkZL!vkG!vb%YQ3nQ3t!vkAN!vk&L!vk9K!vk%L!vkDK!vkLL!vk%2!vk;2!vkHL!vk/L!vkZP!vkG!vb%YQ3pQ3s!vkAR!vk&P!vk9O!vk%P!vkDO!vkLP!vk%3!vk;3!vkHP!vk/P!vkZT!vkGpQ3sg01NAS44g01OWS45!#NZ%Rp,1SQ3]g01PhS46fnp!#jG$Mg01R?S47p-0Q1XQ2Gg01R[S48O1g01SGS49Q!s3'gS4:Q1Xf!v5$;g01TES4<Q1X!sE$TcS4=g01UGS4>!s;'V2S4?g01VQS4@Q4@g01W1S4Ag01WQS4BQ!sQ&Q4?Q!sG$Q!sB$X5S4C!sB;YS4D!$#%$YDS4E!w1$ZO2S4Fg01YgS4Gg01ZNS4H!sA$3O2S4IO4g01[1S4JO7S4Kg01[QS4L!t27f3O6S4MO7S4NQ2ZQ4@O1Q4KO8g01\5!sX,AO2S4Og01\Wf0f2g01]IS4P!z%$!vA$Q!z7%g01]cf0f2O2!z8$dg01^O!u,%f1O3O4S4Ri254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xn$8i294__p!s4%9S4S!x<&1YQ1[!wu%T!#LV$!s3%U!y_-8!s+$9S4Vf0Q3_p!%RU$3i2:7__arith!t@$:i2;;liafast_de!td%;Q1MQ!yR-!y@$Q!yH&Q4;Q!y4&Q4=!w/7Q!xn9Q4MQ!xl9Q!xg'^nS4WQ1XQ4IQ!xp%3]O2O3S4XQ!xm$_QS4Y!sG$!y6%UO2S4ZQ10Q3VO1O3S4[O4Q4JO7O7S4\!xU,!tF>Q!t'$Q!s~&ZQ1<O3S4]!sn'8Q4OQ4R!x/%!w{%!wr%!wj%!wb%!w_+f1!#QQ$f0!u1$!#P]&4^!s=&1!s=&!#Wj';O1S4_O2S4`!#32&!x-/f0Q3Z!x''!wx%!wi%O:!$Pt$`4S4aQ1QQ3^g01`NS4bQ45O1O2Q!s>$g01aYS4c!s;$!#XL$!sT$]!|k&dO2!sQ'!si%bdS4e!si0Q1SQ!s9&!#Ti06O1S4f!#XY%4gO2S4h!t1&!s~%O2Q44Q!#4]'!#V</Q46fop+01_!z+%Q4SQ!zk%k!sM+f<!uk1g01d2!#\3%3HWF!#g$+!#`]%!%df+!#U@$!&&T'!w7,9O!#6b%!{K0!{N5g01eGS4i!y+$:Q1Xf!x7$jf!s@$eS4k!yf$O4S4l!{w[!#4V84O6S4m!zrB!|5&g01fCS4n!s4$!#5o$!&3/%2S4o!|5'pO2S4pO3O3S4q!{S$!|5,!|2J!s]%!{|Ki2<4__x!#:f$<!|21!|5$2!|5+1Tf1!tp$!|<+!|9+1Tf2!sA'!|,8<!|3,i!x[-!yU+=O4!yU/i2=1H!s1$=!|M$!{]'jQ!|C2Q!|>&!#^@,!tc$q!|C&r!|C/jQ!|>34h!s_/!sT%O2g01ffS4s!tG-^!|^'!&-x-!#bc-!&/D17O1S4tO1S4u!#bi2!s$,S4v!}p,!#ca:!#cj0!suAw!~20!u2-k!#3$-1kQ!~a%x!~a2S4yf!#lc$h9S4zQ4yO1Q!u}0jQ!u%-4w!v[5!sO,!tB-4x!w+7S4{f!s6$zQ4{!}|$iN!#h^d!#ga$!sN%O2S4|Q1Q!s6'!w'$4O1S4}O2S4~O2p!#Mb$r!$a}N2Xp+02W!#E4%VO!$Ct%!s0%t!s0+u!s0&!%}S$!#kk'X!#o@<!#po,2!$<m%]!s82!%0m,!ss&!%1R8!si4s!si>!%$_8!si4t!si3k!si,!$y45!sT'!$y7+!sR$!sI$!sE-!$rY%!sB83!sB$!$fbO2Y!t`%!sk,<!$Hm02W!ww+W!ww+W!ww+WO!%D#Kp+02\!#M&%Z!#M&8Y!#M&$Z!#M&CY!#M&KZO1O2S5!#XI:5!#XIHZ!#M&-Z!#M&Y^!#M&E!y~+Z!{^IY!{^4Y!zs6[!{^?Z!{^4Z!si9!{^=Z!{^4Z!{^6[!{^<Z!{^4[!{B/Z!{^1!sB4!{^W\!t`%!sk,!{^3Z!{^+Z!{^+Z!{^+ZO!%E+:!t'$!w6?[!w64[!w66\!w6?[!w64[!w66\!w6<[!w64\!vr/[!w61!sB4!w6W]!t`%!sk,!w63[!w6+[!w6+[!w6+[O!%EeIp+02`!#3l%^!#3l8]!#3l$^!#3lC]!#3lK^!#3l$1!#3l:!#aJH^!#3l-^!#3lYb!#3lN^!zg?]!zg4]!zg6_!zg?^!zg4^!zg6_!zg<^!zg4_!zK/^!zg1!sB4!zgW`!t`%!sk,!zg3^!zg+^!zg+^!zg+^O!%Fa8!t%$!vI?_!vI4_!vI6`!vI<_!vI4`!v,/_!vI1!sB4!vIWa!t`%!sk,!vI3_!vI+_!vI+_!vI+_O!%G9Gp+02d!~0&b!~09a!~0%b!~0Da!~0Lb!~0%!#hg:5!#hgHb!~0/b!~0Zf!~0Ob!yz?a!yz4a!yz6c!yz<b!yz4c!y^/b!yz1!sB4!yzW!t`&!sk,!yz3b!yz+b!yz+b!yz+bO!%H+6!t#$!u\<c!u\4d!u@/c!u\1!sB4!u\We!t`%!sk,!u\3c!u\+c!u\+c!u\+cO!%HSEp+02h!|V&f!|V9e!|V%f!|VDe!|VLf!|V%!#nR:5!#nRHf!|V/f!|VZj!|VG!y5'f!y5<e!y54g!xq/f!y51!sB4!y5Wh!sp$!sk-!y53f!y5+f!y5+f!y5+fO!%I=4!s}%!tj-g!u-1!sB4!u-Wi!sp$!sk-!u-3g!u-+g!u-+g!u-+gO!%I^Cp+02l!{;&j!{;9i!{;%j!{;Di!{;Lj!{;%4!{;;4!{;Hj!{;/j!{;Zn!{;G!x_'j!xC/i!x_1k!sB/j!x_Zl!sp$!sk-!x_3j!x_+j!x_+j!x_+jO!%JB/!sx%!te-k!teZm!sp$!sk-!te3k!te+k!te+k!te+kO!%J]Ap+030!zD&n!zD9m!zD%n!zDDm!zDLn!zD%5!zD;5!zDHn!zD/n!zDY32!zDG!x>$n!x>/m!x>Y3!vG$o!sk&n!x>6n!x>+n!x>+n!x>+nO!%K8Y31!xX&!sm$o!tG6o!tG+o!tG+o!tG+o!%/0C34!y]%32!y]831!y]$!sD&!y]>31!y]K32!y]%6!y];6!y]G32!y]-!s3$!y]W6!y]G!wxQ3!vM&u!v3&!#im$2!w2$3!vU$!su&!s6+!%6SK!vX$8!w{$!sd%!{1%V!s3$!%0r<35!%K3M!tb%s!s0+t!s0+u!s0&!ygC8!yg&6!yg95!yg%6!ygD5!ygL6!yg%7!yg;7!ygH6!yg/6!ygZ:!ygC!s@%!%K3&!u[$!y$/6!y$R5!y$'7!sd%!y$-6!y$>8!%K3K37!t`R6!t`'!te%!t`/7!t`>9!%K3K!t`%s!s0+t!s0+u!s0&!z`C<!z`&:!z`99!z`%:!z`D9!z`L!'#t$58!z`;8!z`H:!z`/:!z`Z>!z`K!xq,9!xqR9!xq';!tw%!xq-:!xq><!%K3i!w4$!tN$<!tS$!tN/;!tN>=!%K3I3;!z?+;!z?+;!z?+;!z?E@!z?&>!z?9=!z?%>!z?D=!z?L!&|D$59!z?;9!z?H>!z?/>!z?ZB!#5yL!x_K<!x_'>!v4%!x_->!x_>@!%K3D3?!sf>A!%F:G3?!yE+?!yE+?!yE+?!yEED!yE&B!yE9A!yE%B!yEDA!yEL!&|W$5:!yE;:!yEHB!yE/B!yEZF!yEM!ww$A!ww>D!wwI!%eF'3!%eF'3!%eF'!v:$5g01jdS5;!#DIB!$/6=Q2i!$;>$g01l9S5<g01ldS5=Q2i!&IT&!s%/iO1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO!$<U$!$<H$8O1S5DO2S5Eg01m<S5Fg01maS5GQ1XQ5=Q35Q1Rg01n@S5!tY%UQ4P!x&$UO2Q5CQ5D!s7&!so%IO<!$EV4!$<g$!$<b+!$:V?Zg01nbS5J!$;R%!s~%K!$:f%!$:d:Q5Ef0!$91$O4i2>7!$GI%!s9$>O>Q2V!wE%g01oIS5L!u:$Xg01ofS5Mg020BS5N!s<%O2S5OQ2ig020bQ1D!wy%2sp!w~1O6S5Pg0224S5Q!s`%Q1ZQ1ZO4S5RO4S5SO3g022TS5T!sF&5SO3!z3%1YQ1Q!|`+g0231S5UQ1<f0O2S5V!wp%5VQ3bO2O2S5Wf4f1!'M0%2S5XO2i2?2Hx!{H$?!s+$!t#$5W!{40!%gX1!sQ$!{4$!zUa5>!$D4%5<Q5=Q5>Q!ys+!$x7$3O1O1S5Y!x/&ZQ5FQ!yn1Q5!sm$5Y!yX'Y!yi+!y^fE!sy'S5[Q5JQ!yYFZ!yY,!yN4Q!yI'Q5MQ5O!u/$PQ!xU%\O3Q!xP,\!xP2!#zh&!xA/e!xA%]f6f1Q5X!#4U%!x3/]!x30I!x3z?!x31?!x3,p!w~&^!w~:?Q1p!~i'p!w~op!wsJ^!wsO?!ws,_!ws0_!ws2j!ws6g!ws%`f8!ws;`!ws0K!wszA!ws1A!}$0eO1S5a!w{&b!w{:AQ5a!|{'a!|{uaO2S5c!x-Jb!x-OA!x-,d!x-0d!x-2l!x-6m!x-%ef:!x-;e!x-0M!x-:g023[Q1D!x,/!#8c3p,2HLO8!st$Xg0251S5fp,1S!wa$Q1ZO3g025Q!snLR!%/''g026g!s^P!%'Y,g028@!u3PQ5!#ss+!u309Y!tSRX!tS-;0!scQ!%+r,g02<E!u9U!$#^+!u9,=\!snUh!sn6?3!snK4a!uG'!%-Z-!t'$3r!su$!uW$@H!tgLQQ1U!%2W,g02A^!scRh!sc-C4!scK3ap+03UQ1Fp+03Z!#J`+=!#H[%[!'VH%5D!'V-$5gO2Q1O!{+$!#J'/!sU11U!sU&h!sU$!&/K+JQ1`O1S5iO2S5jO1S5k!sl>JQ4tO1S5l!st&m!tK&!$Os%!tO?JQ12!sd&nO1S5o!si&p!t_%1J!$UO0!s%d3V!$Tu<!s$=S5qO1S5rO1S5s!v#AuO1S5t!u<&u!u<z!s%55q!u<E!s$/S5v!s73w!s/'xO1S5y!w{C12!$U%$5z!s\%{!uj&|!uj&Sp!%>701Q!%K^%!sT$}O2S5~O1S60!t7A1Q!t/&6!'^I%62!vs/29!sC%3O1S64!u&DK!sT%5!sq&6!sq%5YO1S67!sd@3[O1S68!s_&9!tR,!#HD$6:!y,AfO1S6;!sd&<!vA:!s%1!%AB56=O2O1S6>!vRC26!sV%?!t@&@!t@$g02DIQ5~g02DgS6A!#UK&1S6B!sxAgO1S6C!ss&D!{<02Q!yP+6EO1S6FO3!th>1!&uo$6G!ss&H!ss,!$_T&3U!ug,IO1S6JO!'<a,!s$/!#Z=@]!#Z=%[!#Z=8Z!#Z=$[!#Z=CZ!#Z=K!'/M$6K!#Z=96K!#Z=G[!#Z=-[!#Z=Y!'/VF!wl/]Q!#9&A^Q5hO2Q!#8W6^Q!#8AE^Q5pO2Q!#6>6^Q5uO2Q!#3z6^Q5|O2Q!#3+6^Q!~i$!~T7^Q!~9$!~17^Q!}s$!}f7^Q!}P$!|l7^Q!|Q$!|57^Q!{w$!{]4^Q!{B$!z{?!so1_!w#=_!w#G_!w#=_!w#=_!w#=_!w#=_!w#=_!w#=_!w#=_!w#=_!w#:_!w#A!~zAa!~z&_!~z9^!~z%_!~zD^!~zL!'6&$6!%hX:6!%hXG3_!~z/_!~zZc!~zRa!zX=b!zXGb!zX=b!zX=b!zX=b!zX=b!zX=b!zX=b!zX=b!zX=b!zX:b!zXC!sm1c!vbGc!vb=c!vb=c!vb=c!vb=c!vb=c!vb=c!vb=c!vb=c!vb:c!vb?!~:Ae!~:&c!~:9b!~:%c!~:Db!~:L!'<G$6!'u2:6M!~:Hc!~:/c!~:Zg!~:Re!z;Gf!z;=f!z;=f!z;=f!z;=f!z;=f!z;=f!z;=f!z;=f!z;:f!z;A!sk1g!v;=g!v;=g!v;=g!v;=g!v;=g!v;=g!v;=g!v;=g!v;:g!v;=!}NAi!}N&g!}N9f!}N%g!}NDf!}NLg!}N%N!}N;N!}NHg!}N/g!}NZk!}NRi!yl=j!yl=j!yl=j!yl=j!yl=j!yl=j!yl=j!yl=j!yl:j!yl?!si1k!uv=k!uv=k!uv=k!uv=k!uv=k!uv=k!uv=k!uv:k!uv;!|bAm!|b&k!|b9j!|b%k!|bDj!|bLk!|b%!+'2:6O!|bHk!|b/k!|bZo!|bRm!yO=n!yO=n!yO=n!yO=n!yO=n!yO=n!yO=n!yO:n!yO=!sg1o!uY=o!uY=o!uY=o!uY=o!uY=o!uY=o!uY:o!uY9!|$@41!|$&o!|$9n!|$%o!|$Dn!|$Lo!|$%!+/D:6P!|$Ho!|$/o!|$Y43!|$Q41!y2<42!y2<42!y2<42!y2<42!y2<42!y2<42!y2942!y2;!se13!u<=3!u<=3!u<=3!u<=3!u<=3!u<:3!u<7!{FA5!{F%43!{F842!{F$!sD&O!{F=42!{FK4!zC$S6!&;::6!&;:G43!{F-!s3$!{FW7!{FR5!xm=6!xm=6!xm=6!xm=6!xm=6!xm:6!xm9!sc17!tw=7!tw=7!tw=7!tw=7!tw:7!tw5!zdA9!zd&7!zd96!zd%7!zdD6!zdL7!zd%!&=9:6!&=9G47!zd/7!zdZ;!zdR9!xP=:!xP=:!xP=:!xP=:!xP::!xP7!sa1;!tZ=;!tZ=;!tZ=;!tZ:;!tZ3!z&A=!z&&;!z&9:!z&%;!z&D:!z&L;!z&%S!z&;S!z&H;!z&/;!z&Z?!z&R=!x3=>!x3=>!x3=>!x3:>!x35!s_1?!t==?!t==?!t=:?!t=1!yHAA!yH&?!yH9>!yH%?!yHD>!yHL?!yH%T!yH;T!yHH?!yH/?!yHZC!yHRA!wn=B!wn=B!wn:B!wn3!s]1C!sx=C!sx:C!sx/!xfAE!xf&C!xf9B!xf%C!xfDB!xfLC!xf%U!xf;U!xfHC!xf/C!xfZG!xfRE!wQ=F!wQ:F!wQ1!s[1G!s[:G!s[,!x+AI!x+&G!x+9F!x+%G!x+DF!x+LG!x+%V!x+;V!x+HG!x+/G!x+ZK!x+RI!w4:J!w4,g02EE!$>n%!%rQ32Q1aO1S6WO1S6X!&pi,2S6!sK%!&Rc+!$4766W!$400ZO1S6[O2S6\O2g02FZ!t\$p!$Mq&+04I!#S}$5g02G!%37%4J!$5D&4gO2S6]Q5C!wk+O5!vr&JO1!w4$XQ1\g02I5!w?&M!s>&YQ!+}7&!%]P,4NO!v`'+04If1Q!&XD34OO1O2!si'QQ1Zf2O2S6^Q1Rf2f0!wE+4S6_f0Q1Wp+02hO6O2i2@2Hi!sC$@i2A1!s1%Af1g02JQS6`!s|$WQ6!%wI&1!%v#6Q!%uV\K!$OnAIQ5JQ!%u3%ZQ4oO3S6a!%}w+6b!%tk'6b!%}?G<!wI'!w4,1TQ!'2z$S6c!#8;&4UQ1Rf!&RL%!vm%d!{b,!{?$!%t/%f0!&Z/,3f!{c$!%sw+!wn0MO1!%m1$fO6O4i2B2Hj!tc$B!s+$!%us$\!{n$Xg02JoS6e!sa,f!%cH1!s:&3!||00!wn,!&'<>!&&c?2LGS6fQ!&&c-!~i+S6gO3S6hg02LjS6iQ!&'41!$<d'S6jO3S6k!$TeA!w`%!t1$!&t&$?f0!t</l!%xq$!$=c+3!wB%f0f3O1!w00!sg+!#4h,S6m!%y?$!tf-nO3!|R'?f2!sR/o!tV,!w?+NO1f0!w?2NO1Q2?f3!#5x/3!|q%f1Q6o!|;c!%~6F!w7&2;O2S6pO3Q5JQ!|%+S6q!%}l+!t3V6gQ4GQ4I!su+r!su,B!u&VFQ4GQ6h!x{+!tJ@h!uA0O7O8!~8QR!yJ%2;O2Q6cO2S6sQ!&+P+!~G%t!#6&'Q6oO2Q1R!w}$!~L$3O2S6u!~L0!~R?4!#8p$+04KO4S6v!zS/O2Q1Sf2!z=/wf0O!u3%=!z&3LO1Q6n!z'2!s;$mO3O3f1f2!ypb!y,E!xX-6b!w@KS6x!ta&6sQ!vz%!#9t%Q!vgAS6yQ!vP5!v41MO1f2!#5Q5!}'$f!w#$!}@-S6z!vB~!vB4!{t]!}~+!#6P${!|&I{!|&ZS6|!wh3!{d%!z]$!v\-}!{s&}!x$D~!{l05!{g$!zo%4!x?ANO1Q6z!#6R56z!xA$3Q1Sf4!&=1$70!x<~!x<w4ZO3S71!x<H71!x<[72!x<?!vW$3!x7%73!x7C74!x706!x2$!|s%!x7BOO1Q7!#;c2!s;&3O3!#?qc!|+$!#?I&6h!|8$!#?6GS75Q!#=a&f0Q1SQ6l!#=C-!uv%S76f0f7!#?,6f5Q1SQ2?f5!s],!sg/!uQ&75Q!sj$8!sj86!sj&6!sj:3SQ1Xf!{A%!#P_>W!#P_%U!#P_3~Q1=!$nz&~Q1~Q!%#W%~O2S77g02MQS78!we0T!#@J$9!tX/S79!sJ3f!,'J%~Q77Q78Q!sH5!&<O%!#3@'7:!sXFQ7:!sY/;!sY$!%$z%~Q7;Q21O4!s71JO4n010!s#$20000!sE-:!sE31!sE-f1!sD$S7<!sG1O3S7=Q1!,D141!s/7`O1!s$7S7>!$[$$7?!sq=!&<p,2:!sl9@!sl&A!uZ1!x],!#Ux87=!#UqBf:O2S7!'Fi:7!'FiG4U!yC%:!yC1C!#UdKY!%5[D0124!#3/d71!#3/,{!#3/L!#3+'!&Dx%UO2Q1S!s3&!}k7!#KD'9!#KD71Sf7!sl/7!~Y?Q1Sf8!sT&!~aBX!~a&V!~aE!}4&C!x73f:O3S7D!}Y0!sK4Q1S!x\/S7E!~32!s}51!}z0f1!}y%!}'0!}k1E!~2?f!~17O3S7FQ7?Q!|57V!|5?F!|5D;O2S7!'H-:7!'H-G4V!|5%;!|51H!|5LZ!|5Ig02MnS7I!tJ0!+yQ$f8!tJ1J!sJ3f8O3S7KO2g02NPS7L!zo&7JQ7KO3!xJ$!s1$2O2!#7d8f9!xy+!sc+CQ7D!#d=B[!zy&Y!wn$S7M!z|Bf!z,-!tQ/X!u_%=!u_1N!sJ41S!sJ/S7OO3O2S7P!{'-!s[;UO2S7Q!#:21Q!#:22Q!#:2@O!{E@=!#:2%R!{H5S!{H;Y!{H?S!{HD>O2S7!#r0:7!#r0HY!wC%>!wC1U!{H0S7V!{K?]!{K5S7W!{N1f1!yp'H!|o3f;O3O3S7XQ!{g2!+|$$f<!ti1Y!sJ41S!sJ3ZO2!{2-YQ7Z!{o&!s1$!{o$P!{V1U!v341S!v31!{tC_!{t&]!{t&[!{tZ!'\s$fA!#9L/!sG31SfA!{<&\!{l%]!zg-\!{?3\!{?@!ss%!|f,^!{0&_!sW1O3S7`!{0;]!{0?`!{0DBO2S7!+|S:7a!{0H]!vW%B!xy1b!{02c!{0?a!{07d!{0:!tJ/!&LL$f?!w{<Z!w{%!sG0O3S7e!{[3!$vB$f@!u<1f!sJ41Sf@!xp$O3S7g!{V0fQ7g!{V&!s1$!{V$]!{V1b!vY41SfB!sw&!{QCc!{Q&a!{Q&h!{QE!z'/E!zx&i!ze$S7j!zh-i!z:&k!z:5l!z:;a!z:?l!z:DFO2S7m!z:;m!z:Ha!w|%F!w|1n!z:2o!z:?e!z:7p!z:F!&Fr$fC!z:<^!xL%C!xL+S7qg0!tp$rg02OTS7sg02PbS7t!#uL%`g02QnS7up+04bg02S8S7vQ1XQ2FQ1Xp,1S!s0%Q5j!s9'!&^0%!s4$fD!sE&!#zn'2GQ1XO1O3S7wO!,e:%g02SUS7x!s0$TbS7y!u$&!&@z'4_O1g02V4S7z!s5,WZS7{!s5&O4g02Y@S7|O4S7}O3S7~g02ZJS80g02[XS81!%Wc6!s%X5CO1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8!t$$DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JQ4gQ5CQ!uG2!sC%KO1S8LO1S8MO1S8NO1S8OO4S8PQ2FQ!xO$\fS8QQ2Jg02^4S8Rg02^fS8SQ8OQ81Q!s_%TO2S8UQ!sb%V!sb%Q!s]'`4S8WQ8Og02`fS8X!,k]$4S8Y!sO/Q8WQ8UQ!sE-Z!sE:!zo&1S8[O4S8\!sM2g02b4Q4_Q8S!sX&!#k4&1S8]!|b$8^Q8XQ5xO1S8_O4S8`!sj'0Q8U!sV'!vH$f!yR$cBS8aQ2f!sz$TQ!sm'bO4S8c!sb01Z!s]'Q!sX&!v:$dO4S8e!v72dPS8fQ8bQ!sE%g!uf7!tm$h!t11J!tm0Q!th0[!th%iO4S8j!sw1!t9%!s@$k!t94!vJ%[O2S8l!tD&m!tD1U!t?9XQ!+'P$O2S8nO4S8o!tD7!s@$p!s@1R!x<'!&mZ-!s%/2Q!%<e2!#Xu%8qO1S8rQ8UO4S8sQ2GQ7sO1O3S8tO3S8uO3S8vO3S8wO3S8xO3S8yO3S8zO3S8{O3S8|O3S8}O3S8~O3S90O3S91O3S92O3S93g02eBS94!#50&Q!$'J0!#8V+EQ!$%K$!$0Q+!#zY'!sI'0!#xZ&S95!#d2kI!#WvPf0!tU%!#WT$!$,b+!#W[/S96Q5!,1m,!&{%%TQ5DQ35Q5C!xV&97O2S98g02fRS99!sW,97!#kd/!#8G$48g02g5S9:g02gaS9;!$#<$hJS9<Q1XQ5>O2S9=Q!s?$Q!s:%2iO2S9>!s:1!,2F%2S9?!s9'fO2S9@O3S9AO3S9BO3g02i3S9CO2!w%'O3!w',!&|k$jf1!&|p%3O2S9DO4S9E!$-1Z!#l{A5J!#{~,9F!#}cJ!$-a'!&|q$!%c6%2S9GO3S9HO3!&|c/S9I!&|f-!$#,\oQ!#~z&9H!t&+J!#~zfo!su+K!#pnC!$1|H]!#p6/!#p8Hi2C4__x!}G%CS9!%Ze&1!$1x$RQ!-4I%9MQ!'#5&6d!'#-%S9N!#pR$1Sf!&W,$Q6uO2S9O!$#5-!$>A&QQ1Z!s3%Rf3Q4`O!#q&4!#q01!s+$CS9P!#q6/F!|m+p+02Vp+04\!#HL$6!}r/O3O6O8Q1wQ49!,hm$9QQ9Q!#EU&?Q9QO1S9Rg02i_S9S!#5/%a!#F0$g02jeS9TQ!#CB$cQ!#C=OEQ!#B|+Q7xO3Q!#Br'`!#Br'`O1Q!#Bm$!s0${!s0&O4Q7|O4S9UQ8JO2S9V!$;:$9WO1Q5CO4g02koS9XQ9Q!w`%YO!$=q$Xg02lQS9Zf0O1Q9TQ9UQ8OO2O3O2i2D2bs!xS$DO2eQ!#Ey+Q7}Q8PO4eS9[Q7rQ7sQ7~Q8VQ9!$&&b!{>/!z|B!#xo/oO3S9\!{2'!#x>H9!#Hw$XQ6tQ1Qf!#q3$f2O!$9H7S9^f0!y^14]!$9M11QQ9T!v:$OO2S9_!s4'UO2S9`!va6V!va$a!va-YQ91!va%!'==r9FQ4MO7S9!$=4'g02mNS9c!#5>U!#<,$F!w6'6!'<=HS9d!'@y+9Mf1O2S9e!#<J%1!%_T&n2S9f!~=:9S9gf0Q3c!~-1!$=u2!}e%XQ!wI,!#G7%2S9hO3O1!wP4Y!wP$i!wP-ZQ9!$%]1FQ48Q9:Q9BQ!#;`0S9j!{IOF!#8XB!{k-!wdW9\!wd4!{xKk!ub&!#7`%!#74%2O2S9l!#R^&Sf2!#>0$m!wx$Q!ws4!|H4n!|H0fz!|J%4S9o!w}:`Q!wm:Z!wm$p!wm-\Q8~!wm0!wR~!wR\6g!wRVq!wR,!wC+9m!#Nx'!w?GrQ!w%?!|$%[O2!w18\!w1$s!w1-`Q8}!#Hw%1S!#Zf/DO2S9t!$<?,9u!|@$!t<&f0Q5x!%pv$!#I8$v!#59/!|m3!#F+$!#F5'?g02nOS9w!#:L$o8Q!$FQ/9xQ9@O3O3S9yO3!}P4z!x|+!#Es\!'CV85O6Q9IO7S9{!y[DJ!y[`!#;,$9\Q6jO3S9|!~=$!%w3$xO2S9}!ytT!#C@$!#7<&~!wO01Yf3Q9NO2S:0Q9O!~U+Q9m!w=-:1!xB$!zCD!#Bn$!#7c%:2f0Q3a!#BwAO6S:!#7w05fQ9uQ4`O2S:4Q99!s4%!y[F!#M1$?O2Q9A!y3+!sJ2=!z0-!y_$!yZ2!#Lh,!yYE!#3WE!yDO!#A\E!$;d[9|!#Jk&:5!#4sA|!#JI7!z%V:6!wu09MQ1Yf4!#JD%1Q6u!'JL,RQ1Sf!&pp$!$Iz%4!s?%!#:7+4!#JE,!$+K%4f5O!$IQ-:7!sr%:7!#J]>!zs@8!zs=fz!#Jn28!zw/O3O6!#6r+:4!#5]%e!#7-,!#7'$^O2!s1'_O2S:9!#797`O4eS::!#79,cQ8|g02oYS:;!sQ+!#Y<+W!#fS-SfD!v6/<Q9up!'#^$!$CR~!$CRj!$W[,!#S-?k!$CDZ:=!uy&!$CD16w!yW%6w!$C:B:>!#Q&0!y+-4S:?!y//S:@p+04YQ:<Q:@O!#MLL!}]B!$[B/!#W3'jO3!$6yI!v&'A!}Z'!#8J&1Sf0f!yN$B!y[,!#U1%nO!$7&'!v$'C!#Cx/O2S:D!{~0;Q1wQ!#Sb-9RQ!#SU2!#?H/EO2S:E!z~/F!#f;+O4Q!#R/+Q!#R&%!#SDLQ2f!#ur$!$]g+6O3!#rY%DO2e!t{G!#SA%UO2S:G!tv/H!tvB!s_&b!#Sz$!tB,!~Z2c!~Z$I!~Z-eQ8{!#Bm%9t!wm$!tt=bQ!+ud&!vPGa!vP+a!vP+a!vP+a!vP$fF!vC1!#Ca$Q!#45BfDQ9t!#3}-6xQ6yQ!|+3J!|+$fDQ:J!|'k\Q6iQ!#Uy'!{mIK!{m0:BQ:B!{P3LQ!{AT:E!zyofE!zl4S!y#$ZO2g030fS:MQ9t!''~$!{-E:G!s`$!zsId!zsBe!zs$N!zs-gQ8z!#iU2!#C>5!#Br'w!s+$xQ9>O3S:OQ9A!#C$,!s[2!sR+=O3!#Jd3!sC+?O3!#JO&:P!#Cs5S:Q!#i`2!s+:9Df4!&A8&O4!s2<2!s2,S:Rf!s|>:Q1Xf4O2!sq;S:S!s51T!s5/O4S:U!#LQC!#<X?!#jE$:O2S:VQ6i!#jV,9!#4{$W!#Da'X!#iE_4oQ6iQ!su-Y!suaI!su$V!su+Z!#a|K6i!#jt,:[O8S:\!#FYPi2E4__x4!s4$ES:!#b4&!#3A,f2f!yp$^!s5+4O3S:_Q:_!s8&3!s8%`!#EnKES:af0!$/02fFO3Q7n!$[T+!s:%2!s70Q1SfF!#;3,2S:bf:fCfDO7!#4y-!~Q&!$+I8Q!$+D'Q!$+?'Q2fQ:<O6S:c!s\QfDO6O3!#a@%!#G/&bO2S:d!s4'dO2O3!#3g3gO4eS:e!#3g,hQ8y!#P#5!#U^O!#U#~!#:'-!#Tfa:f!uY0!#T\-9m!#TLVgQ:!#dw:`Q!#KZ9h!wH$h!wH-jQ8xQ!#KUH!$@H+:i!#:U&!s9'!#>c/|Q6~!#>c3jp!#Gi$iQ:j!#>di!#Y`+gO3S:k!#Gw9g!#GwSlQ1!#Gw0:!$@{,!#Gn$7:!#Gn4mQ!#G_V:E!$9G,!#GLs!t%,!#GLT:G!thL!#?I%i!#?IAj!z>$n!z>-kQ8w!#?I5!#=m3!#<z-!#<2$f4Q:T!#<7$o!#<7_!#<+21!/4t%O2S:p!#9c'q!#<1f!su,!#Sl+!#:`R!#:X$Q!#9G6!#8z$!}^-s!#9W4Q:sO2Q:bf6fB!#9:9!#8_RQ:i!#8`-!#8U+i!#8U7k!xs$t!xs-mQ8v!#8U~!#8Ug!#3f$!#8Ua!#8R;!#f0$!x%-u!#8bT!#8_<!wU%lO2!#8g:m!wZ$v!wZ-oQ8u!#8gJUO2S:w!#8b&U!#8]072Q74!#8]3xp!#8]$wQ:x!#8]r4ZO3S:y!#8]84Z!#8]QQ!#8Z5U!#8U&!$qx$UO2!#8\2!#8Y[!vj$z!#8Wo7i!#8KY!tZ${!#8IHn!#8IAo!yx$|!yx-pQ8t!#8IR!#8O2S!#N20O4S:}!#8[n5!'L$$:~!#7_&;0!#8Vf!su,1!#8V}UO2S;2!#8Q5;2!#8Q$2fAfDO7S;!$/@1!#8TYwO6O3S;4!#8W4!y3$S;5!y+4pO4!#J--!$En'!#8\6j!#8\z!#ItB4G!#wg%8qO2!#8M&!#8KiQQ9m!s~$!#8/V1Q!#~Y,rO2!},6sO4eg031GS;6!w+%O2S;7O6!s$Ag031hS;8!sr/!$KP%PQ93O3O4S;9eQ;9g0335S;:!t'$!tJ'aQ9UO3S;;!s['s!s/'!$L?'!$Lb'!$MJ'!$Mx'!$NC'!$O''!$ON'!$Ov'!$PQ'!$Q>'!$R3'!$Rc'!$S3'!$Se'P!$Lf+!s$1S;<!s/'=!s/'>!s,%?f0O4Q!v%+aQ9UQ;?O4S;@eQ;@g034IS;A!{Z$!%SB&dQ5gO2S;B!&X=<4dQ5hO2S;CQ5kO3S;D!sG6mO2S;E!&Ar1S;F!sQ6pO2S;GQ5sO3S;H!sG6uO2S;IQ5yO3S;J!sG6|O2S;KQ60O3S;L!sG562O2S;MQ64O3S;N!sG66O2S;OQ67O3S;P!sG69O2S;QQ6:O3S;R!sG6<O2S;SQ6>O3S;T!sG6@O2S;UQ6BO3S;V!sG6DO2S;WQ6FO3S;X!sG6HO2S;YQ6JO3S;Z!sG52!u]$[Q1OfF!w5%\Q47O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;!xs$hO2fvQ;AQ;DQ;hfr!s1$FQ;gfn!s1$HQ;ffj!s1$JQ;eff!s1$LQ;dfb!s1$NQ;cf^!s1$PQ;bfZ!s1$RQ;afV!s1$TQ;`fR!s1$VQ;_fN!s1$XQ;^fJ!s1$ZQ;]fI!s1$\Q47p+04^Q1MO4!s$=!v7,!{+$Q!$Fh'd!$FhPF!$Fh,S;i!$Fk1!#n{CO4S;j!$Fn$;kQ8J!$gI2;C!tk&;kQ81Q8KO1S;l!sL4E!sL1LO1S;m!sL4G!sL-XQ5rO1S;n!sL4I!sL-_!sD4K!sD-SQ8J!sp$}O1O2S;o!sT4M!t@063O1S;p!sL4O!tf1YO1S;q!sL4Q!sL-[!sD4S!tf66=!tf%r!sT4U!sT+g034dQ;oQ8!{e$s!sQ4W!u91EO1S;t!sL4Y!sL1IO1S;u!sL4[!sL-T!sD&47!$kb$!s$9S;veQ;veg0362S;wQ;k!}}&F!%<y$g037@S;xO2S;y!$og%;xQ5DQ8JO4Q2FQ!s=/1UQ;l!s=55lQ;m!s=6oQ;n!s=6tQ8_!s=6{Q;o!s=561Q;p!s=65Q;q!s=68Q8[!s=6;Q;r!s=6?Q;s!s=6CQ;t!s=6GQ;u!v26LQ8TO4Q2GQ;yO!#<%3!s$/S;zO3S;{eS;|Q;{Q;AQ1YQ3ZQ1R!&t8?!s%~!s%C6ZO1S;}!$dc6!s$mS;~O1S<0O2S<1O2S<!$4x$!$-4&5jO2S<3Q1RQ5jQ!sM%4O2S<!,l}$YQ4|!v`$!#6W%5aO2S<6O2S<7!sn/fGO2S<8Q1RfGQ1JQ;}O1S<9O2S<:O2S<;!tC0!$'v,<<Q1R!#U8+!tO%=O2S<>!#;A$<?O2S<@O2S<AO2Q;AQ3ZQ<!#Ht%!+a'+_p,1Sp+02!$S23M!$RB_!+g&J!$]{$EQ1X!u:&B!#M~&<C!$QkI<D!tu&4^!%hM$<0!$Uw59S<E!+fT'!ug6O4Q;AQ<5Q<A!s/$3Q<4!u{c!$6KV!%g`'!{Z/1!,<^-1O1S<FO2!%bK/Q4M!+b2K!$7V$!%hz05iO2O3S<G!#MC'!wBIH!$V/+1QQ<Ff0O2!%k:$!zp%?f1!t&$S<I!w[9Jf0Q3X!'4V$+02a!zEq!+oxW!$]S&!+f'R<GQ5JQ!{$+!vaKK!va+f1Q1Qf0!$B@,<I!{4<Lf0!w9%!vZ$O2S<M!vd;!{B&7Q<@Q;AQ4|Q<6!~g24~!'F5'+02?!wL~!wLS!z]$4}!#Tu+7!#3aN5c!wTRN!wT4!tJ$2!#3a$5a!wS9Of0Q4|!va>!wI&;Q<?!s/$8Q<:!#_0+!vrU!$C:-K!uRCS<!'OH$!$Hg+0O2Q!+zV0S<Qf0fIp+0!+la$!xl:!$2j3g038!#C;%9!#aL$UO2Q9>O3!$O9-!$UF'<R!$F9M!yO;!+q[Bo!yO,6[!yO8!vs:q!#:TU9!#\OX9S<S!#\L,!+qQ$f1!u#%!$Mt&!+TH$!$qS$1Rf2!t<$!#\e?9S<Tf0Q6Y!$Fg,IfKp+04_O5!zP6>Q47!s/$<Q<=!~Gb!$i1+!zSF!u|'U!t=&9eQ!,&$7<V!$gw4Y!#4N9!vo,!y~/!#hP/1Q4jO4!#=Q|6X!#=0$9!#<8&Q4m!z8E!#d',<C!y^Qi2F4__p!#l5$FS<W!u~0!#=-$6Xf1O2!%ro$!$T~/d!$T~-f2!#9c0!yv8!s+$FS<X!$S{$6\!&2K,!$J+'K!wk%6!z-2!#We-!#FW-g039`S<Y!#WU%e!#WUPG!$w?<!+N3'!s0$!#WR$b!#WR'!+Ox$7|O4S<ZQ8IO2S<[!#<f%[!v%$O!#Ik0<YQ<ZQ8KO2S<\!sO&\!sO>LO2S<]!sO&]Q5a!sO;MO2S<^!sO&^!#3Z$!sO8NO2S<!029%<_!tI'!#Sv-S<`eQ<`eg03:jS<aQ<ZQ!#S_$5GQ1XO2S<bQ5Q!'\F%8IQ<0O4S<cQ2FQ!s@0K!s@&d!s@4LQ5aO4S<e!s@4MQ<9O4S<f!s@4N!st&gQ2GQ<bO1S<h!#Q;,<iO2S<jeS<kQ<jQ;A!zz,1Z!x>,d!x>+d!x>+d!x>+d!$:J$0O6S<l!vB&lQ!05=$S<m!zx$!#Wa$!t&Z!#vQ$!t/%n!t/&n!wt&S<o!t/%S<p!t2_i!t,%q!t,&q!t,+r!t,'s!t,^5>!t,%t!t,&t!t,+u!t,'v!#PN%wO2S<xO2!#=r$<9S<!t5-f0O2Q<mepB0123Q;AQ<pQ<x!sR%=WS<z!tW,!sR%o!sR/sQ<wQ1XQ<z!tt,!sM%r!sM/v!#AU%<z!u9,!sM%u!sM'!#3Y+!v42g03?5S<{!#3Z%g!#3ZPI!#3Z<!w'D!#3Z'|!zL%3S<!%~^%<}Q!0<c'!zI6<{Q<|!y|-3S<~!s_&~!wn&!s_@i!sZ$=0!sZ%=0!sZF!x~$3S=1!sZ&1!sZ1!#3_+S=2eQ=2eg03@@S=3!vu&f!vuQH!vu=!+\$'!s0$!vu%c!vu+c!vu,=4!#3c22fQ1bO!s=5!%Bg%<9!sB6i!s=85>!s=%!#4J+S=5O2S=6eS=7Q=6Q;Ag03AOS=!#sc&e!ve$Qg03B]S=9Q1~g03CiS=:Q!%Jt$!#Tz%hO1O1S=;O3S=<!%T8$==O4S=>Q1YQ!su3Q!sp$Q=:!%H8-5YO3S=?!sc&@O4S=A!wi$Q;A!xD&6]O2S=B!#=w$!wV$=;O!,7+$S=C!#O-bN!#V_N!$1>+!#O$$gO2!$1;'!#DJI=!#Zx'!,GV%!#@D$!sq$!#NE6=E!#]i/_!#]i~!#]i<!un1=;O2!%?n%!,ErPS=F!#]n,!#C7%!x<+!ut7G!#]v/_!#Q73!~Z+!$d=$<|!%9C$=H!vp&!t4%Q=H!t5,O!~P$E5S=IQ<|Q=<O2eQ1~p-0Q5T!zc'=O3S=Jg03F@S=K!{/0L!sJ0LO4Q!so&LO2!%l;/1eQ=>eQ;AQ!{:$!{8,!$h61IO2S=M!$R{-!u+'M!+#`$4`O!$9R0!%,F|:5!$n{K=!+,j%!%+[&!uQ$:1!#H;<S=Of0fK!#Ld-1@p+04b!&2~0!$0D~!$0DP!$<z'5[!{V4!$0Gj!$Ai$!xV+!$0OF!$xj2!vq02[p+04a!#Ko4!|85UO2S=P!z77P!t_,O2e!{G'?!|87@O3Q!|0;@O3S=Q!|0,Q!|06Ae!#A#%g03GJS=R!sq/!#I\$!st$O2S=SQ==Q2FQ=SQ=@Q2GQ=SO1S=T!#:t$UO4S=VeS=WQ=Vg03HYS=Xp,2fxQ1dg03IkS=YQ2!%^J-NO1S=Z!#hO%=[Q2FQ1~Q2J!s/~2GQ1~!#tn:S=\!sP$?Q;xO1Q9XQ;x!%Bx$=]!s?6bO2S=^!s?6dO2S=_!s?6iO2S=`!s?6n!#]i$!s<&O1S=a!te/bQ;zQ<iQ=Up+04!#A2%!#ASDJ!$&U-=cQ7x!#AT+e!#AT'e!#AT'e!#AT'eO1O4S=dQ7|Q1z!%mX%fQ1|g03KBS=eQ8XQ7>O1S=fQ2F!u:$1!#AS$!s4,!$Cv%1S=g!s<&;l!sE,5!sd$h!s7-?O1S=i!s7-@O1S=j!s7-AO1S=k!s7-BO1S=!s{+J!t5'm!sI,83O1S=!s7+U!s/'!%c'&2;O1!$mp$!xA$!s/'!%D+$!sm-8!s409!s40:!s4+;n!s='_!s8'o!s/'p!s/'q!sJ'[!s8'r!s/'s!s/'t!s/'u!t6-E!tD0F!s40G!s40HO1Q2G!yc%3!s$CS=n!sGCoQ2Gg03LQS=pO1Q=ZQ!#Ff$!#U<'!#U''!#Tr'!#Ta'<gQ!#H,5JQ12Q;~!y6%q!#H:<!sB8i!s=85>!s=9?!s=9@!s=9A!s=9B!s=9C!s=882!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9!wd98!wd98!wd98!wd98!wd98!wd:D!s=9E!s=9F!s=9G!s=9H!s=%!#\z-!s$cS=!~~$=9Q=<!s/'?Q2GQ=9!~=%S=sQ2G!#=B%=9O2O1S=t!sH'Q!#`;%!s%$;x!#`A$=uQ5GO2S=vQ;xO2S=wQ5QQ!s4$!s/$uQ5GQ5Q!sV%!%nF$O4!$Tq,8!$4a%!s^E!$\|%!sc0i!scKZ!s^1d!s^J!#B2&!sc0b!scHJQ4gO4Q5CO4Q8OO4!vd$w!#6E&S=xO3S=yO3S=zO9S={Q;?Q4PQ5Ng03M]S=|Q49!$J<$2S=}!t0$!s9+Q!sU$O4S=~O2Q1GQ=}g03NlS>0Q1dQ=YQ=[Q21Q=\Q=bg03P3S>1Q1z!#><%!-Lv$=cO2Q=UO5S>2Q!$KP&8Q=~O3dQ4Qg03QES>3Q16!&&;$6f1O!&&B'6f2O1f1f0!$Yw'5Uf3f2O2!s/%!&%B$>4!#G$$!sI,!$&`$!s/$0O2!sc&6f3O1!sA$!&%?%S>5Q>4!sB&4!&pV+1000g03Qc!+Pt%3f0n20!#Ea&12!s-%0i2G2b!#n4$Gi2H2b!%Od$Hi2I1n!s1$IS>6Q!uR4>5pB112G!s+$H!s+$IS>7f0Q1<Q1{Q1OQ1zO1S>8!+Jw&zO!&XS&5U!sK%!uT$Q1<Q>8O2O3d!#M&%=S>9f4f3!u/&L!&09-g03RGS>:!#]O%i!#]OPK!#]O<!,4B'!s0$!#By$f!#By'f!#]O+>;g03SRS><Q={O1S>=!xG%YQ!0jB&Q!0j=$3T\S>>g03UjQ;zg03W8O2S>?Q>=O2O2Q2JO3S>@!$Ax%!&-d'kf1O2S>AO3S>B!#M',1!ut%XAS>C!#JN%gQ>;Q={O4!&3G4!'e#%4!'da$S>D!&3G-OQ9TQ!u>$YKS>E!u>&FO2O1g03ZSS>GQ>;!se$g03[`S>H!sJ&IO!'JT&!#b-$!y7$2O!'0b0!wd+j!wdQL!wd=!,6x'!s0$!wd%g!wd+g!wd-JQ!wW0!v~5!-^R%S>K!v{2Q!vv+hQ>J!vv:!-b,%4!-ag$S>L!vv5JQ!vi%Q>GQ>J!sv&!vW9!&8S@k!t:&i!t:&!&It-7?!s@,!$HW%!'//2!'/$$S>!$UF,!&7A4NO2S>!'`?:>!'`?G4iO1Q2?fN!$yj,3!sZ$!&7>'>P!#52%!&7>7m!{X%QO!&7A0>R!yz1f0!yv3l!yvQN!yv=i!yv+i!yv+i!yv+i!yv-S!yvCn!uD%TO3S>U!yy<jQ>S!yy:!,>i%4!,>K$S>V!yy5S!yy/S!sv&!yy3!vI0m!vIQO!vI=!,;Z'!s0$!vI%j!vI+j!vI-WQ>=f1!vI51H!#;;$S>X!vR&o!s5%YO3S>Z!vR<kQ>W!vR:!'ib%4!'iD$S>!&J9+1!vR'W!vR/W!sv&!vR1!}EAo!t2&m!t2&\!}E4m!}E8!}7ARO2S>!0`':>]!}7Hm!}7%R!}7>^!}7>5!&}n$>_!}73`!}74!yf+o!yfQQ!yf=l!yf+l!yf+l!yf+l!yf-aQ>=f3!yf86!u8%b!uG&!,>%%S>c!yc<n!u?%50!u?QR!u?=m!u?+m!u?+m!u?+m!u?-d!{+95!,B}%4!,B_$S>e!yx+4!{+'d!{+/!u?&!{+4!v=47!v=%f!v=&!#EI'g!v=<o!v=&1!v=QS!v==!,@s'!s0$!v=%n!v=+n!v=-h!v=:!'k}%4!'k_$S>i!v=+5!v='h!v=/h!sS%!v=0!~A@53!t0%51!t0&j!~A3!s@&!~AQVO2S>k!~A;k!~AG51!~A%V!~A>l!~A?5!xp%m!~A3n!~A4!yQ29!s_%oQ>mO3S>p!yH;52!yH&4!yHQV!yH<!uj$!yH$!s0$!yH$!s0%!wj%!yH-q!yH:!,F#%5!,Ea$S>r!x>+8!yH'q!yH/q!sS%!yH2!u[-!$%g%55!u[QW!u[=2!u[+2!u[+2!u[+2!u[-s!u[:!'l\%5!u%%S>t!u[+9!u['s!u[/s!sS%!u[-!{{A7!t-&5!t-&u!{{45!{{VZO2S>!/sn:>v!{{H5!{{%Z!{{>w!{{?!{B$!{x3x!#;;4!xl'5!xl&7!xlQY!xl=4!xl+4!xl+4!xl+4!xl-y!xl:!,Ga%5!,GC$S>z!wd+<!xl&!u&%8!u&QZ!u&=5!u&+5!u&+5!u&+5!u&-{!z5/!tt&!z50!uC3!'m%%5!'lc$S>|!uC+=Q1O!#ob$>}!sH,O3S>~f0!wr$!su'!s[3!ux+9!uxQ[!ux=6!ux+6!ux+6!ux+6!ux,?0Q=f!ux'?0!u/%2GQ=pO1O3S?1!v$<!-p5%5!-oo$S?2!uK+>Q!ux%!-p1&!z|%e!}+$>~Q>6Q!#Y|&7?Q>}!#Yt%7>!#Yt17?!#Yt+}!#Yt/!#8J&I!sM$>Q1MQ1N!s2%O2dO3Q>}O3Q6`Q1=Q>}!sQ$!u43!,GT%5!,G6$S?3!u4+@f0!s?,O3i2J1b!x,$JS?4f1Q7?f0O6!sx5;!sx&9!sx&!&}^+?!#43%!s@%O3g03\iS?6!#5$=!'l|%5!'l^$S?7!#5$3;!#5$U`O2S?8O1S?9!#5'7?!,I$&S?:!#5-@!'ld$f`!#5--S?;O1S?<!#54-?=!#54>!'le5S?>!#54-f@Q;A!v=&!wj/!u{&!,L<1@!u{51HfA!%&U$??!v,3_O2S?@O1S?AO3S?B!s\37O2S?C!v:'@!v:+DO3S?E!sT3=O2S?F!vG3!,LL$f_!#8O2S?G!sd0BO2S?H!sd$!1Kl$?IO2S?JO2S?KO2S?L!vD%S?M!vj1N!vj&!,Lp5S?NO2S?OO2f0!ve$!v@%?Og03]CS?P!{o$f@Q2Ip+057f8Q4QO6S?QQ;AQ?MQ?NQ>N!s2$BQ?Kg03^dS?RQ1=Q!vk%!#4g'=!#4gP_!#4g<:!#4g':!#4g':!#4g':!#4g,Sg03_BS?TQ=o!xP$O2O1Q?Af=Q22O1Q4P!tw$AO2O6Q?B!~m&?9!w:$GQ1=!#WS$!y#/aO2S?UO1O!&P_$J!sj'9!#4H%!se$?9O3eQ1HfB!yn&Vf0O6i2K1ApB212K!vO$EQ?JQ!vJ&!%+u&?SQ!t|&7!t|'Df=Q27!t|,D!t|%E!t|':!t|5?!'k4+!tt1:!tt,:Q?:!tt,!{-$W!'Pg'!to%GQ?I!to&!z@$!+ne$2<!#6K&5Q2<!#6K$2DeS?XO2S?Y!u?3?X!u?&1O!x1N!%[G%_!%{m/1S?Zf=Q?X!v',Z!v'$!uI&YQ?Z!#7{'!t=/!,Qd'!s0$!t=%;!t=+;!t=+`!%|:,?[!t@%\!v}3!}p-!-~@$fa!}p1S?]!w>+!%{y$?;!sZ$!~&%Of0O1Q!sJ+4!uA'<!%jX,!tb$?[O2f^!uU,\Q?<!wx,=O2S?^!yn%L3A1!$AW$L!yg'H!yg4B!wN,1ZO1f=Q2B!vg+!#3[&2S?_O6Q?I!vd,1ZO1!uz3Z!yq-?_!uP+!sR&!sG'!ty'BO2S?`!ys,!$RB$i2M2_H!sk$!#4^%f:f1g03`LS?af1Q2IQ2IQ4Qf0O5O2i2N2Hr!sU$N!s+$1S?b!$S6&i2O3Hms!t,$O!#>?$i2P4__rc!s4$P!sX$Oi2Q4Hinv!s4$Q!,EM$n211100001012!s/$0!#Bi$=i2R3Hf!tA%R!sSES2H!1Yy$S!sRC!#:V%!sL&0!sL-123000i2T1e!u-$Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!uy%Xi2Y4Hsc!&fj$Yi2Z4Hsc!,:;$Z!#M>5!&}0>7jO3S?c!&|CV?c!&|C$!&zo'!&zF2ei2[2Q!s5%[!sb$2YQ7qO1!%Mj,!&tF%!%G+,!%G>'!%GP'!%Gb'!%Gt'!%H-'!%H@'!%HR'h!s/'j!s/'!%I0'!%IB'!&o8-1!&o8-?d!#|#'3S?eO3S?fO3S?gO3S?hO3S?iO3S?!vR$kO3S?lO3S?mO3S?nO3S?oO3S?pO3S?qO3S?rQ!&]&1?qQ!&YY1?pQ!&UA1?oQ!&Pd1?nQ!&Lk1?mQ!&<j1?lQ!&1H1?kQ!&%e1?jQ!%u61?iQ!%p~1?hQ!%ix1?gQ!%d=1?fQ!%_s1?eQ!%Y3-!ve,Q!%Y84!&&~4!&%r,!&'B9:OQ9yO3!&&A6?s!$Ja'!%YSD!%e09;0O6!$JzB!%XZ,!sH:!%~h,!t6::[O6O8S?t!%YBW!vc/:^!%eR'Q!%~:$:`!%ed:!#D<&!$K84ES?uQ;!%em3;4!&DF%;5!%ec4?dO4eQ!%TRBQ!%TK9?rO3O4S?veQ?vQ!%TF$!%T6'?dQ;>O3S?w!%R35?wO4S?xeQ?xQ!%=U$!$kF$!$^&$=WQ=VQ!$J5+!$/Y&!$Iey1!$Ie6S?!za$S?z!s,%{Q!$H,3!$GQ$!$F|5Q!$Fw%@O1S?|Q!$BN'!$Fw,!$Fj4!$Fb'!$FZ'!$FR'!$FJ'!$FB=!$F:5!$E;'!$F,'iQ!$CJ$S?}!ub/!s$1!#V,&Q=ZQ=rQ=sQ!$8s,=zO9S?~Q?wQ4PQ!$4h3!s@$O4S@0!$4h&Q!$4c1!vg%!$4B/@0!$4B$Q!$0S<Q>:Q>;Q><Q?~O1S@1!$/$7Q>>Q>?Q@!$S+$2JO3S@2Q!$-R3Q!$-M0?~!#]|'!$-37Q>E!tD&3!#\I'!$-%$Q>H!s@&4O!$,|H>JQ!u20@2Q!$+DB!tm/!$+&7!te-!$+&%!t]:!#?35!$'h0Ap!$'hBJ!$'h$@5Q!$&?'!$%k2S@6!$%n->S!uh5!$$3A!uh/!$#q7!uh-!$#q%!uh4!tL'WQ@1!#~P,@2Q!#~,B!tL/!#}k7!tL-!#}k%!tL2!w-7\!w-4!#}Q8@5Q!#|$'!#{T2S@7!#{W$>aQ@1!#z6,@2Q!#yn?>d!uL0!#x37!uL-!s\&!uL4!t:+!#wk>>h!t:0!#v07!t:-!#v0%!t:0!v^7j!v^3!#un9@5Q!#tE'!#sq2S@8!#st$@2Q!#s]?>q!u:0!#qz7!u:-!#qz%!u:2!#qz/>s!sx0!#p?7!sx-!#p?%!sx-!v27u!v245!v2<!#nT&!#n'@>y!tu0!#lH4>{!tu/!#k#%!tu0!s`%!#je2@O1S@9p!#je-@:!#jeD?0Q?|!#YP$!#i/1!#hm/!t$%!#hm6@:!#hm/AQ@9!#hm&@!#hm2A!#hm'@9!$Cc0@;!#S<&!#hp$@!#hp,@!#YK$@9O3S@<!#T8%@9Q!#h&$A!#h&,!#gh0!wv$!#gh&Q!#gc4!#gI0!sT$;!xL;!#el'!#eCJ!su$!#eC8@5Q!#bz'@=Q?NO2S@>!#bQ1@>Q!#b3$!sH$Q@5Q3S!#8n%1~!$hK$f0Q9fQ47n0112J!#Q<'B012TQ1MQ21f0O6S@?Q9fg03a]S@@Q!#eY'?VQ!#iJ0?WQ!#i:0?^Q?<O!+D5&?`!#Wp+S@A!u|%f0O2!#V^&\2Hc!tK$\Q!#W0+!sC$!#W%%!s+$!#Vy%!s+$Q!#UpGR!sLH!#Vdc!tl$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#V0SkO3S@B!#V0V@B!#V0B!s/$[f0O1n10212J12101021112T1112I!u&$J!s+$1i2]2Q!$O2$]!#V^'e!#V^+!#L#&\!$7w%^!#hsP@!$2G<!-uq'!s0$!$2G$[!#bQ&4[!#hs+@CO3S@D!#X7~!#X7'!#Wt-iO4S@E!#Wt,@FO3S@GO3S@HO3S@IO3S@JO3S@KO3S@LO3S@MO3S@NO3S@OO3S@PQ!'Fn'\!'Fn;A!'Fn295Q96Q98Q!'D779LQ!':n1B!$u</Rp+04Xp+04Y!':n:!&2::]!~/$S!#nR'4_!x]QA!x]=\!x]+\!x]+\!x]+\!x]-Q!%$7$@R!':T$@S!':T%!&3a8@Q!':@'!{+$!&3a0\Q@C!'::$!{7&@DQ8VQ@O!vj']Q9^f0!v`14!%JO3Q!t8$C!$sv$@T!s4'UO2S@U!t?6V!t?1YQ@N!t?'dQ!'4b6RO!&=09!t;,!'4b'@V!&=81!tB%Y!tB1ZQ@M!tB'kQ9n!u[0fv!u]%4S@W!tF:UQ!t6:Z!t61\Q@L!t6'qQ9rQ!sx>!u@&!',z4!t$%\!t$1`Q@K!',w8@O2S@!'+d-@YQ!',\&Q9~Q!'$#4!|07O6S@Z!tz05fQ@Y!%5U$@[Q99!s4%!s~&:6Q!&y24!vq2!}20!&y2=@[!&y27@C!&y2'@C!&y2$@\!vI8`!vI1cQ@J!&Bj+\!#3;+!&Bj'!'hx'!vS-]Q@Yp!/+l$!uX%=Q!&uK1B!uE-4S@^!uH/S@_p+04UQ@]Q@_O!%0U&:AQ:C!z'0O2S@`!v&0;!#42F!x_/AO2S@a!u2/bO!&A7I!#3~C!#u0%A!&s6W!#6/,@Q!~o&c!tv/dO!&ASC@Q!&s6>!x^%c!x^1eQ@!#t-$XQ@!#cV$!tq=^!&s3O]!vM+]!vM+]!vM+]!vM$fB!&s3@!z>:f@Q@X!z-/!&s3$!yl3e!yl$f@Q@e!yk,KQ:LQ!y\T@a!y<ofA!&qQ5@!/cF$Q:MQ@X!&qLB!yD'@c!&qLI@Q!&qL>!y1%e!y11gQ@H!vT']!&D'4]O1fBO3Q7b!&Cx+!s:%2!s70Q1SfB!&g|/@ff6f?f@!&g|@!#C\CQ2fQ@]O6S@g!s\Qf@!&g|1@C!%1]$@h!s4'!&g|2!v?%g!v?1hQ@G!v?'fQ:gQ!#8S1!#;I/!#6|8h!sx1jQ@F!#6|I!&Tn+@i!yU'!s9'!|%0|Q6~!|%4jp!#6o$iQ@!&dQ+:lQ:mQ!#6`V@!$&u,S@k!#6Po7^!#6DU@c!t_/l!|-Ii!|-Bj!ws0!#IG+Q!#vV4!#u_-o!#u_Y:q!#u_D!&`k,!#twY?u!~65!}i%!v_-m!~F5Q@mO2Q@ff2f>!~%4!{`,!}QRQ@!&V?$!#@]-!}L,i!#Cu8@EO4eQ!&K;$@DO2!#u^D!s]$!#u^'@PO3O4S@neQ@nQ!&J~1]Q@QO3!sS&@EQ;=O3S@o!#uk0]Q@QQ@oO4S@peQ@pQ!&Hs1`!&Hs$@q!&Hs=`!&Hs$@r!&Hs$@s!sG6mO2S@t!&Hs2@u!sQ6pO2S@v!&Hs$@w!sG6uO2S@x!&Hs$@y!sG6|O2S@z!&Hs$@{!sG562O2S@|!&Hs$@}!sG66O2S@~!&Hs$A0!sG69O2SA1!&Hs$A2!sG6<O2SA3!&Hs$A4!sG6@O2SA5!&Hs$A6!sG6DO2SA7!&Hs$A8!sG6HO2SA9!&Hs$A:!sG522O2SA;Q1OfB!w5$A<!%c0$A=O2SA>O2SA?O2SA!tY$AO2SABO2SACO2SA!tL$EO2SAFO2SAGO2SAHO2!&Hh$@sQAH!&Hh$@uQAG!&Hh$@wQAF!&Hh$@yQAE!&Hh$@{QAD!&Hh$@}QAC!&Hh$A0QAB!&Hh$A2QAA!&Hh$A4QA@!&Hh$A6QA?!&Hh$A8QA>fF!s1$:QA=fE!s1$<!&Hs%Z!&HsK!{+$!#U/+`!#U/PB!%ED-AI!#U21!#DcCO4SAJ!#U5$AK!&Hs5@r!tk&AKQ!&Hk4!|J$!sD'!&Hc3@v!sD-!&H[3@x!sD,!&H[4@z!sb-!&HK3@|!sD-!&HC3@~!sD-!&H;3A1!tF-!&H;3A3!sb-!&H'3A5!sD-!&Gv3A7!sD-!&Gn3A9!sD-!&Gf3!{w$!td'!&GfIALeQALeQ;wQAK!yQ%;zO3SAMeQAMQ;AQ!&@;$!&?r$!&?W1!|]$NQ1RfCQ<9O2SAOO2SAPQ<!}3$QO2SAR!&>oF!%}Z7Q<DQ!&<V1!sN2!&<V'A!|r$!&<V,Q<HQ!&8]2!&?|7Q<KQ<Lf0Q!&5H,!&=d87QAQQ!&5HG;!t79NQ!&295;!t:7!v`$!s/$NQA!#]c&<PQ<Qf0fEp+04\O!&0e5Q<SQ!&'x4EfGp+04[!&'xJQ<UQ!&&F6U!uL9WQ!%~=@G!sb%!%~=JQ!%~8'a!#4rPC!#b{<!/Wd'!s0$!#4o$^!#4o'^!#b{+AS!%~8$ATO2Q1RQAT!%}g9AS!%~8$AU!sO&U!sO>LO2SA!-V{%AV!%~89AS!%~8$AW!sO&W!%~89AS!%~8$AX!sO&X!%~87AYeQAYeQ<aQASQ<iO2SAZeQAZQ!%|>:!'EVG0O6SA!&%N%A[!%|>&A\pB!%|>?!t&F!%|>,A!&%]%A]!%z0&A^!t/%SA_!t2_!%|>$A`!t,&`!t,+a!t,'b!t,^!%|>%Ac!t,&c!t,+d!t,'e!#@4%fO2SAgO2Q1XQ<!t0-f0O2QA\!%{>,A_QAg!sM$z!tM,!sM%^!sM/bQAfQ!%|4-!sM+a!sM/eQ!%|41!sM+d!%|4CQ<{Q9U!%zf&Ah!u]&h!%zfB9U!xL-3SAi!s_&i!%z2B9U!%zf&Aj!sZ&j!sZF!%zf%Ak!sZ&k!%zf;AleQAleQ=3Q7}Q=5O2SAmeQAmQ;A!%w,+aQ9UQ==O4SAnQ!%wF-!s?$!%wF91UO3SAo!%wF$ApO4SAq!%wF'=BQ!%w#&Q=DQ!%tY1[!#6g7=FQ!%r31[O!%r3;9WO!%ha&9V!%qx/Q=I!uE$!%qs,=J!%hV+!ub%!%qR%!s1%!%hH3Ane!yb$qQ!%qR-:!11D%:z!%q,-=NQ=Of0fG!#8_+!#6s%!%nx~!%nx]:y!%nm~!&FO$!%nmZG!#<~/Wp+0!+4B3!xr-:H!wW&{!xj2Ao!%nM5Ap!%nM-!{@%L!sB-SAr!y'+Ar!y'6q!%nM&Q!%nH'!sl$!%n4%!%n=&ApQ!%n5%AsO4SAteQAt!$Jv4?zQ2!%k1+!%l20!%l#0!%kt0=`Q!%kF+SAu!$J=%Asp+04dQ;iQ7xQ;j!$J=/b!$J=%!$J5~!$J5AlQ!$ItM!%\?1Ao!%\?-!$J7/yO9SAvQ@o!$J77!s@$O4SAwO!$J7:zQAuQ!%Wo4;iO2QAsO5!$JP,Aw!$JPG<ZQ><QAvO1SAx!$JP>AxO!$JP'Ay!#LP%!%GF'gf1O2SAzO3!$A-;cQ<ZQAv!%%e54!-B_%4!-BA$SA{!$1C-OQ9T!tu$E!tu&!$;4$>GQ<Z!s[%>H!s@&}O!$K%H=4Q!uc0!uF5!16:5!uC0d!sj$!uC8!19j%4!19j4!u@$=4Q!u8,=4!sP%!u0:Q!%F9?g!t7&e!t73!$Gc$e!$;Q:1!#QV&!${t4JO2SA!0i0:A!0i0G4eO1Q2?fJ!%1v;!$5a%!%PD7i!w>5!x91SB0f!%PA3h!#Ka%=c!#K0$=d!#J^$B1!xVCj!zv$B!xY?fQB1!xY:h!$Ww,O5SB3!x\4B1!x\-B1!sS%!x\4!uC&>;QAx!$NH,!t}+>XQ>A!tq>g!sa$!tq,!$TR,!$NS';!tW-!$TJ&!tW2Q@6!%J+-k!#OWPM!#OW<h!#Hz'h!#Hz'h!#Hz'h!#OW'QAx!$Nq,!uu,bQ>T!uu>jQ>S!uu0!$Rp+!$N|'S!uu/!$Rp%!uu3!tE3fQ>Y!tE>kQ>W!tE0!$Ri+!$O/'W!tE/!$Ri%!tE0Q@7!$N/$!tE,oQ!%Ns2Q!$Qb3!tE/!$Qb+!$N:'d!tE/!s\&!tE1!$QH3!sx/!$QH+!$N:'h!sx/!$QH%!sx-Q@8!$M=-1!%%[%3!yYQU!%%[<0!yY'!s0$!yY$!s0%{!s0&!yY+!u>-!$QL+!$N['q!u>/!$QL%!u>/!s`&!$Q4+=!$MQ%!sH'SB4!$NS2!sS/!t5&s!$NS&!$Qa,!%8q'!t:1!#3V+5!1,j%5!1,j1!$N|&!1,c&!$N|-B4Q@;Q!$Ml-1!%7a&!$QR,!%7G%!/_R&!u5$J!$N;2!$S3,?!$S32!$N;4!$QA,!$N;&7!#9hU\O2SB5O1SB6!#9k7B!/mb&SB7!#9n?5!-'H$f\!%$K1B8!#9qH5!-'CA!$P8-!vx/!ur&!/cM1@!ur5!%6K4[O2SB!/T81!%6;'B!/T86!%6'4!/c3$f[!#<\3?I!ui/SB:Q!%5Z7!/c-5SB;O2SB<!$R/1B<Q!%5U$8!%5U'3!%5U%Q;AQB:QB;Q@5Q@?Q9fQ!$Q`1!xL1?WQ!x<1?^Q!wn$!$QM4!wC$!$QG~!$QG~!$QG^!,/-=7_O3SB=!,,&VB!,Fe%!,'V'!,',2!#\d$]!$QGL^2Q!v-%^!$QG'XO!$QG3X!#?:%Z!#8_P<!#?:<!0U&'!s0$!#?:$W!#?:'W!#gk+B>O3SB?!$QGl!$Q+-dO4SB@!$Q+,BAO3SBBO3SBCO3SBDO3SBEO3SBFO3SBGO3SBH!$Pu+X!$Pu;=!$Pub>!#WD/Np+04Tp+04U!$PuRYQ!$Pu1[!x3Q=!x3=X!x3+X!x3+X!x3+X!x3-IQ8JO2!&R'$!$Po>BI!$Po>XQB>!$Po/B?Q8VQB!$9Y&!$Po&!vZ04!#px3Q!t8$>!$Po$BJ!s4'UO2SBK!t?6V!t?1YQBF!t?'!$Po8NO!$Po9!t;,!$Po'BL!$1f1!tB%Y!tB1ZQBE!tB'!$Po%!u[,fr!u]%4SBM!tF:KQ!t6:Z!t61\QBD!t6'qQ9rQ!sx>!u@&!$Po4!t$%\!t$1`QBC!$Po8<O2SBN!$I>,BO!$PoA!|&7!{}1Q5fQBO!$Pl$BPQ99!s4%!s{&!$Pl7!vn2!}%0!$Pl=BP!$Pl7B>!$Pl'B>!$&'$!vC7`!vC1cQBB!$@k+!+}'-W!#66-Sf<!vM/QQBOp+02Z!uU'!$Pi3>!uB-4SBR!uE/SBSp+04QQBQQBSO!$Pi2!v5,O2SBT!v#0;!#3~F!xY/=O2SB!&9L+2!$A<J!#3oC!$Pf%=!$PfW!#5x,BI!~f&V!tsL!s\&b!#4dAc!xX1eQB!$bh&B!&\o$!tn=Z!$PcOY!vJ+Y!vJ+Y!vJ+Y!#yo$>!$Pc@!z8:f<QBN!z$/!$Pc$!yf3W!yf$f<QBWO!$Pc0!yVTBU!y9of=!$Pc5BN!$Pc'BN!$PcB!yA'BV!$PcIBI!$Pc>!y1%e!y10!#?v+!vY&1!$G[9U!$G[ZX!$G[EY!$G[sY!2<f%7U!$GK+!s:%2!s70Q1Sf>!$Rk-f2f;f<!$Ge:!#E$LQ2fQBQO6!sYQf<!$H<3!#7z%b!#8,+d!#8,8B@!$HD+B?!$HD6!$GF+!sW$!$H>'BHO3O4SBXeQBX!$H>2YQBI!$H>'B@Q;<O3SBY!$H>0YQBIQBYO4SBZeQB!$-#$GQ!$C<'\!$H>$B[!$H>=\!$H>$B\!$H>$B]!sG6mO2SB^!$H>2B_!sQ6pO2SB`!$H>$Ba!sG6uO2SBb!$H>$Bc!sG6|O2SBd!$H>$Be!sG562O2SBf!$H>$Bg!sG66O2SBh!$H>$Bi!sG69O2SBj!$H>$Bk!sG6<O2SBl!$H>$Bm!sG6@O2SBn!$H>$Bo!sG6DO2SBp!$H>$Bq!sG6HO2SBr!$H>$B!$LS3\!$H>$BtQ1Of>!w5%u!$/0$BvO2SBwO2SBxO2SByO2SBzO2SB{O2SB!v]$}O2SB~O2SC0O2SC1O2SC2O2!$H3$B]QC2!$H3$B_QC1!$H3$BaQC0!$H3$BcQB~!$H3$BeQB}!$H3$BgQB|!$H3$BiQB{!$H3$BkQBz!$H3$BmQBy!$H3$BoQBx!$H3$BqQBwfB!s1$sQBvfA!s1$u!$H>%V!$H>KB!'c1&!#LP$\!#LPP>!#LP<!#<;C!#LP&C3!$H85B\!te&C3!$H85!|D$!sD'!$H83B`!sD-!$H83Bb!sD,!$H84Bd!sb-!$H83Bf!sD-!$H83Bh!sD-!$H83Bj!tF-!$H83Bl!sb-!$H83Bn!sD-!$H83Bp!sD-!$H83Br!sD-!$H83Bt!td-!$H8IC4eQC4eQ;wQC3!yK%;zO3SC5eQC5Q!$H8@?O2SC6Q1Rf?!$H8$C7O2SC8!$H8$C!s8$:!$H8F!$CL9!$H83UO!$H88C:Q!$H8D!$IE9!$H84!$IF87QC9Q!$H8G7O!$H8L7!t:7!v`$!s/$6QC!#Xj&!$H8&Ap+04XO!$H8KAfCp+04W!$H8bQO!$H8WC!sb%!$H8T]!#4lP?!#4l<!1+o'!s0$!#4l$Z!#4l'Z!#4l,;!$H8$C<!$=;$C<!$Gg9C;!$H8$C=!sO&=!sO>LO2SC>!sO&>!$H89C;!$H8$C?!sO&?!$H89C;!$H8$C@!sO&@!$H87CAeQCAeQ<aQC;!$H8$CBeQCBQ!$H8:!$t=G0O6SC!/}d%CC!$H8&CD!$A08!t&O!$H8,CE!t/&E!$F&&CF!t/%SCG!t2_!$H8$CH!t,&H!t,+I!t,'J!t,^!$H8%CK!t,&K!t,+L!t,'M!#@-$C!x/$OO!$H80\!$Fs%CD!$GB,CGQCOQ!$H8-!sM+F!sM/JQCNQ!$H8-!sM+I!sM/!#M`&!$H8'!sM+L!$H8G@Q!$H8&CP!u]&P!$H8B@Q!$H8/CQ!s_&Q!$G\B@Q!$H8&CR!sZ&R!sZF!$H8%CS!sZ&S!$H8;CTeQCTeQ=3Q@C!$H8$CUeQCUQ!$H8-]Q@Q!$H8$CVQ!$H8-!s?$!$H8:!#tw%3SCW!$H=$CXO4SCY!$H=IWO!$H=HWO!$H=;@!1YH%1SQ@R!$H=3@Q!$H=;!ug%!$H=%!s1%!$B83CVe!yg$YQ!$H=-@b!tA%@k!$H=6!#m7+fwp+04Z!$H=~!$H=_k!$H=y:u!$H5[C!#<{/Sp+!%Aa4!xj/d!wO&l!xb2CW!$H55CX!$H5-!{=%L!sB-SCZ!x{+CZ!x{6Y!$H54!sl$!$H51CX!$H5&C[O4SC\eQC\!$H55yQ2!$H5K!$H#&SC]!$D<%C[p+04`QAIQ7xQAJ!$G}/^!$G}~!$G}Hd!s/'!%k4'1Q87O1Q!'/]B!$H@@CW!$H@;xO9SC^QBY!$H@7!s@$O4SC_O!$H@:yQC]!$H@5AIO2QC[!$H@/C_!$H@GASQ><QC^O1SC`!$H@>C!z}$!$H@$Ca!#LX%!$@H'c!$ExA_QASQC^!$@E6!/o2%4!/o24OQ9T!to$E!to&bO!$4s%A!}-$_Q>H!s@&cO!$H:H7}Q!u]0!u@5d!u@B`!sj$!u@8!2av%4`!u@97}Q!u8,7}!sP%!u0:Q!%UkA!$G{$a!$59:!%U8;!$F+-;k!v&Cf!v&Bb!sj$!v&8d!$SE,!v&6;k!v&-!+<D$b!v&5!tw&<ZQC`!$E`,!tw+>XQ!$OKD!tn-!$O1,!$E`&<Z!tW-!$O%&!tW2QB0!$E`$<|QC`!$DB,!tW,bQ!$I+D!tW-!$Hj,!$DB&B1!tW-!$Hj&!tW3!tE3f!$HXE!tE-!$HX,!$DB';!tE-!$HX&!tE0!$HV$!tE0oQ!&vH2Q!$G$3!tE/!$G$+!$DB'S!tE/!$G$%!tE1!$F[3!sx/!$4>+!$DB'W!sx/!$F[%!sx-!$FY$!sx+mQ>a!sx0!$F6+!$B|'d!sx/!s\$n!sx0!s`&!$Ev+!$B|%!&gd%O3SCd!$B|2!sS/!t5&h!$B|-!$FK%!$B|D2!$B|%0!|o1!$B|&!s=%O!$B|/Cd!$B|<!$Es+!$B|%!1&9&!u5$!$B|4!%r=+?!%r=2!$B|5t!#4i2!$F?'!#4i31!#_+&!$B|4XO2SCeO1SCfO!#_U,!$B|'Ce!$B|&Cg!sG0!$B|3!/O+$fX!$B|1Ch!$B|I7!$B|M!vx-!ur&!1-41!$B|GWO2SCi!#bF0!$B|'Ci!$B|G2!ul%W!$B|BCj!$B|8!1,m5SCkO2SCl!$B|1Cl!$B|%4f@Q!4v~>!4vh%SCm!{^$!$CH,CjQCk!$CH;!xp1?WQ!x`1?^Q!x:$!$CH;!&FP'Q?af1QCm!&FK-!sJ$!&FE%!#T2&!sd$!$Co~!$Co~!$CoM!-Tm=7RO3SCn!-Q}VCn!$Co%!-PQ&!-P$2!#XC$^!$CoJ!$1?$!-Xd-!s0,f!-|n,SQ2?!-`3-SCo!sO9!$c`>U!#@Y%!4VE4!v>0g03b<SCpQ5>!#\7%RO1!$#Y/RO1QCoO3SCqQCoO4O3SCr!vm;!4WC>Cr!-FNC8O2SCs!~p1!#6#+!3z9<7J!s<$!$dLF!4VuCe!v|GT!v|&R!uf$SCt!z?=!vz/Q!vz2!3D0-4!3D0/SCuO3QCu!w6%v!w6;R!w6?v!w6D7O2SC!3b^:C!3b^<Cq!w60SCx!w9?V!#7$6y!w<2!w66!vt1}!vB&!umC!/E>$!vx$1O3Q!ti+!t@4i2_2E!#^>$_i2`2E!#6k$`i2a2E!&RE$ai2b2E!#4K$bi2c3Ew!&R{$ci2d3str!s3$di2e3C9!}M%ei2f3Ww!&S;$fi2g3P!#[-%gi2h3P26!s3$h!#6/'0!#6/8i2i3P25!s3$i!#6\Bi2j3P2!,HP$j!sSEk3P2!#AY$k!#786!sS1l3P2!vS%l!sSEm3P2!%|J$m!tUEn3P2!s3%n!sSEo3P19!s3$o!sSEp3P1!#_=$p!sSEq2P!t#%q!uVEr2P!v&%r!sREs2P!tR%s!sR?!&+f$t2U!#;1$ti2u3UP!#;D$ui2v3UH!,/]$vi2w2U!#9G$wi2x4UPV!zp%xi2y4UHD!s4%yi2z2U!#>3$zi2{4UPB!{4%{i2|4UST!$Go$|i2}4UST!sB%}i2~3US!s3%~i303US!sN$30i313MZm!s3$1i321T!s1$2i333MH!s>%3!s9'43MP!s9%4!s9'53MW!s9%5!s9'63_H!w:$36i373HGR!s3$7i383_H!vT$38!w$D393_H!|j$39!sSE:3_H!}2$3:!sSE;3_H!}2$3;!sSC!sF+!~#;3<3_H!}R$3<!sSE=3_H!}R$3!t$F>3_H!zN$3>!sSE?3_H!}R$3?!uwE@3_H!s3$3@!sSC!s+$M!{JD3A3Hfl!xp$Ai3B4RODP!s4$Bi3C4RODS!s4$C!s:%!s2%i3D3HIN!tV$Di3E4HOUT!s4$E!ufEF5Hstrm!sU$F!uhEG3HPB!sS$G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2HS!sR$K!sREL3Hsp!sS$L!sS=i3M2RF!wB$Mi3N2Ch!s2$Ni3O2Cp!s2$Oi3P2Cw!s2$Pi3Q3Hol!s}$Qi3R3Hao!s3$R!weES4Eout!sT$S!sTET3Ein!sS$T!ubEU2Lh!sR$U!sREV2L!v5%V!sREW2Lw!sR$W!{TEX4HGO!#6$$Xi3Y3HR!s3%Yi3Z2HC!sm$Z!s+$=i3[2MF!s2$[!|{G!~K-!sL?!~DF\3HR!tY%\!sSC!wiC!sl$@!sLG!#32,!x]<]2Zs!sx$]!tFHN!v/HO!sLHP!xJC!v{%i3^2MP!s2$^!w/E_2M!}`%_!tRH!#6rCi3`3Hpb!sS$`!syG!#7G@!sy%a3Har!sy$a!sSEb3Hsc!sS$b!sS'1!{s<c4El!-Lx$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#;}$fi3g3HR!|j%g!t/Eh2H!#8E$!#Ha?!u>%i3Hw!w;%ii3j5Hs25!#@;$ji3k3Hs!#<M$ki3l3Q1!s3%li3m3HRG!s3$mi3n3HDI!s3$ni3o1X!s1$oi3p1!#:H$pi3q2m!sb%qi3r4reg!uv%ro").
Qed.

End Walk.
End FXG.
