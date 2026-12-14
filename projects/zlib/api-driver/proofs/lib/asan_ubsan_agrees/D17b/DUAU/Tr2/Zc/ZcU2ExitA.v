(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2ExitA.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2ExitA.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): 5 closed-numeral Ei asserts deleted;       the first u2E_C walk by             's form (10 + 8 goals; my copy picks the 1st of 5 calls); comments: the source's absolute addresses of the zlib 1.4 ASan listing (      ) written as <function>+<offset> of that listing.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   QUALIFIER (the lead's short-qualifier rule,       ): the Ltac StepTac.vm_eval is written as OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.
   StepTac.vm_eval (AS.StepTac is a homonym in the closure). No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (12 patches). RE-WALKED on the both image: the both exit re-reads sourceLen's shadow address from the frame word FA + 16 (the template holds it in x21 and parks destLen's cell at FA + 16), keeps destLen's cell in x19 and left in x21 (the template: left in x19), and puts err in x22 (the template: x21): u2_exit's three register premises, its FA + 16 cell premise, its err conjunct and its kept list name those; u2_rc14 names x22. Pcs + 0x40c / + 0x458. *)
(* reloc14 6aa28de7cd35c070744546f6f50d309c *)
(* unit-d            (ZC on ASan, W5): uncompress2's exit and result on the dsl ASan image (S = s7, FA = s1, len = s2,
   left = s11, the output pointer s4, sourceLen's shadow in s6, destLen in s3 with its shadow in s5):
   - u2_exit_dst (+0x428, s4 <> buf): *sourceLen -= len + avail_in, *destLen = total_out, s2 = err, inflateEnd(S);
   - u2_exit_buf (+0x428, s4 = buf): *sourceLen -= len + avail_in, left := 1 when total_out <> 0 and
     err = Z_BUF_ERROR, s2 = err, inflateEnd(S);
   - u2_rc (+0x48c .. +0x214): ZcU2LoopA2.u2_rcZ into a0. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EpiA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2LoopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2LoopA2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcU2ExitA () := KReplay.lz_vm "#$FBC99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C8!wJZ8PropExec4getrK!wCD1!wC>Z!vv/!tp-4True01C!t'@4BvWf!ya\2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z2le!sB<3add!sC=po!s|=6modulo!v;@1C;!|7[D17b4DUAU3Tr27LayoutA:HIGHMEM_LO!y/83and00!v#>t!yf9or00!tyr8amem_rng!xO_6MemRel4cellC<!tnh3D6A6Segs6a8s6a_segs!xo=divK!~q;3nat!{e4!sE2!{hB;bv_unsignedC!x?8notK!#4BB2!#75f3rngK!#3s:1!#5n;:comparison!#7L-!sL>2!w4<7div_mo!}F>mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!uN4!ut%!#43<>pow!u1$nonnegI!#6P<!~:=:pow!sf&!wM<4list02I4!sj&9micr!uI$:ZM!s1';!t#%!y]$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#:9A!t_L2!u\N2!s{K5!sOK7!tLN1!xJB!}_=!sF%!x>76VarMap1t!vO8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F7!sJF4K!uHL1!{Q>5PExpr!sI8!st13Op2!y9?!us$!t8F2!sIE3!sIE5!v@F5!uJI3!sMI5!tcE!w}G6!sJF3!z@<8B!sJ&!sH6!~5-CZ!sT$Checker_sou!zu?bool!#<N=!sF%1!t@A=!t@0!sR6!}e&4f!|P5!#9z$5False!#K[-!#NL50!#A%@5bv_eq!#@{76eq_!tI;2ex00I!#@ve7mstepsF!#MWgmkst!#Ent7s6a_rom!t$j2Zc:ZcU2LoopA29pcz_u2ier!#Hg^9!#N8$Tac6reg_in!zYB!#C{<3sub!#JAe9!s7$_out!|S=prod!|S?!sF$!#6=,5Lists7ListDef6Forall02I!t|_!vV%8sidecond00C!stgc_denot!x@i3mkEC!vC;3app!yOjNoVals!ssi2F0!usjF0'K!xOo5K!#X/h4e!#=0$!sto3!stp:!stp1!wLp1K!#`E?5Instr;branch_!sX$2!tNp3!stf6region01!#6,e<cell_read_at!#<{78!#<{$_r!#^?<of_na!#RU<9mod_small!#?R5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;$;3nat!#@ff3rdn!#enjed!#]VC1!#jr:?!s<26BvBase=bytes_le_to_Z!#Ym<add_0_!#Fh69SatDivModCZ_mod!#Y/%!s,&!sWCdiv!sW1!#>qB1!#={e9scs!#=|n=!tj%_o!},$!#a073and!u2a!t=,7pins_okI!#8rn0!zckvv!u\i8vb_go!#@dk8f!sup7rg!su$I!#:&l!#F=f7flat_ok!#EJ<snd!t6f6sok!t5@fst!#48J>Riscv!sE+8store_ok!#;s<to_na!}rj>symex_!tC'!#S72Peano2l!#gT54Znat5Nat2Z6inj_le!#9gA7!#=1%!{6j!z?&!{6]!#Tw,6acc_in!sqg<rng_acc_litZ!ua_7!ua%F7accs_ok!srg8run_accs!#Uew5u2E_C!xMi4RVal!sqi;entry_state!}g<6length!w'g<!|`$F!#_m$!#Hze9sym!u4%!#L7`!#;934!#7cfs!v|$00K!srm1I!vSp!#9Nf3run!#:=freg!~&c!vK+_reg!#=djchanged!stjsr_pins!u\f5sr_i!#=Gginv!w?i4s_pc!snf9mem!#HSd!vF+_log!#Nl[7CatExec6wbytes!#MZRZ_to_le_!sc$!$+#9x01!#Ur;tra!yDh6sr_ge!vna!#Wz$@cell_write_other!#;wl6ZcKitA:zc_!t3%s!w}dD!#:[$_!wN0!u|f:in_frang!sth=!ys%_inside!uk]StoreOk<!su&grow!#@^x:!#oE$exit!t-x8pcz_iend".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(*               speed (copied verbatim from my ASan ZcC2EpiA for                   ; statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sxF_sok_one := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_acc_pre := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.

Local Tactic Notation "regs_out" ident(H) int_or_var(k) :=
  do k (split; [lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ =>
                   let A := fresh "A" in symex_reg H (r : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u
                         | f_equal; repeat match goal with
                                           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                                           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
                                           end; lia
                         | apply bv_eq; vm_compute; reflexivity
                         | match goal with |- ?G => idtac "REG-U2EXIT" r G end; fail ]
                 end|]).
Local Ltac keep_out H := first [exact H | intros q Hq; apply H; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
(* left == -avail_out (mod 2^64) from left + avail_out = 0 (mod 2^64) *)
Local Ltac rc_lf_close :=
  match goal with
  | E : (?l + ?a) mod 2 ^ 64 = 0 |- ?l = (0 - ?a) mod 2 ^ 64 =>
      let DM := fresh "DM" in let Q := fresh "Q" in
      pose proof (Z.div_mod (l + a) (2 ^ 64) ltac:(lia)) as DM; rewrite E, Z.add_0_r in DM;
      assert (Q : (l + a) / 2 ^ 64 = 0 \/ (l + a) / 2 ^ 64 = 1) by (Z.div_mod_to_equations; lia);
      destruct Q as [Q|Q]; rewrite Q in DM;
      [ assert (l = 0 /\ a = 0) as [-> ->] by lia; reflexivity
      | apply Z.mod_unique_pos with (q := -1); lia ]
  end.
Local Ltac rc_lf_neq :=
  match goal with
  | E : (?l + ?a) mod 2 ^ 64 <> 0 |- ?l <> (0 - ?a) mod 2 ^ 64 =>
      let H := fresh "H" in
      intros H; apply E; rewrite H, Zplus_mod_idemp_l, Z.sub_0_l, Z.add_opp_diag_l; reflexivity
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* zlib 1.4 (      ,           ): RE-CUT for uncompress2_z's exit (uncompress2_z+0x3fc = +0x3fc) and rc (uncompress2_z+0x448 = +0x448).
   1.4 has ONE exit (no one-byte buffer): sourceLen's shadow byte, s5 = err, len += avail_in, *sourceLen -= len,
   destLen's shadow byte through the address parked at FA + 8, *destLen -= left + avail_out through the cell parked
   at FA + 16, inflateEnd(S). Registers: s5 (x21) = sourceLen's shadow address, then err; s4 (x20) = sourceLen's
   cell; s11 (x27) = len; s3 (x19) = left; s7 = the stream; s1 = FA. The rc after inflateEnd is 1.4's:
   Z_NEED_DICT -> Z_DATA_ERROR, Z_STREAM_END -> Z_OK, Z_BUF_ERROR with len = 0 -> Z_DATA_ERROR, else err ([u2_rcZ14];
   the 1.3.1 rule tested left + avail_out). The 1.3.1 lemmas u2_exit_dst / u2_exit_buf / u2_rc stay below as
   commented-out text. *)
Definition u2_rcZ14 (ev ln : Z) : Z :=
  if ev =? 2 then 2 ^ 64 - 3
  else if ev =? 1 then 0
  else if (ev =? 2 ^ 64 - 5) && (ln =? 0) then 2 ^ 64 - 3
  else ev.

Lemma u2_exit : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word)
                       (S FA sl dlc lf ev ln ai sl0 ao dl0 : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ln -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ev ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
  dlc mod 8 = 0 -> 0 <= lf < 2 ^ 64 -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 -> 0 <= ao < 2 ^ 32 -> 0 <= dl0 < 2 ^ 64 -> ln + ai < 2 ^ 64 ->
  (sl + 8 <= dlc \/ dlc + 8 <= sl) -> (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng sl 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 8) 4 ai -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M sl 8 sl0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 32) 4 ao -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 16) 8 (sl / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M dlc 8 dl0 ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S + 8) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S + 32) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (FA + 8) 16 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG sl 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG dlc 8 ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2exit) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_iend) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2ier /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ev /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ln + ai)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 22; 27]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' sl 8 (sl0 - (ln + ai)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' dlc 8 (dl0 - (lf + ao))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sl, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcU2ExitA ()) [] "#-p0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001>S1!s-$aS11g002?S12Q!s%1g002dS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003IS1;Q10Q11Q!sP%<O1S1=O1S1>pB1000S1?g003kQ!tC$4WS1@!t:$!t2&AO1S1BQ1:O2S1Cg005<S1DQ!s%@g005ZS1EQ!tR$64S1Ff;g007;S1GQ1Bg007^S1HQ1@!s%$!u>$I!t>%Jg008<S1Kg008XS1LQ1BQ1JO2dO3O2g009;S1Mf7O1O3Q!t1$Q1Ff<Q!t#$Q!sz,!u-$NO1S1OO1S1PQ1KQ!ss&P!ss&Q1Mf;!sn1=!sn-IO1S1Q!s^-Q!s^=>!s^-!wq%!tN$RO1S1SO1S1T!sn-T!sn=?!u>42!s+$!wS&UO1!s/%V!su-V!su$S1W!sx%8!sx1@!sx1!t`$XO1S1Y!si-Y!t`=A!sf-!sc$Z!s^-Z!tI&[!sa-g00:ES1\!v&-!s%A!u^/!s2+2Q1UO1S1]O1S1^!um%!s$CS1_fAO2Q1\g00:aS1`fB!tT4@!vn/a!sc/b!yu$;>S1c!s\'!sM&d!v\'!ya$eO1S1fO2S1gO2!vG$Dg00;[S1hfC!sP$!|w$i!su$<;S1jO3!tb%<YfC!tn$Q1`fD!sQ$!}j$kO2Q!ss%\Q1_fD!sJ+EQ1i!sB+E!|k$hfF!s;&!s}%Q1_fF!sW+G!sW7H!sW,g00>3S1l!sU$jfHO2S1mg00>NS1nfHQ1cQ!ud&8O1S1oO2S1pO2O2S1qQ!s%&lQ1mQ!sT/kO2S1r!sL%s!sI$!s+%nQ1`fMfLO2Q1p!v+$>jS1t!ty&R!td$fQ!u2+Q!s7%RO2O2Q!sM+S!u3&`fU!s0$S1u!sX+U!wn'^O1S1vO1S1wO2fS!sh1T!sh&!s^3!s[$xO2fTO2!tl$?D!t2&g00@\S1yg00AdS1zfZQ1`g00C?S1{fV!vD-!ya,|O2S1}O2!{]L!zP2!s%D!zj$S1~O1!s$SS20!s,%1!uQ$C\S22g00D;S23O1Q1jO5Q1yQ1zf[Q1`fY!vN%2!s%/!u[%24O1S25O1S26fR!s\+\fX!sT16O1S27O1S28O1S29O1S2:!sW-]Q1`f[!yO$Q!sp0^!s?&!tN$:Q1`Q1{fYQ!vv$21O2!sO+_!sB&Z!sB,!tv'!uF/`Q1`f]!wY$!tb$;!s~/\!s~6af\Q2:fUO5Q1:!{Q$\f_g00DZS2<Q19f0O2S2=O2Q1nQ2=Q1`f_!t}$!{d$2>g00EDS2?!}3$>fdf1O1g00E]S2@Q1=O1S2AO3O1!#<i$i201xpB1120Q1:Q2>Q!s`+ef1O1Q!sS/!sN%g00F?S2Bfe!u<&`!ux-1H!zM%3Q2BffQ1`fc!{b&H!#<S$2C!sB%gQ1`f!}p%Q!s:'h!s:&!wB$;!s:%i!s7%!s2$j!t?&d!t?;kfe!sS$g00GGS2Dg00GaS2Eg00HG!vP%1_!|J-~O1S2FO2S2GO2S2HdQ2Hg00HmS2Ifg!t4&?!#4u&}Q1jO3S2JO1S2K!s<%!u&$g00INS2L!sI${fh!s_$O2Q1h!s2+O3!va%g00IkS2M!s?&!t`$j!s1$S2NQ!#5l&Q1hfi!s<&O!xX&O!sp&!sn+JRS2P!sM&!sn$!tn$2S2Q!sn$!s7%hf!t+'R!#4&$2R!sL$!sn-K9S2S!sM&Q2J!ud'{fk!s`&T!un$!sV,_S2U!sC&!sV-hfl!sV&Vfl!sU'Q1{!s=+W!sM&m!u$&DQ2Ifo!sC&XQ!vp+pQ1`Q!vk+p!sG&Y!vn%p!vn2S2ZQ2M!sL+[Q!vd2q!s?&\!vd&\!vd0S2]Q2P!sK+^Q!vZ2r!s?&_!vZ&_!vZ0S2`Q2S!sK+a!v[0s!s<&b!v[-S2cQ2U!sA+d!v\0t!s<&eft!sV,fQ1{!s@+g!sP&u!s6&h!vb&u!|@&!zg+i!zg&iO1S2j!vu&v!vu'iQ1{fv!#39%Q1h!s2+!w{+2M!s:&!z]'iO2S2k!vw0w!s<&l!vw&l!sk&!si'P!sH&!si$i!zX&m!v|'iQ1hfx!si&n!v|&n!v|0Q2S!sH&Q2i!vv,y!s|&!vs+Q2U!s;'!sN,hfz!s9$fz!zH/!s:%S2o!sJ&{!s6&p!vg&}!sm&!vQ'~!vQ0~!vQ-~!vQ6!s:%Q!vF1p+01@!t5&q!vI&q!vI3!sK,Q!vA1p+01A!sd&r!vD&r!vD3!sK,!vG/p+01B!vJ6!s>-!vM-p+01C!t7&s!s3$!vV-!sC/t!sV,D!s9&u!v\%p+01G!v_1p+01H!vb/!s7&!ve'!s5/!vh-!s=,!vk6I!tD&v!vk&v!vk7I!vk;J!sd&w!vk&w!vk7J!vk8K!vk:K!vk8L!s<$!s0$!vh2!s@%S2x!sS,M!s9&yQ1Df5Q2DQ2Eg00LES2z!}6'!v'$eS2{O1S2|!v4+!#>L$}Q1nf0!sN&S2~f=Q!sO$30!sO,8!vO$f8!sL'31fE!sL&2!sL,@!sL%@!sL+3fM!t_%Q!tZ&!#:y$2NeS34O1S35!#H]/!sD$S36fUQ!sE%7!t&,P!t&%P!sL+8g00LfS39Q1dQ1|O2S3:!#3y&dO2S3;!xi'|!tA$!vf%!s+%S3<!sC'!sQ$=g00MNS3>g00MjS3?!sz%f1O3pB0000i212HapB0121S3@Q3=Q3>!si'}O2S3A!t-+!sI$BQ!tg&!#Gt'NO1S3CO1S3DO1S3EO2S3FQ!tt+3E!#60+cQ1d!s7$S3G!yu'!u/'H!tJ&!tr%3E!tr,!tl'I!tl0!sh0!sF$J!ti'fO2S3K!tQ,1f!tQ,g!tF3L!tF01f!tF5M!v41g!tF3N!tF'kO2S3O!tF-k!tF,r!tF3P!tF1k!tF5Q!tF1r!tF3R!tF&2FO2S3S!tF,2F!tF+2!w-4T!tF02F!tF5U!tF02!w-4V!uf'oO2S3W!uf-o!uf,p!tF3X!uf1o!tF5Y!uf1p!tF3Zp-0!~}$!#]p8NNS3[g00NnS3\g00OZS3]g00PFS3^!sI%PoS3_!s1%QX!s-%R9!#GP$2S3`g00RWS3aQ1D!#MN02Q2:O1S3bO1S3cO1S3dO1S3eO1S3!z'$gO3Q!t3$Q!sd%3!}4$h!s:1cO2S3iQ!tP$Q3`!s=&28O2S3jO3S3kO3O3O3g00S@S3lQ!u,'SlS3m!s1%TUQ!#9Y&3n!sh'3O2S3oO3S3p!t@022Q3fO1S3qO2S3r!sB19O2S3s!s:17O2S3tQ!t;$Q!t-,!#Pv%2S3uO3S3vO3S3wO3S3x!t}&U>S3y!#4l$zQ3[Q3\Q!u5'!us'eO2S3{!s:'!uy+iO3S3|!sQ1bO2S3}!s:'sQ3pO3S3~!v;%Q3yO2S40!t54!t&+!st+t!s`%41!s^-2!s^'z!s/3!sA+!t&,!sJ+]!u-4rO3S43!tJ4hQ!x3'!th-!w[5qO1S44O2S45Q!vc%Q!v^&46!uO4g!tK4hO3S47Q!uO08!u4'!s/+6!s/4!sJ6g00UjS49Q3\O!su$!s$?g00VJS4:!sS$g00VjS4;Q1DQ!s+-g00WHS4<Q1Df5O2S4=f8!sF'!s;$8O2f8g00WfS4>Q1DO1O4S4?O4f2!sH&!v7$@O4f1Q!t,4!sI&7O2S4Af6Q!si+f3!s2-8!s2,O4g00XDS4B!s7$g00XbS4Cg00YFS4D!s;'Z1S4Eg00ZPS4FQ4Fg00[0S4GQ4CQ!sL&Q4EQ!sB$Q4Gg00[PS4H!sB:\4S4I!sB;XS4J!vG%]CS4KQ!~-'4Lg00]fS4MQ!s<&jO2S4N!u8$^MS4OO7O6S4PQ2@Q4FO1Q!t29Q!t,'^mS4Q!so$!wO$RQ4Mg00_PS4S!sG%`3S4T!vs$LQ!sP&SO2O3!s3'IO2S4UO3O4Q!tK$8!tH,!v4;`VS4V!td9!t{>Q4Ng00a:S4W!tJ'@Q15O1O2S4X!tM&!shBXg00aaS4Yg00bHS4Z!s<$!vg%dO2S4[Q11!#aO+O3S4\!uO'7!uOB!s=<H!uaV\Q4MQ4N!tJ'6S4]!x@HQ!x0$Q!x'$Q!w~&\!vM'3O2S4^O3S4_Q4X!wyPbkS4`!tE9V!sY:cOS4a!sB7f:O6!u;B!u5%!u+%UO2S4bQ4LO3S4cQ4W!ww&2!xg$d!we,!yjX!xj%!#fty!s%+!sk88!#fg14eO1!s$aS4fO2S4g!vC$b!{yI!vp%!{o%!{d%e!{_%h!vx+O7S4i!{dD`!wDV!tK%!x\/!#qn%2S4j!xa&k!u>I!sk%j!x@'w!#4R$!u~-O7S4l!u<~R!tvOR!uS&m!tq4n!tqD!t,@U!#3?/!sra!tk%!xv'S4o!sua!w_%_O2S4p!vP0S4q!t$a!yW/AO2S4r!t<'kO2S4s!xx&h!v4h!z#2bO2S4t!t0p!v<%j!v<+u!su,!#;}W!su$^!su+v!sVB^Q4Y!~p03DO1!#8|'S4wO7S4xO8O8O8S4y!s/%!s$/g00d3!t0,GO2S4zg00dUf0f2Q2Dg00eGS4{g00egS4|O2S4}Q1EQ!s9$fGf0f2O2Q4|O3dg00g3!w0$jf!tT$S4~i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__p!t>%=!#QG=Q2ig00gRS5!#R`&51!#do%5!#a3'f8O2S52f6!#`x,!#[_'7!#[_$7!#[_&53Q2JQ!su,4!su&7!#m0'f3O2f9O2S55!su,tQ1lf!#TP$`f6!#EA$56!#v\$!#]y&4ff6!#a2$56Q1gO!#v4$57!#}B+7!#`v%`f5!#__&!s?%5Q1wO2f7!sX%8!sX,!#_9$S59f9!sS+9!s:$f8!sf%!u4$;Q!$%f'`f;!t4&gO2S5:!s;$_f<O2S5;!sH,!$&s/!s8$b!s8'5;!v],<!v]%<Q3GO2!#W30!s+b125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0!td%p+01^O2fQf^fPp+01]!s8$p+01_p+01`f_fVf=fdfwfyfzp+0!#gV$Ep+01Fp+01Jp+01Mp+01NOEi2>7__arith!{u$>i2?7__sat31!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&8!s7$Fi2G!s7&9!s7$Gi2H!s7%40!s7$Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K2H!sT%Ki2L2H!t]%Li2M3H1!sK%Mi2N3H1!tU%Ni2O3H2!ts%Oi2P2r!uZ%Pi2Q2q!s2%Qi2R3H3!s~%Ri2S3H2!tr%Si2T3H2!u8%T!sk'U3H2!tG%Ui2V2r!tF%Vi2W2q!s2%Wi2X3H2!v\%Xi2Y3H2!s@%Yi2Z3H1!sx%Z!tr'[3H1!tr%[i2\2r!uv%\i2]2q!s2%]i2^3H1!tE%^i2_3H1!t,%_i2`3H1!uA%`!s+$Mi2a3H1!s`%ai2b2r!uS%bi2c2q!s2%ci2d2H!tW%di2e2H!vQ%ei2f2H!t\%!#6q$Li2g2H!t<%gi2h1r!s1$hi2i1q!s1$ii2j2H!tQ%ji2k2H!ud%ki2l2H!tV%l!s+$Ki2m1H!s1$m!#np,{!$#'%S5!}Z%Q5!}['Q2I!#}Q&!#{?'j!#{?/!#k1+R!#sn0!#}@&!#{/0!#}C%5!$+G%5=!se&!s^'P!#}H'!#{%,2V!#3c$2V!#vy3!#}L$!#zq/!#}O$S5>!#v|1m!sQ3hfn!s9$fn!#ob,!s:&!sG&o!s3+2XQ2ZQ2[Q2]Q2^Q2`Q2aQ2cQ2dQ2fQ!#{;$!#{1'!#z5%!#wH'w!#wH/w!#p8'l!vQ1!#z%%!#sT-2nO2S5?Q1nQ2n!s^&!vJ,!#yo&!#zO0!#y]$S5@!#98%@!vT4!#z#22o!vJ2z!sG3pf{!vC/!#z1$!vC&|!s3+2I!#yU'!#vZ,@!#vZ2!#qm&Q2q!#vP3@!uz6r!yC%2r!uw3p!#yJ,!#vC3!#y5$S5!$@7$Q5A!#vC6!#yZ22t!#v94C!sJ3up+01DO!#v/0!#[{%5B!v4%p+01!$?;$S5C!v:%p!#y#'S5D!v@0I!v@3I!v@+v!$+s,5E!vC&!#yT%5F!vF1w!vF&w!vF0S5G!vI&!#yM%5H!vL6!#xn$S5I!vL&I!vL0S5J!vO&!sN'K!v--x!vR-S5L!vU&!#y8%5M!sP-yp+01M!sR,N!uf&!#yQ%5O!v[,N!s9&P!s_$|Q2~Q30Q31Q32Q33Q35Q36Q37Q38Q3:Q3<Q3@Q3BQ3FQ3HQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3WQ3XQ3YQ!#o4?!#g&;47!s8'i!#iS$5Q!#g&'!#h{2!#hm8!#gk'tO3S5R!#fW$S5S!#h~545!t;-!s/%j!#iA04O2S5TQ3v!#gJ+!#i?&5U!t^&!s/+!uD?!su%:O2S5VQ!#lY05W!so'W!uX,!t~BjQ3w!t]2X!sl'X!t]F!#n;&5T!w+$!sq-!sc4!#pd'!vw+{O3Q!w]-S5Y!w`3!sR+45!#s>+!#lU'{Q!w]'!#mZ>44O1S5ZO2!s],!us,v!wT4[!uu'!s/+Y!s/4!sJ7!#m0IQ!#m'%!#kw;6O2!#k\-f2!sJ1A!sC04!#l,-!#lt2!s@%f3Q4?!#lX$=O4O4Q!#lN%!#f?R!#jkHQ4b!#eQ3!#jQ'X!#jQ-aO2S5\!#eVL!#UM^!#_<'IO1S5]O2S5^!#]?G5!#U]$!#iud]!v\V_Q5^!v>O!#b|D!#a0D!#__D!#^>D!#]^`5\!#`Kmp!#g'0!sr+!#ZN5O8Q4zQ4~pB21!#K\%!#I0$!#XV$!#XN$!#XF$!#X>$!#X6$9!#XX$!#XP$!#XH$!#X@D!#X/'4Q1`Q52f5!#BM,53Q!#WX'6Q!#WG,57Q!#V5'59f:!#U/':Q1!#V'+5:Q5;!se&<!#V1$!#Uj'<!#Uj3<!#Uj,!#VC$=O!$75,!#J+$f=!#Uqt!#Uwg_O2fJf^p+01^fIp!#Ur'p+01af_fOf=fdfxfzf{p!#Um&Gp+01Hp!#Uw&Kp+01Np+01OOF!x^$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!s\%G!s+$!#O%$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!sJ-U!s+$V!s+$W!s+$X!s+$Y!s+$Z!sz-[!s+$\!s+$]!s+$^!s+$_!s+$!#Rc%!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#R>%!s+$g!s+$!#Y'$i!s+$j!s+$k!s+$!#Qt%!s+$!#Qo0!$PM%5_!#Fy$5_!yY&g00goS5`Q10f0O1Q10f1O1!sa$EQ10f2O1f1f0!$eV%DQ2<f3f2O2!s/%1O2O3S5a!{x&!sI+2f1!sI%2f0O2!sc&0f3O1!sA$!#FU'bQ5a!sB&4O1!t$$!sB&g00hMf2!tJ%f0n20010!s#$12!s-%0i2n2b!#d`$ni2o2b!#cb$oi2p1n!s1$pS5cQ!uR45b!zx$n!s+$o!s+$pS5df0Q19Q1G!s+$H!#vV0!#ve4!s>2O!#uL35!#v73S5fQ1KO3S5gQ1MQ5fO1S5hQ2!#41$fO!$dN&2<Q19Q5g!v`$!s1$hO2O3dO!#X&$mS5!#JE$:!t{&!s}$Q1L!s2%O2dO3Q5hO3S5jg00i1S5kQ1:Q5g!$oc$iMS5lQ1CQ1CQ5lQ1?!s%$lg00igS5mQ1zfsg00k5S5np,2fxfqf2frg00l<S5oO5Q!s>'1Q1M!vI-@!vC7!sA5X!v63!vF5pO1S5qf0Q5oO5O4!zL':Q1Ff1!$ll,3O1!vp&rO2Q1Mg00mVS5sO1O3S5t!s^9Z!sY&uO2S5vQ1Mfp!$mv$!t393CO1S5w!s[&xO2S5yQ1Mfk!s[=V!sS&zO2S5{!vC$`fjfiO2S5|!s]+0Q1BO1S5!#mz+o5S5~f0Q3[Q5}Q5r!s/'u!s/&!uo,NO1S60!t5$!sB4]O1S61!sB/5x!s/'zQ49Q5}O1S62!#G-/2g010BS63O3S64!uJ,!~A$S65Q1Ffs!~M%!#8{,i!u?$yQ1zf0fnQ2:g010bS66fhQ5|!$cK$!sG,mQ2:Q66!$a=$lf!#ks$5!z9$11?S67Q3[g012LS68!#=/$O2S69g012lS6:!s9%fnQ1iO4S6;Q3[Q69Q!s?+m!s?$Q49Q69O1S6<O3O3fr!#4j$:!$cN+s!~j$!$cN$!s<,2!$cd,S6=!u[-0!tv$!s$0i2q2M'pB012qO2i2r2R!s4%rO2i2s1b!s3$sQ5cQ!#3^05p!y1%6>Q5q!~X'p!~X26>!~X,q!~X16?!~X1p!~X-p!~X&qO3S6@Q!~S%6>!~Y$!~N6Q!~I%t!~++rQ5gfsQ!~@1f2!}<0!|b/!|J%q!{m1!|&%l!s;2!{j'kfjO2S6A!sE'5}Q!z'+!yz%t!yzAo!yY&iQ6A!yu3n!sB&gQ1`fmfh!yu+Q!yp$!yB0o!yB%!s<&;Q!yC&s!yC4t!yC/!y,C!y#'!xy'!xt%g013LS6Bg013mS6Cg015;S6DQ1zfpg016GS6Efog017QS6FQ1DQ3[!{P%!s-%m!s-&l!s-&k!s-&j!s-&i!s-&h!s-&g!s-&f!s-&e!s-&dQ49Q1D!#Rr:g017nS6G!s0$9;S6Hg01:DS6IO4S6JO3S6Kg01;NS6Lg01<\S6M!$JK3!s%F5ZO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6!sg$[O1S6\O1S6]O1S6^O1S6_Q2;!#44$=jS6`g01?8S6aQ!tw%!sJ%bO1S6c!$V]$6dg01@FS6eQ21O1S6fO2S6gO4S6!vk$6CQ6LQ6dQ21!u3$!xs$eQ1jO1O4S6!w?$!x?$ATQ63g01Bb!sF'!sN/j!sr-MQ!t~%kQ1iQ26Q!vb5!tp%lO1S6mO1S6nO1S6oO1S6pO1S6qO4S6r!sx-cQ1j!{a$!u[%!sK$sO1S6tO4S6u!sP-kQ1k!tB,!sK%vO1S6wO4S6x!uD+CTS6yg01DbS6zQ6_Q1iQ1xO3S6{Q6z!t@&1iO3S6!vd$}!t2-!sS$2:Q6`Q!w?%!u@%~!w7%70Q!w&$71O4S72!s^'yQ6zQ70Q21!$za%!$xm%73O3S74Q!t5$75!t5,!sR%!wY576!sJ'j!t&06~!u%+77!su&8!u+-~!vb1vO1S79O1S7:O4S7;Q49Q6CO1O3S7<O3S7=O3S7>O3S7?O3S7@O3S7AO3S7BO3S7CO3S7DO3S7EO3S7FO3S7Gg01EnS7H!~U$Q1`fmQ!$xK,2W!$>9$7IQ7If?g01G>S7JQ1DQ7IQ1D!#8o%1`Q5>!sP$f0O3i2t1zpB01!$e]$!#^0%!#]h+<Q1Df!s|$K!#\T+!$2eE^Q4dO3S7LQ4MQ7L!#Z8'!#T=>S7M!tu/f0!uF&NQ7NO3!#Pi$S7Of0Q5>O!#vi$>Q1h!uT$cQ1d!#lD$g01G\S7P!$Vt$7QO2S7RO2S7SO2g01H<S7TQ7IQ7Sg01H_S7UQ!#LS'7IO2S7VQ1n!sH%O2S7W!#SC$!s<+!t9-!#jT$7XO2S7YO2S7Z!t1$IJS7[Q7VQ7W!s+$Zg01J3S7\!s4$VQ2Dp-0Q7VO2O3g01JYS7]!#9K$Q1nQ1Df!$Zs$0!s4%Q1Dg01K>S7^Q1nf1f0O2O1i2u1y!sM$u!sS%S7_!u&$I!#>Q%7IO2Q7SQ7Yg01K\S7`Q!#W[41c!t=0!s19c!sS&2!tY&LBS7a!tg+LeS7bQ1c!tg&4O2i2v1m!sc$v!#MX%7!${d$d!ti&1dO2S7dQ7RQ7XQ!tg82L!tgE!sJ$!tg+Q!tb'Q7bQ2L!t],!tX1e!w}%!tX'!x-$fQ7Q!yO%MIS7gg01MnS7h!t\,7PQ7P!tT:7!#N<&7Pf0O1!t>&0S7i!}M$iQ7fO<S7jOBOBS7kO<O6Q!|w6!|m/!#^T9x!$;4e!}@+S7l!sVA7L!$;409O3S7m!#dc'!#_ABS7!zz%lQ!$m`&3GO2S7o!#\y,Q1`f1!~B&pO2S7q!|q$pQ!%6[$!#\@-S7r!~U$f3O!t;%>O4O3O6O8Q5lQ4:!%,\$7sQ7s!#Db&;Q7sO1S7tg01NMS7uQ1zfq!#Dt$g01OSS7vQ6EfpQ!#Ag-oQ!#Aor!#Ag?Q6GO3Q6HQ6IO4S7wQ6_O2S7xQ2;O2O1Q2:O4g01P]Q7sf0O2S7y!#Y=&g01Q?S7zf0O1Q7vQ7wQ6gO2O3O2i2w2bs!wO$wO2eQ!#DW%Q6JQ6hO4eQ6BQ6CQ6KQ6iQ7FQ!#9H&7I!#;V'1jQ1jfEQ!#96$1j!s+$!#7?$jf0O!$>U$t!#8~4!#n_$!#8yIN!#g=0!yg:!tF+Q1jO3f0!#8G+1j!#74/7P!u5'O1S7{O2S7|O2S7}O2Q7TQ1jQ7}Q!#8=-1jO2S7~!$k<%7}O2S80!#8=%!s<'!#8=/!%27%2S8!s'$2O2S83O2Q7[Q7~Q80!s+$3Q7\Q7~Q7~!#88&~O2O3Q!#83<7_!t\%!#4D&jO2S84Q7}Q82Q!#7_^!#6w'7dQ7|Q81!#6l_!#6;'7fQ7{!#Y4'7gQ!#6'Ki!yw,!sd&!ui&!vx,5O<OBOBO<O6!yuE!#sF\N!#s3G4N!#5\0<!#qs+!zn>!yU4!$+Q$O2!z{'!#4k$S8!#4n%!#4f-7tQ!#4Y/!~9'dO!%='%!#F2'O4Q!~l,Q!~g1!#FL%2O3S87!#:2%!~i4i!~i1jQ7EQ8!|}'7v!sJ$!so'S88Q88O3!sh1jO4eS89!sk-rQ7DQ!#Ex,!$5^$S8:Q26fgfgfD!#3Y$f!%3@$EQ1Dfh!#3W,!#;aA!$N^BM!$O6+!#:>A8;!tO,0!tO%1!s>$<f0fh!#E5,fg!#3k36O1S8=O2S8>O2S8?O2Q7TfgQ8?!#3e-fgO2S8@Q1n!sA$O2S8A!#3c$!s;'!s~/2CO2S8BO2S8!s0$D!#3]$8@Q8A!s+$DQ7\!s/$@!#3]%8@!#3]Cfgfg!|p%fgO2Q8?Q8C!#3Wk8>Q8B!#3Wk8=Q2C!#3RR6Q2C!#3H%2CO2!#3@$S8E!#BD]!#3X9!$UrS17!$Ur-8FO7S8G!#CH'8G!#AwC8H!u{$!#Aw+1rO2S8I!#wr-!}O$JQ1nf1!sE&K!#An18Lf0fhfO!#Am6!#3}FkO2S8!$8@$O1Q26!#3{>q!#?d$!#3s8r!#3s0uQ7C!~h&lQ1D!t]<rQ1M!#e,$:!tI&S8N!tL0fh!tC/!#3M%!#40%flQ2:fffff!t;'f!vs$!~T$g!#3},8;Q!~W$g!~W/fQ7S!~9%fQ7S!~90fO2S8OQ1n!sK&S8P!~9&!s;'YO2S8Q!}{&OQ8P!s+$Q!}{$OQ8O!}{'O!}{Efff!}{&f!#O:&Q!#Jh_!{J_!#Iz'S8RO7S8S!{:,S!{:ET!{:3pO2S8U!vZ&!{0'!s;$V!{03Wf0fgfN!{041`fl!#Aj%Xg01R<S8YflO1O6!{KKcO2!$Ax$!y}-!{H8t!{H?u!{H1xQ7B!#;P1!%U0%efefB!zN&e!zN,f!zN6f!zN/eQ!#9a&e!#9a2eO2S8ZQ1n!sK&S8[!vr&!s;'CO2S8\!zN&ZQ8!s+%\!zN$ZQ8Z!zN'Z!zNEefe!zN&e!#9K'!#6r%8HQ8Lf0fffM!#3xS8M!v@$!#3mCw!wK?x!wK1}Q7A!#3m-!$_G'nQ1xO2f0!$/J%`!#rY$2S8]Q8:!#kO'tg01R]S8^f!%Jj$S8_!w7&lO2S8`!#Jf&!sA$a!s4'hf!$Od0!$$8%8bg01SNS8c!$RU&8d!st&mO2S8eQ3A!$&K+o!$Ss/!si'f!$Gf/8^f!$M}$S8g!sp&rO2Q!tX/t!tX8h!$HIG8^!$R{%S8i!t,&v!t,%5?!sv1jQ8cfw!uK&k!sR&wO2!uH0y!sF&l!t\3m!$I[:!zB&!#I|3!$AQ,2O2S8nf!#J9'O4S8o!#5WC!$t{Vk!$w9,^!$tT$8p!#5b'q!#dDJ!$p'$x!#Hi$r!$o708s!$:/-!ts98sQ8q!#YvD!s+$6!}{'!{\'1!x=&t!#e5$!s3%!%g$+0!{{%!$iS%!s[-xO2S8vf!$i/+2!sb&wQ8t!#ZJ2!s+$6f0f~p+01@fYO!th%>i2x!$c'$!$a]%xi2y!s7&!$a{$yi2z!$d$%!#M?$z!s+$!$6vei2{!$dN%!tZ%{i2|!s7&!#{^$|Q8XQ!#9-'!ur'!#Lt&_O2S8x!u~$!s<-cO2S8y!#9q%z!v:'Q8!$Zr%8{!s4$x!#Od'!#4X0}!#4X/72Q7@!#8}'8]!#lB&T!#^^$8|Q8|f!#4y%Q8|!#9+'Q7I!#9,,7MQ7Of0Q2W!#j>-8|!#@W&!s1%!#XR/8|O2S8}Q1n!sN'S8~!#92%!s<+YO2S90!#93%}Q8~Q8}Q90Q7\!s5$}!#93&}!#X7D!u@$!#I&%8|!#@^27nQ7r!u7$f4!#F1Tx!#E~'!#=\>71!#97=72!w]15Q7?!#976Q2WQ73!#98+8]Q7I!#9-+Q8_Q8bQ8dQ!#7Y2gQ!#6|JiQ8jQ8kQ!#5v<p-0!s%%!w6'!s%'!$Sn15V!$R=,oO!$T=;s!sM-u!sM,!$Q},!#7&1!#6x$!#75$@f3!$P]a!#ZTD5\!$Iyg!#[H$!sr5vO8!$Q&\!%7987O6Q4w!u#F`!t;f8!%8NC!#:c$!%8&bg!#:U/!t\;9O6!$R}G!$NlD!xeMu!t<a!uO%r!y{hp!$Ve,!%A-%2!t#4!#?oV!#?1073O2O3S91!wZ2!xuE!#rj'O7!$RSk=i2}4__p!#5]$}i2~4__p!#:=$~!#4];!#D^$4!#D^,f2O2S9!#DV/Q1lf6!#P/$!$uF%!%&|$8!#?y%3Q1i!#dR&!%&y,!%'\%!#=4%_!%+G$!s0$5!s0%4f!%bf$!s:$8!#A/-7!#80$!sD&59!s:%!t/%O!$RWP!$R3B=!s+$}!s+$~!$R,%`!$qV&!$T8'jf~!s0'Q1{f}!#Gw$93O2f}p+01@p+01Af~Q93f5fEfXfffifkfnO!#Ay$!$Q}$x!s+$y!s+$!#B?k!s+${!s+$!#B%?70O2S94!vx$Q!#Ak&!#A`$94!vz+!#=%05!#=%06Q7>!#A`+|!#ta1@Q!#jtM70!#jt;!#jU;76!#jU3=Q!#iz-78Q7<!#Q'7!#PS%95!#>t,8X!#>t,!s[%k!s[,95fm!sQ'f0!#?F~!#?F6!}U&!#N>2!#Mw~!%<=+9!#:jA8!%=d197!#6WD97Q96O7S98!#MVU8tf!z{$9!s3$uf1O2S9:!#37'8t!#M6&8w!#MY$S9;!#M-8f}f[!#M'&!s+$!}I~!}I&1`fk!#Kp$9<Q8Yfk!}S$!#Lb>~O2S9=!#40$!}_2=!$yf%!|$38!}_1!$:R'!{>/!}O/!#fH2f!#fH=kQ2:fdfdf>!st&d!w`$EQ1Dfe!#^x5e!#^x-d!#fH'd!#fH2dO2S9>Q1n!sK&S9?!#95$!s;+YO2S9@!#Lk$9>Q9?!s+$@Q7\!s/$>!#Lk%9>!#^xDdf!$4r%fd!#Lh28TQ8Wf0fefL!#Lg3!wy/!#cYI~O!#cYH7:!#L{>;O4eg01T?S9A!xD%O2O6!s$;g01T`S9B!sf+!$@k%hQ7GO3O4S9CeQ9Cg01Um!s?$!t8$qQ7w!$U}$6CQ7;!s/'!$AQ'!$A|&!$B6'!$Bc'!$CC+!$D+'!$Do%Q!$EJ+r!sn3!$GY&Q6h!$B2+!s$;S9Df0O4Q!uK%qQ7wQ9DO4S9EeQ9Eg01WAS9F!vw$:Q1Ffq!$XS&JQ1KO3O2S9GQ1Mfm!$ZH3!sP+P!sP+H!$[O'S9I!sS9Q!sS+JQ1Mfo!sS%K!sS9T!sS+LQ1Mfn!sS%M!sS25zO2S9NQ1Mfj!sH%O!su9Y!su+P!$Sg'S9Q!su3uO2S9R!$]5'S9SQ3>O2S9TO2S9UO2S9VO2S9WO2S9XO2feQ9FQ9IQ9Xfd!s1$KQ9Wfc!s1$MQ9Vfb!s1$OQ9Ufa!s1$QQ9Tf`!s1$SQ3>f_Q1KO4!s$/!tc,!wF$Q!$7Q$q!$7Q/pQ!$7Yr!$7QM9Y!}Z$!y,1!xp$Q7vQ9YQ6k!sD4J!sD-_!sD4L!sD-c!sD4N!sD-MQ6oO1S9Z!sL4P!sL1mO1S9[!sL4R!sL1nO1S9\!sL&3>O!$W6/S9]eQ9]eg01W\Q9Yfq!}4$8!$9w$XjS9^O2S9_!$Xf%9^Q1JQ6~!$Xg$!s=0PQ6k!s=6QQ6_!s=6TQ6c!s=6VQ9Z!s=6YQ9[!s=6ZQ9\O4Q49Q9_!xE3S9`O3S9aeQ9!zS$!#9G'qO2S9bQ1nfq!%Mb$9c!#9G$!sH+pO2S9dQ1nfp!$2>&wO2S9eO2S9fO2S9g!sV0oO2S9hQ1nfo!sx&iO2S9j!sK0nO2S9kQ1nfn!sK&lO2S9!$q8$lQ8eQ1nfm!#vZ$9!sS$o!sA'`Q1nfl!sA&!s'$q!t%0kO2S9rQ1nfk!sK&sO2S9t!sK0jO2S9uQ1nf!&%d$S9vO2S9w!sK0!u-$xQ1nfi!sp&yO2S9z!sK0hO2S9{Q1nfh!sp&|O2S9}!t}'!$/c&!sf$~O2S:0!#3h$:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2Q9FQ9bQ9cQ1!#|1W!#UQE!#FH'::!#\Q/!#{jA:!$3_$\Q1_f0O2S:<Q8J!#Dv-S:=f0frf`!#>f&!u9w!#Vc'!%_h2S:>!uD,!#~mD!s^-?!uqC!un'`f0!%#i+S:!x^$1!s3&!&5#-5!u}$_!#Ae+!xC$gQ:9!s/$dQ9f!v9wg!xL2B!xLN!uY&4f!xI%C!xI2f0fqf]!xF~!xF,sO3S:D!xI2E!xIP!$4\-vO1!%3^-!xVMkO2S:F!xL&G!xY%9e!#sX0!v5$\!xV2jQ:8!s/$hQ9iQ:;Q!{}$pf[!v]~!#Q&%!vO,H!vO+!{EES:!$_+$\Q8u!uf&JQ!{71S:K!u:$Z!ub2mQ:7!s/$kQ9l!ub+ofX!ub+:IQ!sb$ofW!sb2oQ:6Q9FQ8eQ9n!#_c%!$2Ro!#f|83O6S:LO7S:M!|-N!s+$=S:N!#a\&lQ2}f1O2S:O!|:2!#^v$S:Pf0!#;<%pO2fnfU!#S`'!ubr:LQ8R!#Vb,8R!uDKQ!uD+f1Q8UO2Q8V!uA7Rf0Q9k!u:/!x2&qQ:5!x2$`Q9pQ:NQ!ul$9nfmfT!sQ'Q:QQ!sh$8e!s=/!sh&tQ:!s/%rQ9s!sh,pflfS!sh5`!s=/!sh&wQ:3!s/$uQ9v!sh+!#>S$rO2fkfR!w@~8F!w@/F!w@KS!w@0IO2Q8K!w@7Tf0Q9r!u:/!ul&zQ:!#>j$xQ9y!ul/!&@r$fjfQ!v]49u!s=/!so&}Q:1!s/${Q9|!so/i!v]%ifP!so,SQ!t`%x!s=/!so%:0Q3>!xz$@Q9~!so/h!t`%hfO!t`5{!s=/O4!#MF3!#MN/!#Bg%g01Z8S:UQ6Efr!#MP/qQ!#MXr!#MPM:VQ6]O2S:WO2Q1nQ:W!%pC%!u2/Q:UQ:VQ6^O2S:X!sO&XQ9e!sO;bO2S:Y!sO&Y!sx>lO2S:Z!sO&Z!sO>mO2S:[!sO&[!$br%!sO7nO2S:!&`[%:\!sO>oO2S:]!sO&]!sO>pO2S:^!sO&^!yv$!sO9sO2S:!%<=%:_!sx>vO2S:`!sO&`!sx=79O2S:a!sO&a!sx'!#O|2!s$'S:beQ:beg01[BQ:VQ!#P&$7hQ1DO2S:cQ6:!$O7%6]Q1g!#Nb$!s=0^Q9e!s=6b!sT9l!s=9mQ1p!s=6n!s=9o!s=9pQ1r!s=6s!sT9v!sT879!sT%49Q:cO1S:d!{y9S:eO2S:feQ:fQ1KQ3>eQ3>eg01\QQ6Efs!}f0rQ!}ns!}fMQ:dO2S:geQ:gQ9Fg01]`S:hQ1zfuQ6Eft!tx0s!u$t!#3`NiQ6:g01^nS:jQ4{Q6{Q63O4S:kO4S:!{S$!u0'!sR$Q!sM&z!%&~%7!w`$m!s[&nO4S:o!s[?k!$g;&2Q5]O1O1S:pO3S:q!sh&rO4S:s!sh<|!sM&tO4S:u!sM;74!sM&vO4S:w!sM<7!sM&xO4S:y!tC>4|O4S:zO4S:{!st>!sM%!s'$}!#TN%~O2S;0O2S;1O2S;2O2S;3O2S;4!#T?$!#3P$1`!$El&;!#}9%!s8%xO!'%$$!#?AX!#Ne-!#LJ?NQ4WQ!$Bx+;6!#L=F:C!u3&8tO2S;7!#L+1s!#Q\+!u4Z!#NXI!$D@$!$vf+!u1GGQ1\Q8v!vz$!u-4^!#Jl,!#8:'!#m}$:i!$@g$;!&eV&!wq%Q;8!wr,O2eg01`:S;9!sV${O2eQ4{p-0g01aES;!yG':kO3g01abS;;!ye'g01blS;<!sI-S;=O4Q!ss%;=O2n!%Mh&20101eQ:leQ9FQ:oQ;4!yh/Q1{!&ui&;!%-;$S;?!u$,>!$#v$!ux$!#F:Z!#LV,7l!#EvI;@!t=&:OQ7q!#Eo5;Af!%'M${!&w:&;BQ3GO2Q;Bf8!#H>}!$9j0!z1?!$3@$!z1L!up'C!#Hh-!$}m$!$JL%!wQ,!v-6D!%ZJ&Q;B!u|2!z`9dO2S;E!$25'!x^%E!t3,O2e!yf&:m!z[+Q!zV,nO3Q!zQ,Q!zL,nO3S;F!zL,F!zL6o!zL%sQ;3!#56/s!#56%G!um+sQ:p!#56`!#bC+!#4aI<Q!#4V3tfb!#4Va!#aSJ!$9{0:pO!&J4%!#4iP@!yK+!v\+!uH4a!#4p@kO2S;H!#4p1H!sv,!y6-q!y67r!y6;rO3S;I!y6,I!y66s!y6%uQ;2!$$d%qQ!#XD&Q1\Q;5!tR&S;J!um$tQ9FQ9b!um&!&|d$!sI$S;K!#[^'r!#ay+S;L!x7ZH!#9gIp!w|0S;M!#^EC;N!x&$JQ1\Q8t!w{4S;O!u:$!#`~'S;PO4!ue&jO2S;QQ8Yfq!$-3$!x?5cO2S;!'20$S;S!xB,R!vK,O2S;T!xE'6|!xE7t!xE;tO3S;U!xE,U!xE6u!xE%wQ;1!#9{/2Y!#4602Y!#46+Q;@Q!#8<&;>!#82%>f9!#Tz';CQ!#5T->!sF2!{D870O2S;V!#5T1V!#5T674!u}7v!u};vO3S;W!u},W!u}6w!u}%yQ;0!{D&p!{D,;KO2S;X!{<-!$cS$`fp!{</Y!{<+q!#dD+S;ZQ;NQ!y?$qfY!s=,[!y?%p!xl&\Q8Yfp!y?;~O2S;]!sQ&^!v=,]!y?1_!v@+7!v@7x!v@;xO3S;`!v@,`!v@6y!v@%{Q:~!~^2;JQ1lQ8aQ!%_?%1cIS;aQ1zfvQ1Mf0O1g01dIQ66Q1!'3Q$O1S;bO4Q4|O3O2S;cO2!v{,1lQ9b!w:$!s}/Q!sx%u!%XS%!$2H$4|O3S;d!#9~[!#3?,!#:HC!#g|<;M!$Jt$!#3RBe!#3R+1_f1!uV%9!$<5%!x2&!#3d'!#3j,f!#3j$f]!|n+9FQ8aQ;d!uj4!%9JSWQ4!%K7BQ8a!%1B&S;gg01diS;!#M^$fqQ2:Q;LQ;PQ7Ug01f>S;!%4f+2!%wJ&!%gb&iO2S;jQ7]!#VA%;iQ7PQ1\g01!'Ix%!%5E-85!%DE,!uab!&ey'!%68$;k!uqI;j!uq,lO4S;mQ!'IL'rQ!'I=0rQ7QO2S;nO2O2fDf1g01g:S;!$$J$\fs!%bC$f!tN$pO2S;qQ1nQ;p!#B2$!sc%rO2S;s!y1%!sF+;G!~=%tQ7[Q;qQ;sQ!sb1!$<k-iO1S;uO2S;vO2Q7^Q;qO1!$c-@;pQ;p!$c-%!th%wQ;rQ;v!%/f9`Q!%/fD!s_'!%K741`!%K79;xfsfs!$>s%sO2Q7QQ;uQ7j!%;$$f0O4Q;!':`$!~L5!$HwE!$[EV^!$ViNjQ4Y!#T=+O7S;y!#Fg+y!#K4G6S;z!w,'!yL$0!#3/$nf1Q8u!xu%{!sA&1!$HS$nf2!$nX%S;|!#KN36S;}f0!z9&3O2S;~fu!%xb$212>i303Hx!{J$30O2i312HxpB013!%x+$0O8O4O4Q!#@W1;T!#7B9Q;SO1Q!#8',O2e!#9j-6|O4!#:74z!#:7:zO3S<0!#:7'<0!#:75{!#:7$}Q3>!#=Q1;XQ!#9Q4dQ;Y!#9Q<p!#9Q/<1O2Q;eQ;f!#=T$fZ!#7%1<1Q;gQ!#5d&pQ2:Q;ZQ;[Q!#3/-q!#3/1q!~J$O2O2fCf1Q!#3#'r!}3%<2!~U'nO2S<3!t{%!s<,5!xY$<4Q7[Q<2Q<3!sB,1`frQ!~[$<5!~[%<2!~[I;wQ;nQ<5!~P`;xfrfr!}w&r!}w9<4Q;zQ!zR$;~ft!zH,!zA'!z;7!#AS0;_!z;<^!z;@77!z;7|!z;;!xp$6!z;,6!z;6}e!#tN5g01ga!sw+!#m>$!sz$O2S<7Q:kQ3[Q<7Q:n!s/'r!s/'t!s/'v!s/'x!s/'z!s/'|Q49Q<7!#gO4S<8O4S<9eQ<!$ZB$8Q68Q9^Q1DO2S<:Q7hO2S<;Q<;Q68Q!s7$p-0f0!sM+p-0f1g01i0S<<f|Q6:Q1!#l^$!$N/&6Efz!#i}/y!s-&x!s-&w!s-&v!s-&u!s-&t!s-&!#jUD!#i}Lf!%ep$2O1f!%_5$321si331kn200112u000121132133i341a!s?%34!s?&2u12p!z1$4S<=Q6:!v4%Q6:!v/%Q6_Q2;O4!~s$S<>!wJ$;!sN7dQ21O4!$_A+S<?!sS=kQ1iO4Q26O4S<@!sN=cQ1j!tK+A!sv@k!sv+B!sN&!sW?_!tO&!t#$C!sN<70!uL4D!s{=~!t|/E!tT'E!zm$;O1S<FO3S<GO3S<HO3S<IO3S<JO3S<KO3S<LO3S<MO3S<NO3S<Og01j;S<PfwQ;GQ2;!#@z$!%l4&7Qf>!#?D&QO2S<QQ;lQ!#I~A!#>AU!$5^%!#[K02;O2S<RO3S<S!#>ZH!sf$<SQ4L!$?K%S!t'&!sl%T!#>s'!$9FElQ!$6W%`f0!tY&U!#Oz'<!'n@$Q1`Q8u!sD&V!#Jy%!#\V%!$[u&O:Q<<fwQ!~D8u!~D0!}tM!s-%!#uKD!#uCM<W!#l+$<X!%`z-O2S<YeQ!s&'6B!z+$=Q<?Q<NQ!yM$1`Q;B!#ja$<Z!#Jv'<Z!#K1'7{fA!y['{O2S<[!#K-`!#Jv$;k!#JvB!#M'-!#K[&!#K0'<\Q2I!#jb%!&hm+sQ!&hm'2bO2Q1h!'bh&<]O!&eE/!s=%!&hp/2e!#?g%e!%;q/Q2P!'b}%!&hf0h!yd%2hQ!&e82!'cC$!&hf/v!tT&^Q!&eB0v!sQ3h!%;=&<_fw!sP+!&g_$!&hi+x!s3+2I!s3'!u{+y!u{,8l!u{%!%;q$!ux1y!ux5!'b2$!tL$!$+J%<`!v&4z!v&5!'bF$!s^$a!v4%<a!v44{!v45|!u=&!v10|!v15!$u/$f}!sM+9!'$7$hf~!tE&b!v&%p!&gk,!&e9,AQ!&e91A!#gF&2rO!&hS2!&gz&!&e3,!&gm$nQ5!s^'!v++p!&gm,!&e,,2s!y3&s!u}3p!&gz55BQ!&hF3D!sJ3Cp+01E!y$-p!&h3'!v&%p+01!+$C&DQ5DQ5EQ5FQ5GQ5HQ5JQ5KQ5LQ5MQ5NQ!&eB$!&e5%!vT$Q!vT5R!vT3R!vT'!t;%!s5'!v^2R!v^5!sV%!+#J$S<c!yq&c!vk7S!vk5!sd%!+#F$S<d!yw&d!vx7T!vT2!u-%!#8;&!w&3U!sT3!t7$V!s<$!s0$!w42V!w42W!ta&e!ve$!&ht?!#<at7LQ!%':-!#<HF7LQ;kO3S<fQ4WQ<f!#<=S!&%p$!#<3&7N!#[s,<gQ<g!#<0/S!#<0&!s+$!&QZ~!&QZ]S<!&Q,$!&Q]q!#>s<<W!%kA8O2S<ieQ!s&'!#=?+@Q<M!#=?&!%N<%S<jQ2CQ<jQ26Q8=f@!%A5&=O2S<k!#=4f!#CH%CO2S<l!#=?M2C!#=:-mQ!#EAz!$1F+<n!{aG8pQ<lO3S<o!{a$o!#DxV8uO2S<p!{d&8u!v=&qQ<q!{_0u!#DiD<W!#zG$<!&zt%!%WI$O2S<seQ!s&'!xr,AQ<L!#ZU%rQ1DQ<<fx!s|/!&CW$:!#ac'tS<t!yJ$frQ1ifr!#J%%=Q!#Ivz!#a9%!%p9'<n!%p>C<u!v{+f0f0O2Q<p!vc'S<vf0fs!vf-!$8@$jO2Q8YfrO1O6!vy?!%_f1O2S<weQ!s&&S<x!vy-BQ<K!|m/!w\$y!|m$y!|m&?Q<kQ!{2x!$_V$:D!#7jM:D!{/&z!{/$z!{/T:FQ:!+?p'Q:F!{+&{Q<{!{+P<r!%_D-O2S<|eQ!s&'!zy0JQ!w80CQ<IQ!#Qg,;G!#Q`'!z]^!~eL!#Pj&!#P\R!~W/1iO2Q!#P?Q<X!~I+!zQ&}eQ!s&'!v<,DQ<H!v<&?!#6T';?!#NK-<Q<[Q!#Ln$q!#Iq1r!#Iq+;BO2Q2_!#Ij0r!#Ij4<!$PO%<]!#I`3s!#I`4!#M:$\Q2e!#IV3t!#IV4u!#IV6!#M43h!#Lt%fv!sM+<^Q1DQ<_Q!#LP$y!u]2zQ!'9<-!#KW$O2Q<`!ud1z!ud6!$QA%<a!ud4{!ud5!'4N$}O2S<!%A_%<~!un4!#Kv293!ug2}!sG2<bf~!#O@-!#L2$Q!#E,'@!s6+!#@'~!#@'9!%@P7O2S=0eQ!s&'!zl,EQ<G!$$w'!#9j&qQ1i!#{;$7Qf;!~3&<uQ<vf0fr!|5-!#p>-!#7t=~!#7t3=1eQ!s&&S=2!t^1FQ=2Q9A!s8%!%3d8g01kLS=3fwQ<W!#_h&>Q<OO3S=4O3S=5eQ=5Q2DQ4:!#_|$=6Q=4O2Q1EQ=6g01lXS=7Q1zg01meS=8Q6[Q4|Q3[Q4{Q63!s/,49Q4{!#Z`$S=9Q3[Q1;Q9^O1g01o@S=:Q6gO1!s>-Q=:!&/L'1S=;!sA3q!sT5t!s95w!s9471!s92!t$37:O1Q49!s9'!#jX5=<g020KS==Q5fQ9`Q:eg021]S=>Q!#^C'!#iAT3!#^KA!#^C?O2Q<8O5O7Q!x$%?dQ=?g022=p,2fxQ1zQ!wd%=9Q=<!u'%Q<8!#kHe!u,;!t}@S=@Q6G!#`C$Q5fQ5hfxQ5og023NQ6eQ5pO1S=AQ3[Q9^Q6M!#8C$!s4&e!$Ur%!&n<+!s+'!&qO5=B!s_,MQ24!s405!s406!s407!s408!s409!s40:!s4,_!s/'k!s/%g024]S=CQ7:Q6`Q9[!%ve$2S=D!sP't!sp,3f!s~/3q!s4/4!u005Z!s4/6N!s40O!s4,~!s/'c!s/&9[!s/'\!ty2!sa$U!so0V!s40W!s4,`Q9ZQ6qO2S=E!sH-Y!sV0!tq1[!s40\!|r%!|o$3!s$aS=FQ3[g025kS=Gg0277S=H!&[>+=D!$b,$=GQ=H!&_9+=CQ6tQ=E!%\'$9Q=G!#4L&IQ22Q7!xQ&!$eA2!'q/R!s%[!'pjJS=J!sGCKO1S=L!$gI7!uE%!sH%MO1!$gV7!sa8l!s=9m!v?W!tH$!s$BS=N!$hV7!s=8o!s=9pQ1HQ=JO1S=O!$h^7!s\8vQ!sT779!sT823!s=9!#F3%!sB84!s=95!s=96!s=97!s=98!s=9!u3::!s=83b!s=9c!s=9d!s=9e!s=9f!s=9q!s=84!vI95Z!s=86N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9!vI:[!s=9\!s=%!$p{:!s$c!t>$jQ6{!s/&:m!s/'q!sA'|!s/&74!s/'7!sA47Q49Q:j!#7e&P!t13!$/w$:jO2S=QQ!$kQ$!s^%6|!uk%!s=04!s=86{!s=%49Q=Q!#:S&Q=P!t/&<;Q9^O2S=RQ6:!s4%Q<EQ7:!sp&!s=/D!&o;+!sB4CQ7!s=7BQ6w!s=6AQ6t!s=6@Q6q!s=6?!tF>>Q6g!uT&R!#=%59S=SQ9DfyQ2DQ68g028CS=TQ4:!%U>$2S=UQ6:Q!s9,Q!sW$O4S=V!#JM%Ug029R!#E_+4|!#Eb%!#Gm,Q!#Gh$=@!#FM%S=WQ!%VJ&8Q=VO3dQ4}Q2DQ1:Q5hO2f6f5f4f3f2Q7JQ=6Q=4!s+$3fzQ6Efx!$#~/!#Fjt!$#~M=Xf0O3i351lpB0135f1Q=7!v,7WO7f0O6ON!''b+1lg02:YS=YQ=Xg02;dQ=SO1S=Z!'$d$lQ!'31&Q5~f0g02<ng02><Q9`g02?JO2Q=ZO2O2Q6!|3$[Q1!%VY&2f!x-$\Q1Ffz!''%3h!tJ%@SS=]Q1zfyQ=XQ=SO4!',:%z!'+~'xQ5hfy!',:00!%R0%!u'$A]!u'&^O2O1g02BeS=_Q=Xfyg02D2!sD&`O3!',l%O2O2O2i361R!vQ$6O2!v1/Q=YQ6Efy!xR0x!xZt!xROaQ!wX0!w,+!v|%{!v|8Q!vw%zQ=a!vw/{!vc+yQ5hfz!vw:aQ!vm%Q=_Q=afzQ!v^4!vY%!'2F>}!s}+{Q5gf|!'2F1Q6>!'2G%S=b!'2J:zO!'2J5uO!'2J8tfsO2S=cO!'2J;!%@&$=d!vL0!'2M/xQ!'21$rQ=c!'2M2w!sB&pQ1`fvfq!v#$!'2M9xQ!'2M-!s<'w!s<%!'2Z%|!'2Z3}!'2Z^f0!{#0{!{#0z!s-&!$@yl!{#Oe!{#=!wS2!zy-|Q=e!zy/!yf0h!yf3!zy+e!zy/ef|!zy5!vB,|!vB0{!vJt!vBOfQ=Zf1!vB5!zx%~!~C?}Q=f!vH/~!v4+|Q5hf}Q!'Gj47v!sZ$!vH,ff}!vH3!~;>p+01B!sx'!#e+$5gp+01A!t:%!~0=~!~07y!~0:xfwO2S=g!~0<!tV$!~3%h!~3=|!}o&vQ=g!~33{!sB&tQ1`fzfu!~3?|!~38{!~3/!uz$!~63!tt%!~9a!zo%~!zo0}!s-&|!{#l!%8wM=Zf3!zl51Ff6f1O2Q!wV2!zl,!y<%6E!yL%!uE/~!uMt!}6Oi!|P-!{E7h!{E-!|Y'4!|Y'i!|Y/i!sP%!|\3!vH57!$^W$!{+$C!~?>!t]%!vQ%A!vQ/!ti%!v\s!vTOj!vT2C!vT/A!vT&B!vT15!vT'j!vT/j!sP%!vT0!#40AF!t;/D!#40%E!#40A!tt$!#436}!#439|f{O2S=k!#43?F!x,4!#40-!v'%!#3o$zQ=k!#431!x5%!sE%xQ1`f~fy!#46=p!$A=&4!s?6@!#4<2E!#4<6F!#4<a!{/29!{/-E!{/BE!{/&D!{/3C!s1,B!s1,A!{Pg!{8Ol!{82!y{3!++m%!{808!{8'l!{8/l!sP%!{81!v%/F!v%&E!v%3!v4~fy!v+Pm!v+2G!v+/E!v+&F!v+19!v+'m!v+/m!sP%!v+-!~<BJ!t9/H!~<&I!~<FG!~<6!v^$!~?9!vn$!vh$O2S=n!~E@J!~EDE!}~&~Q=n!~E6D!sE&|!tG&Cf}!~HBE!~H;D!~H3I!~H7J!#?^b!zk'H!zk&G!zk3F!s1,E!{%{!#?~N!zn0!y[3!zn$I!zn1<!zn&!uV%H!uV3G!ua~!ua-!}LOo!|g/o!uI%!|g0!uu'K!uu/I!uu&J!sM$S=p!ux+=Q5qg02E;S=qQ=q!sK%!|'+F!$+N%S=rg02FCS=s!{+%!uG%!sK%B!u_$!y_&3!sc,E!$,3&!s['f}!s@&Df~!sU+!u-%S=t!$qB'!u9-!tw0!wq/I!wq3H!w|~!w|1!wtOuQ=A!wt+up!v{$=I!wt6L!wt/J!wt&K!wt&v!u{+>Q5qQ!wo+K!w2,G!w2$S=wO1S=xQ!wm/A!#3v&!u[$!w>%S=yO3Q=r!wa,~!w{'!uk$!sL'z!ty+!#3D$ef0O1Q=tQ5kQ1DQ=wQ1D!u;,M!u;/K!u;&L!u;&!#\m+?!u;0L!$GM&!u&/B!y?'!u/$!t\'|O3Q!uS2!zB'Fp!zB,S=}!u,-012t!#7#$GQ8Yp!#8s%6!wA/!w#@!sX&Q!vP+!v2,!u|9N!u|/L!u|&M!#3~0@!t50M!t5&I!u|2C!wZ/D!|o-!vN4!xR'Gp!xR,!uzOMQ!wf@p+01HO1Q!wH$!v1-!w-,Q5iQ5jQ7JQ1:Q5h!s+$!t''P!v//N!tV%O!v-1B!tA0O!t2&K!u\2E!u\/F!v--p+01J!v[:Ip!v[0!v1-sf1Q5gf0!v#/O!tz/M!#?`%N!t{1A!t{0N!tN:D!zX/E!t{2I!{V:Hp!{V,!vz,6?Q6@!vz'q!vz0R!t~/P!t~&Q!}%&!#[S+Df0!u$,Q!tS&M!tS2G!vP/HO2S>0O2S>1O2O3S>2!s\&L!w[:Kp!w['S>3O2S>4O3S>5!w736>!w71Q!u7/O!u7&P!w71CQ6>!u5,P!tW:F!vb/G!w72K!wd:Jp!wd0!t{%g02G@S>6!#Ey>T!u-/R!u-&S!u-%!#Ey?Q!#Ey9L!#Ey<!vy$JO2S>7O1S>8!#E|=T!#E|CO!u{,IQ>7O2S>9!#F&3N!y+5!~c&!xN$:!#F3=O!#F3:N!s?$S>;!#F6,S!#F66T!#F6\fDQ>6!wt6S!wt/Q!wt&R!y|1E!#nU+!++41EQ5rO2S><Q1MQ!+'w$!sF3uO2S>=!x9&P!sH7xO2S>>!zM,!sH5zO2S>?!xe,!zZ$IO2S>@O1S>A!xe51FfG!#T-,S!xkD!xF-HQ>@!#Kl5M!|_5Lp!|_+!xe1>;!xU6M!xU&B!xU&S>C!w3$!xX7S!xXUQ>5Q9F!#5W-!#5=-Q6>Q!#3z'!v~0DQ!+1,%!x/&S>D!sF3uO!#5:&O!sH%E!sH3x!sH+J!sH%F!sH3z!t2%>0O1S>GO3S>H!w{6F!w{-R!w{5S>I!w\+Q>5!w]+>1O5S>J!sB3L!sB$3O5S>K!wf1B!wf6L!#PJ2QQ>5O3S>L!wd3R!wd-S>M!sB+!#71+S!vN,!#6\%>9O2S>NO3S>!#=\&N!sC,:O2S>Pf1O4S>Q!,kd5S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XO2S>YO2f0Q9FQ>DQ>Yg02GZS>Z!xU-Q5}eS>[O2S>\!#JS/P!#JS2O!s1,N!s1,M!s1,L!s1,K!s1,J!s1,I!s1,!#KHE!#JYM>]g02H8S>^Q=FQ>[!{j$1Q1MQ=BO1S>_f@Q>[O!'^U$:Q>_O2O6!yx&>\Q>_O3!#>p%>_!v:$EQ1:!#v%$!{g%!#=$$!se&!s<'2Q><f0O6i371ApB2137!w0$EQ>XQ!w'/u!w'%`O2S>a!w'&>]Q!t|&`!t|+!y4&f@Q>`!t{+!|s,!u&-a!}2/!u1&!#6M'!u81p!#<5&!u:2!sS&O2Q>=f0O6!u7-FQ>W!u70x!u7%bO2S>c!u74b!u70J!u7%b!u72J!u71c!~y/!u70K!u77L!u7:K!u7%>!u72HQ>V!u70z!u7%dO2S>e!u74d!u7&>Gf@Q>d!y>,G!u%/eQ>G!y>,A!ts/>8!tl2>AO2Q>?!te2IQ>Uf<!s1$JQ>Tg02IBQ1zQ>2p!#4d+!ue$Q>4g02JVS>f!x-$p!#?:&!sK&Q>1!&lA&p!#3<$!$\}$!$vA%>1O2!%b@&!sF$fxO!%b+&>g!%bC&!s@%w!s@,hO:Q>gQ>h!sb/Mfu!sH,iQ7JQ7hQ2!$?K$\!#@}&!'wM'S>!,X4&012p!t8/Mft!sn,kQ=>Q1=Q>4O2S>lg02L2S>m!#7B%2S>nO6!t91t!t<,NQ7Q!%$i$MO2Q1\Q>j!u{%!#;>&pQ8^p!#<L&!$m:$j!sU'!'I<,p!#B_&!$d7'!s+%Q8c!t5%!$cG$!sd'N!'HG0p!#H+$!'Jl3!'Ji1p!%+<+!sp+S!tV5U!tV7!'JlHp!%'J'!t0,W!t05Y!u`=X!u`2X!u`5Z!u`8!&{fq9!'8t+!&z%T9:Q99O2Q!&yT8p!,-Q'!+wl$2!&yZ~!&yZ0>lQ>nO6O=!~W$KQ>SQ>f!~R&Lp!#?y+Q>3!~2/M!~233O2Q>iQ>kO:!sp$LQ>RQ1:Q2?g02MHQ>CQ2=O2O!&yN$>!#?\5>N!#?4$oQ1>!#@+$!t9%Tf2O1O3i381opB0138S>p!sl%p!#GP%1Q>!%a,$!s8,O2Q>og02NVS>!t9%!t6$!t4$!#3G-Pfz!~W'!#3D8P!#3D,r!#3D9Pfy!sk+!#3A%NO2S>sQ!#3<%9O2S>t!#3<12?Q1lQ1\!t4%!%]o$2O2S>uO2Q1nQ>uQ>r!#8K$!#3?/!~t%S>v!{z,O!|`5Q!|`6S>w!|c&!~z%S>x!sj,P!|f5R!|f6S>y!#3K5!-9H%>z!sv,U!tb/<e!sl3{!#3GM!~|%S>|!t+,Y!uh5[!uh8}!uh&!#3&$S>~!sj,Z!uh5\!uh7?0!+z0D!%fEU!,Wq9!'/+8;y!&ZS:4O6S?1O7O6!%rA+!t%9;yO6S?2!#4jH!s+$!+i4-tQ;{f2O2!,AG'Q;|!,AS+?3!#5/4!s+$=f!,AI%!{P&`!{P&CO2S?4!{P%?4!|{&`!x1&!t4$O2Q?4p+01afB!+Q@%!#5l~!#5l/sQ>tO6!vs$>QQ>qQ>Op+01NQ>P!#3F0O!#@1+!#3F8O!#3F+?5!#3F9Ofv!#3F2PO2S?6!#3F&:O2S?7!#3F=OQ!#3<,?5!#3</>vQ>wQ>xQ!}p2>zQ!}<J>|Q>}Q>~Q!{p@!{s~!{s2?1!|5U5!'K`$!|4-!{pRB012}!'FJ0tf2!{~&3O!|$0!{t=!s+$}f0Q50!x+,aQ!{p4a!{p,!{k%`fBO!,@-$!{k~!{k0?6Q?7!{k%p!%iB,Q>LeQ1:Q>Mg02OgS?8Q>PQ!#Uz-f1Q?8Q>Np!#=x0f1f0O5O5!ss/O!&]h7i393HmspB21!,FM%m!s2939i3:4__rc!s4$:!t%$9i3;4Hinv!s4$;!%wK$n211100001012!s/$0!#zC$mi3<3Hfr!sS$<!sSE=2H!$V0$=!sRC!s+$r!sL'0!sL-!+ma$i3>1e!u-$>i3?5Hacc!ui%?i3@4Hac!uK%@i3A4Hsok!s4$Ai3B3Hfb!s3$Bi3C3Hv!s3%Ci3D5Hpin!sk%Di3E4Hsc!%ui$Ei3F3Hs!sx%FQ5q!#Oc&2mQ5h!s3/!$Ty<q!#`''oQ1Mg02Q5O1fp!#eQ01!sA%RUO1!+jfJ!-XQ&!%Kn&dO3S?9!#`p-!sg3!-Xs%n!sB7!t'$5w!s~,5w!sy&:!s\%i!s\7!-[8$Q1`fhfgO2S?!-ZZ%!$^;1Q!+iF$?9!s/&1[Q!+i}-60!tE,60!+dF$!sF0!ue-61!sF/?:!sO'WQ!+jA2Q63O!-\5&!$On$q!#gD?flQ2:!+ig$?;!$LX2k!sB&dQ1`fjfeO2!$LX<lQ!$LX6k!#bT-fp!$We3q!$3r^ei3G2SS!ze$Gi3H2D!s2%Hi3I3Ei2!s3$Ii3J2Rd!}<$Ji3K3Rds!s3$Ki3L2R!s2%Li3M2Rf!s2$Mi3N3Ra!#J]$Ni3O3Rai!s3$Oi3P3Rs!sY%Pi3Q2W!s~%Qi3R2W!s>%Ri3S3Cd!$e2$Si3T4Cf1!#5j$Ti3U3CS!sZ%Ui3V3Cf8!s3$Vi3W3C!tB&Wi3X3Cs!sh%Xi3Y3C!tO&Yi3Z3CS!t7%Zi3[3SAM!s3$[i3\3DSF!s3$\i3]3DSS!s3$]i3^3DSD!s3$^i3_3Hla!s3$_i3`4Hdl0!s4$`i3a3H!tQ&ai3b4Hs!sA&bi3c3H!tR&ci3d3Hln!s3$di3e3He!#6;$ei3f3Hl!vd%fi3g3Hd!uU%gi3h3Hd!x#$3hi3i2H!u{%ii3j3Hs!sL%ji3k3Hs!sL%ki3l2H!u`%li3m4HFA!s@%mi3n3HFA!s3$ni3o3HS!sg%oi3p3HS!sM%pi3q2H!uz%qi3r3H1!uD%ri3s3H19!s3$si3t3H!']>$3ti3u3H2!sM%ui3v2H!sL%vi3w3H23!s3$wi3x3H21!s3$xi3y3!va'yi3z2!v`&zi3{3!v_'{i3|2!v^&|i3}2!v]&}i3~2!v\&~i402!v[%40i413dlc!s3$1i422!x|%42i432!uq%43i441!uV$44!sh$6i451!x}$45i463RNG!s3$6o").
Qed.

(** after inflateEnd (zlib 1.4): a0 = u2_rcZ14 err len, to the epilogue *)
Lemma u2_rc14 : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (ev ln : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ev -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ln -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2ier) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2rel) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (u2_rcZ14 ev ln)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R ev ln H21 H27 Hev Hln.
  unfold pcz_u2ier, pcz_u2rel. symex_pc_lit.
  unfold u2_rcZ14.
  destruct (Z.eq_dec ev 2) as [E2|E2]; [|destruct (Z.eq_dec ev 1) as [E1|E1];
    [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5];
      [destruct (Z.eq_dec ln 0) as [EZ|EZ]|]]].
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [true] (@nil (option expr))
      [(22, ELit 2); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x458))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-2" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [false; true] (@nil (option expr))
      [(22, ELit 1); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x458))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev. subst ln.
    symexF s6a_segs u2R_C 16%nat [false; false; false; false] (@nil (option expr))
      [(22, ELit (2 ^ 64 - 5)); (27, ELit 0)] (@nil (nat * Z))
      NoRegions (@nil Z) NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x458))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-5Z" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; true] (@nil (option expr))
      [(22, ELit (2 ^ 64 - 5)); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x458))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (apply Z.eqb_neq; lia).
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-5N" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ln =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
    regs_out HR 1. keep_out Hfr.
  - symexF s6a_segs u2R_C 12%nat [false; false; true] (@nil (option expr))
      [(22, EVar 34%nat); (27, EVar 32%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
      NoRegions [ln; 0; ev] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2_z + 0x458))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-E" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ev =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2).
    replace (ev =? 1) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ev =? 2 ^ 64 - 5) with false by (symmetry; apply Z.eqb_neq; exact E5).
    regs_out HR 1. keep_out Hfr.
Qed.

(* ---- zlib 1.4 (      ): from here to End FXG the 1.3.1 lemmas, kept as commented-out text (their code is gone) ----
(** the exit, s4 <> buf: *sourceLen -= len + avail_in, *destLen = total_out, inflateEnd(S) *)
Lemma u2_exit_dst : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                           (S FA sl dlc o buf ev ln ai sl0 tot : Z),
  getr R 22 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw o ->
  getr R 18 = zw ln -> getr R 21 = zw (dlc / 2 ^ 3 + 2147450880) -> getr R 19 = zw dlc -> getr R 10 = zw ev ->
  AddrAU.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrAU.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> AddrAU.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
  dlc mod 8 = 0 -> 0 <= o < 2 ^ 64 -> 0 <= buf < 2 ^ 64 -> o <> buf -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 -> 0 <= tot < 2 ^ 64 ->
  (sl + 8 <= dlc \/ dlc + 8 <= sl) -> (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) ->
  amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M (FA + 16) 8 sl ->
  cell s6a_segs M sl 8 sl0 -> cell s6a_segs M (S + 40) 8 tot -> cell s6a_segs M (FA + 8) 8 buf ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (FA + 8) 16 -> rng RNG sl 8 ->
  rng RNG (S + 40) 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG dlc 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 18 = zw ev
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai)) /\ cell s6a_segs M' dlc 8 tot
    /\ agree_out [(sl, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl dlc o buf ev ln ai sl0 tot H22 H23 H9 H20 H18 H21 H19 H10 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hd Hd2 Hd8 Ho Hb Hob Hev Hln Hai Hsl0 Htot DSD DSS DSF SAM CSs Cai Cfs Csl Ctot Cbuf CSd Ws Wd
    Rss Rai Rf Rs Rt Rds Rd.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  symexF s6a_segs u2E_C 30%nat [false; false; false]
    [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (ELit 0)]
    [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
     (18, EVar 38%nat); (21, EAdd (EShr (EVar 35%nat) 3) (ELit 2147450880)); (19, EVar 35%nat); (10, EVar 37%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64)]
    NoRegions [S; FA; sl; dlc; o; ev; ln; ai; sl0; tot; buf] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
            [eassumption | lia | first [reflexivity | lia]]).
  all: try (apply Z.eqb_neq; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "            " G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** the exit, s4 = buf: *sourceLen -= len + avail_in, left := 1 on (total_out <> 0 && err = Z_BUF_ERROR),
    inflateEnd(S) *)
Lemma u2_exit_buf : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                           (S FA sl buf ev ln ai sl0 tot lf : Z),
  getr R 22 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw buf ->
  getr R 18 = zw ln -> getr R 10 = zw ev -> getr R 27 = zw lf ->
  AddrAU.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrAU.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 ->
  0 <= buf < 2 ^ 64 -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 -> 0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 ->
  0 <= tot < 2 ^ 64 -> 0 <= lf < 2 ^ 64 ->
  (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) -> amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M (FA + 16) 8 sl ->
  cell s6a_segs M sl 8 sl0 -> cell s6a_segs M (S + 40) 8 tot -> cell s6a_segs M (FA + 8) 8 buf ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (FA + 8) 16 -> rng RNG sl 8 ->
  rng RNG (S + 40) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 18 = zw ev
    /\ getr R' 27 = zw (if (tot =? 0) || negb (ev =? 2 ^ 64 - 5) then lf else 1)
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai))
    /\ agree_out [(sl, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl buf ev ln ai sl0 tot lf H22 H23 H9 H20 H18 H10 H27 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hb Hev Hln Hai Hsl0 Htot Hlf DSS DSF SAM CSs Cai Cfs Csl Ctot Cbuf Ws Rss Rai Rf Rs Rt.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  assert (Ei2 : AddrAU.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  destruct (Z.eq_dec tot 0) as [T0|T0]; [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5]].
  - subst tot.
    symexF s6a_segs u2E_C 30%nat [false; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, EVar 37%nat); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; 0; buf; ev; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - subst ev.
    symexF s6a_segs u2E_C 30%nat [false; true; false]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, ELit (2 ^ 64 - 5)); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; tot; buf; 0; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: try (destruct (Z.ltb_spec 0 tot); [discriminate | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    replace ((tot =? 0) || negb (2 ^ 64 - 5 =? 2 ^ 64 - 5)) with false
      by (symmetry; apply orb_false_intro; [apply Z.eqb_neq; exact T0| rewrite Z.eqb_refl; reflexivity]).
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - symexF s6a_segs u2E_C 30%nat [false; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, EVar 37%nat); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; tot; buf; ev; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: try (replace ((ev + 5) mod 2 ^ 64 <? 1) with false; [reflexivity|]; symmetry; apply Z.ltb_ge;
              destruct (Z.lt_ge_cases (ev + 5) (2 ^ 64)) as [Hl|Hl]; [rewrite Z.mod_small by lia; lia|];
              replace ((ev + 5) mod 2 ^ 64) with (ev + 5 - 2 ^ 64); [lia|];
              apply Z.mod_unique_pos with (q := 1); lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    replace ((tot =? 0) || negb (ev =? 2 ^ 64 - 5)) with true
      by (symmetry; apply orb_true_intro; right; apply negb_true_iff, Z.eqb_neq; exact E5).
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** after inflateEnd: a0 = u2_rcZ err left avail_out, to the epilogue *)
Lemma u2_rc : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ev lf ao : Z),
  getr R 18 = zw ev -> getr R 27 = zw lf -> getr R 23 = zw S ->
  AddrAU.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 ->
  0 <= ev < 2 ^ 64 -> 0 <= lf < 2 ^ 64 -> 0 <= ao < 2 ^ 32 ->
  cell s6a_segs M (S + 32) 4 ao -> rng RNG (S + 32) 4 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ier) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ getr R' 10 = zw (u2_rcZ ev lf ao)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S ev lf ao H18 H27 H23 HS HS2 HS8 Hev Hlf Hao CO Rs.
  unfold pcz_u2ier, pcz_u2rel. symex_pc_lit.
  unfold u2_rcZ.
  destruct (Z.eq_dec ev 2) as [E2|E2]; [|destruct (Z.eq_dec ev 1) as [E1|E1];
    [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5];
      [destruct (Z.eq_dec ((lf + ao) mod 2 ^ 64) 0) as [EZ|EZ]|]]].
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [true] (@nil (option expr))
      [(18, ELit 2); (27, EVar 32%nat); (23, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47)]
      NoRegions [lf; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [false; true] (@nil (option expr))
      [(18, ELit 1); (27, EVar 32%nat); (23, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47)]
      NoRegions [lf; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; true] [RVal (EVar 34%nat)]
      [(18, ELit (2 ^ 64 - 5)); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 32)]
      NoRegions [lf; S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (first [eapply zc_cell_read4]; [eassumption | lia | first [reflexivity | lia]]).
    all: try rc_lf_close.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "           " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    rewrite EZ. regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; false] [RVal (EVar 34%nat)]
      [(18, ELit (2 ^ 64 - 5)); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 32)]
      NoRegions [lf; S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (first [eapply zc_cell_read4]; [eassumption | lia | first [reflexivity | lia]]).
    all: try rc_lf_neq.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "           " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace ((lf + ao) mod 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
    regs_out HR 1. keep_out Hfr.
  - symexF s6a_segs u2R_C 12%nat [false; false; true] (@nil (option expr))
      [(18, EVar 34%nat); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
      NoRegions [lf; S; ev] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ev =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2).
    replace (ev =? 1) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ev =? 2 ^ 64 - 5) with false by (symmetry; apply Z.eqb_neq; exact E5).
    regs_out HR 1. keep_out Hfr.
Qed.
---- end of the commented-out 1.3.1 text ---- *)
End FXG.
