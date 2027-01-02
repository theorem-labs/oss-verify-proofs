(** * ZReproQ6F — Q6 stage 2: the FIXED tables agree with canonical decode.

    OWNER: model-rt lane (zlib z-repro campaign, 2026-08-19; claimed in
    the window registry).  The keystone's final three-class form
    (settled with an earlier development run/an earlier development run: SYMBOL op&64=0, EOB op=96/val=0,
    EXCLUDED op&64<>0/op<>96) instantiated at the two inffixed.h literal
    tables — decided by one vm_compute each, then extracted to the
    consumer-shaped forall with the [In (codeword, sym) (code_table ...)]
    facts [Huff.hdecode_complete] eats.

    The codeword spelling is the agreed stream-order form:
    [write_bits (c_bits E) (idx mod 2^(c_bits E))] — replication across
    the 9-bit (resp. 5-bit) root is quotiented by the mod.  The pair
    correspondence is stated directly against [decode_lit_len]'s own
    arrays ([length_base]/[length_extra], [dist_base]/[dist_extra]), so
    the walk's LEN-arm agreement needs no further array bridging.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec InflateFast Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproQ6F () := KReplay.lz_vm "##-uK47Corelib4Init5Logic2eq01I!s@19Datatypes4list00!sF=prod!sF?bool!sF>3nat00K!tMA2K!tMA1K!tMA2!sFB1!tNB!sF=!u5$!sEB2I!w=;0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Huff:code_table!t,r;DeflateSpecAfixed_lit_lengthsC8!t;b9ZReproQ6F=zrf!t%$!u<$".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  Reflection plumbing.
   ========================================================================== *)

Fixpoint zr_blist_eqb (a b : list bool) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Bool.eqb x y && zr_blist_eqb a' b'
  | _, _ => false
  end.

Lemma zr_blist_eqb_eq : forall a b, zr_blist_eqb a b = true -> a = b.
Proof.
  induction a as [|x a' IH]; intros [|y b'] H; try discriminate;
    [reflexivity|].
  cbn in H. apply andb_prop in H as [Hx Hr].
  apply eqb_prop in Hx. f_equal; auto.
Qed.

Fixpoint zr_tbl_find (cw : list bool) (t : list (list bool * nat))
  : option nat :=
  match t with
  | [] => None
  | (c, s) :: t' => if zr_blist_eqb cw c then Some s else zr_tbl_find cw t'
  end.

Lemma zr_tbl_find_in : forall cw t s,
  zr_tbl_find cw t = Some s -> In (cw, s) t.
Proof.
  intros cw t; induction t as [|[c s0] t' IH]; intros s H; [discriminate|].
  cbn in H. destruct (zr_blist_eqb cw c) eqn:E.
  - injection H as <-. left. f_equal. symmetry. now apply zr_blist_eqb_eq.
  - right. now apply IH.
Qed.

(** The agreed stream-order codeword of the entry at [idx]. *)
Definition zr_cw (E : Code) (idx : Z) : list bool :=
  write_bits (Z.to_nat (c_bits E)) (idx mod 2 ^ c_bits E).

(* ==========================================================================
   1b. FAST-SHADOW hoist (fastshadow/ZReproQ6F, 2026-08-31).

   [code_table] is quadratic (its own COMPLEXITY note in Huff.v) and was
   recomputed at EVERY index inside [zr_lenfix_all]'s decision vm_compute —
   512 builds, PAID TWICE (tactic pass + Qed vm-cast recheck): the census's
   only two hot commands, 159.9 s + 158.8 s of the 320.8 s total.  Build the
   literal/length table ONCE as a literal constant, prove the checker
   pointwise equal to a literal-table twin, and decide the twin.  The
   distfix decision is sub-second (30-symbol table, 32 indices) and is left
   untouched.  NO existing statement, name, or definition changes;
   consumers see the identical lemmas.
   ========================================================================== *)

Definition zrf_lit_table : list (list bool * nat) :=
  Eval vm_compute in code_table fixed_lit_lengths 15%nat.

Lemma zrf_lit_table_eq : code_table fixed_lit_lengths 15%nat = zrf_lit_table.
Proof. ltac2:(KReplay.run1z (kr_t_ZReproQ6F ()) [] "#%FZp%1p%2p%3p%4p%5p%6p%7p%8g0000g000JS1!s-$jQ!s-$1JS11O1g001jS12O2S13O1S14g002IS15Q13g002iS16Q10Q11O1Q12Q15Q11g003IS17!s4%Q!s/'g003iS18!s='8!sF2!s/8g004IS19!t0$O3S1:O3S1;O3S1<O3S1=O3S1>O3S1?O3S1@O3g004iS1AO4!sk$3Q!tp6!t97!tfP8Q!ta-BO3S1CO3S1DO3S1EO3S1FO3S1GO3S1H!ta$5HS1IQ1AO1!tfw8Q!v6%JO3S1KO3S1LO3S1MO3S1NO3S1OO3Q1IQ!tQ'1S1P!tVz!v'$QO3S1RO3S1SO3S1TO3S1UO3S1V!tV&PO1S1W!tQn8Q!y'%XO3S1YO3S1ZO3S1[O3S1\!tC&WO1S1]!tCq!xe$^O3S1_O3S1`O3S1aO3S1b!tC&]O1S1c!tCq!xU$dO3S1eO3S1fO3S1gO3S1h!tC&cO1S1i!tCq!xB$jO3S1kO3S1lO3S1mO3S1n!tC&iO1S1o!tCe8Q!~9%pO3S1qO3S1rO3S1s!t5&oO1S1t!t5h!}e$uO3S1vO3S1wO3S1x!t5&tO1S1y!t5h!}G$zO3S1{O3S1|O3S1}!t5&yO1S1~!t5hRO3S20O3S21O3S22O3S23!t5&~O1S24!t5hXO3S25O3S26O3S27O3S28!t5%24O1S29!t5h^O3S2:O3S2;O3S2<O3S2=!t5&9O1S2>!t5hdO3S2?O3S2@O3S2AO3S2B!t5&>O1S2C!t5hjO3S2DO3S2EO3S2FO3S2G!t5&CO1S2H!t5J8!tG7=O3S2IO3S2JO3S2K!t#&HO1S2L!t#_!t{$MO3S2NO3S2!#9<%2LO1S2P!t#_LO3S2QO3S2!zt$S!t#&PO1S2T!t#_SO3S2UO3S2VO3S2W!t#&TO1S2X!t#_YO3S2!s'$ZO3S2[!t#&XO1S2\!t#__O3S2]O3S2!{Y$_!t#&\O1S2`!t#_eO3S2aO3S2bO3S2c!t#&`O1S2d!t#_kO3S2!t+$fO3S2g!t#&dO1S2h!t#_pO3S2iO3S2!|>$k!t#&hO1S2l!t#_uO3S2mO3S2nO3S2o!t#&lO1S2p!t#_zO3S2qO3S2rO3S2!#:B%2pO1S2t!t#^!#7n$!u,$vO3S2w!t#&tO1S2x!t#_5O3S2yO3S2!u2${!t#&xO1S2|!t#_:O3S2}O3S2~O3S30!t#&|O1S31!t#_?O3S32O3S33O3S34!t#%31O1S35!t#_DO3S36O3S37O3S3!#:c%35O1S39!t#V>O3S3:O3S3;!sq&9O1S3<!sqVFO3S3=O3S3>!sq&<O1S3?!sqVMO3S3@O3S3A!sq&?O1S3B!sqVTO3S3CO3S3D!sq&BO1S3E!sqVZO3S3!u\$!#;M%3EO1S3!#;MV`O3S3IO3S3J!sq&HO1S3K!sqVfO3S3LO3S3M!sq&KO1S3N!sqVlO3S3OO3S3P!sq&NO1S3Q!sqVqO3S3RO3S3!#;n%3QO1S3!#;nVvO3S3UO3S3!#NH%3TO1S3W!sqV{O3S3XO3S3Y!sq&WO1S3Z!sqU21O3S3[O3S3!#Ni%3ZO1S3]!sqV!~,$^O3S3!#<7%3]O1S3!#<7U2;O3S3aO3S3!#O2%3`O1S3c!sqV!}5$dO3S3e!sq&cO1S3f!sqVEO3S3gO3S3!#OS%3fO1S3i!sqS8Q2!|B$jO3S3!#<X%3iO1S3l!sqVMO3S3mO3S3!#Ot%3lO1S3o!sqVQO3S3pO3S3q!sq&oO1S3r!sqV!{O$sO3S3t!sq&rO1S3u!sqVYO3S3!|L$!#<y%3uO1S3x!sqV]O3S3yO3S3z!sq&xO1S3{!sqV!z\$|O3S3!#P^%3{O1S3~!sqVeO3S40O3S41!sq&~O1S42!sqViO3S43O3S4!#=B%42O1S45!sqVmO3S46O3S47!sq&5O1S48!sqVqO3S49O3S4:!sq&8O1S4;!sqVuO3S4<O3S4!#QH%4;O1S4>!sqVyO3S4?O3S4@!sq&>O1S4A!sqV}O3S4BO3S4C!sq&AO1S4D!sqU32O3S4EO3S4F!sq&DO1S4G!sqV!x'$HO3S4I!sq&GO1S4J!sqM!v<$!#R2%4JO1S4!#R2MGO3S4!#=c%4LO1S4!#=cMNO3S4!#RS%4NO1S4!#RSMUO3S4Q!sc&PO1S4R!scM[O3S4!#>+%4RO1S4!#>+MaO3S4U!sc&TO1S4V!scMgO3S4!#S=%4VO1S4!#S=M!}e$!#>M%4XO1S4!#>MMrO3S4!#S^%4ZO1S4!#S^MwO3S4]!sc&\O1S4^!scM|O3S4!#>n%4^O1S4!#>nL2!|:$a!sc&`O1S4b!scM7O3S4!#TH%4bO1S4!#THL2<O3S4!#?7%4dO1S4!#?7L2AO3S4!#Ti%4fO1S4!#TiL2FO3S4i!sc&hO1S4j!scA!~p+7Q2JO3S4!#?X%4jO1S4l!scM!}I$m!sc&lO1S4n!scMRO3S4!#US%4nO1S4p!scMVO3S4!#?y%4pO1S4r!scMZO3S4!#Ut%4rO1S4t!scM^O3S4u!sc&tO1S4v!scMbO3S4!#@B%4vO1S4x!scMfO3S4y!sc&xO1S4z!scMjO3S4!#V^%4zO1S4|!scMnO3S4!#@c%4|O1S4~!scMrO3S5!#W#%4~O1S51!scMvO3S52!sc%51O1S53!scMzO3S5!#A+%53O1S55!scM~O3S56!sc&5O1S57!scL33O3S5!#Wi%57O1S59!scM7O3S5!#AM%59O1S5;!scM:O3S5<O3S5=!sf$;O1S5>!sfM=O3S5?O3S5@!sf$>O1S5A!sfM@O3S5BO3S5C!sf$AO1S5D!sfMCO3S5EO3S5F!sf$DO1S5G!sfMFO3S5HO3S5I!sf$GO1S5J!sfMIO3S5KO3S5L!sf$JO1S5M!sfMLO3S5NO3S5O!sf$MO1S5P!sfMOO3S5QO3S5R!sf$PO1S5S!sfMRO!z:$T!sc$SO1S5U!scMU!sc%V!sc$UO1S5W!scMX!sc%X!sc$WO1S5Y!scM[!sc%Z!sc$YO1S5[!scM^!sc%\!sc$[O1S5]!scMa!sc%^!sc$]O1S5_!scMd!sc%`!sc$_O1S5a!scMg!sc%b!sc$aO1S5c!scMj!sc%d!sc$cO1S5e!scMm!sc%f!sc$eO1S5g!scMp!sc%h!sc$gO1S5i!scMs!sc%j!sc$iO1S5k!scMv!sc%l!sc$kO1S5m!scMy!sc%n!sc$mO1S5o!scM|!sc%p!sc$oO1S5q!scL40!sc%r!sc$qO1S5s!scM3!sc%t!sc$sO1S5u!scM6!sc%v!sc$uO1S5w!scM9!sc%x!sc$wO1S5y!scM<!sc%z!sc$yO1S5{!scM?!sc%|!sc${O1S5}!scMB!sc%~!sc$}O1S60!scME!sc$61Q1IQ60O1S62!scMH!sc%3!sc$2O1S64!scD@O3S65!sX$4O1S66!sXDHO3S67!sX$6O1S68!sXDOO3S69!sX$8O1S6:!sXDVO3S6;!sX$:O1S6<!sXD\O3S6=!sX$<O1S6!#?XDbO3S6?!sX$>O1S6@!sXDhO3S6A!sX$@O1S6B!sXDnO3S6C!sX$BO1S6!#?nDsO3S6E!sX$DO1S6F!sXDxO3S6G!sX$FO1S6H!sXD}O3S6I!sX$HO1S6!#@+C2!yn$K!sX$JO1S6L!sXD8O3S6M!sX$LO1S6N!sXD=O3S6O!sX$NO1S6!#@BC2BO3S6Q!sX$PO1S6R!sXDGO3S6S!sX$RO1S6!#Y=A8Q5!#`a%6TO1S6!#@XC5!#`E%6UO1S6V!sUD!#`%%6VO1S6!#@yC5!#_e%6WO1S6X!sUD!#_I%6XO1S6!#ABC5L!sU&YO1S6Z!sUD!#^H%6ZO1S6!#AcC5R!sU&[O1S6\!sUDT!sU&\O1S6!#B+C5!#tn%6]O1S6^!sUDX!sU&^O1S6!#BMC5Z!sU&_O1S6`!sUD!#te%6`O1S6!#BnC5^!sU&aO1S6b!sUD`!sU&bO1S6!#C7C5!#t\%6cO1S6d!sUDd!sU&dO1S6!#CXC5f!sU&eO1S6f!sUD!#tS%6fO1S6!#CyC5j!sU&gO1S6h!sUDl!sU&hO1S6!#DBC5!#tJ%6iO1S6!#]HC5p!sU&jO1S6!#DcC5r!sU&kO1S6!#]iC5!#tA%6lO1S6!#E+C5v!sU&mO1S6!#^2C5!$E]%6nO1S6!#EMC5!#t8%6oO1S6!#^SC5|!sU&pO1S6!#EnC5~!sU&qO1S6!#^tC6!#t/%6rO1S6!#F7C6!$Ez%6sO1S6!#_=C65!sU&tO1S6!#FXC6!#s~%6uO1S6!#_^C69!sU&vO1S6!#FyC6!$2G%6wO1S6!#`#C6!#::&xO1S6!#GBC6?!sU&yO1S6!#`HC6!$2>%6zO1S6!#GcC6!#:i&{O1S6!#`iC6E!sU&|O1S6!#H+C6!$25%6}O1S6!#a2C6!#;@&~O1S7!#HMC6!#sU%70O1S7!#aSC6!#sG%71O1S7!#HnC6!#;o%72O1S7!#atC6!#s'%73O1S7!#I7C6!#ru%74O1S7!#b=J8Q2KO3S7!#b=%75O1S77!scMOO3S7!#b=%77O1S79!scMSO3S7!#b=%79O1S7;!scMWO3S7<!sc&;O1S7=!scM[O3S7!$;I%7=O1S7?!scM_O3S7!#Cf%7?O1S7A!scMcO3S7!$Op%7AO1S7C!scMgO3S7!$;j%7CO1S7E!scMkO!#5h%7EO1S7F!s`Mo!s`+FO1S7G!s`Ms!s`+GO1S7H!s`Mw!s`+HO1S7I!s`M{!s`+IO1S7!#eHJ8Q30!s`+JO1S7K!s`M4!s`+KO1S7L!s`M8!s`+LO1S7M!s`M;!s`+MO1S7N!s`M>!s`+NO1S7O!s`MA!s`+OO1S7P!s`MD!s`+PO1S7Q!s`MG!s`+QO1S7R!s`MJ!s`+RO1S7S!s`MM!s`+SO1S7T!s`MP!s`+TO1S7U!s`MS!s`+UO1S7V!s`MV!s`+VO1S7W!s`MY!s`+WO1S7X!s`M\!s`+XO1S7Y!s`M_!s`+YO1S7Z!s`Mb!s`+ZO1S7[!s`Me!s`+[O1S7\!s`Mh!s`+\O1S7]!s`M!#6n+]O1S7^!s`Mn!s`+^O1S7_!s`Mq!s`+_O1S7`!s`Mt!s`+`O1S7a!s`M!#7P+aO1S7b!s`Mz!s`+bO1S7c!s`M}!s`+cO1S7d!s`L41!s`+dO1S7e!s`M!#82+eO1S7f!s`M7!s`+fO1S7g!s`M:!s`+gO1S7h!s`M=!s`+hO1S7i!s`M@!s`+iO1S7j!s`MC!s`+jO1S7k!s`MF!s`+kO1S7l!s`MI!s`+lO1S7m!s`MK!s`+mO1S7n!s`M!#8l+nO1S7o!s`MO!s`+oO1S7p!s`MQ!s`+pO1S7q!s`M!#9N+qO1S7r!s`MU!s`+rO1S7s!s`MW!s`+sO1S7t!s`M!#:0+tO1S7u!s`M[!s`+uO1S7v!s`M]!s`+vO1S7w!s`M!#:j+wO1S7x!s`Ma!s`+xO1S7y!s`Mc!s`+yO1S7z!s`M!#;L+zO1S7{!s`Mg!s`+{O1S7|!s`Mi!s`+|O1S7!#U7:4k!sJ$}O1S7!#U+:4m!sJ$~O1S8!#Ty:4oQ1IQ80O1S8!#Tn:4q!sJ$1O1S8!#Tc:4s!sJ$2O1S8!#TX:4u!sJ$3O1S8!#TM:4w!sJ$4O1S8!#TB:4y!sJ$5O1S8!#vt:4{!sJ$6O1S8!#TM:4}!sJ$7O1S8!#w2:50!sJ$8O1S8!#TX:52!sJ$9O1S8!#wH:54!sJ$:O1S8!#Tc:56!sJ$;O1S8!#w^:58!sJ$<O1S8!#Tn:5:!sJ$=O1S8!#wt:5<!sJ$>O1S8!#Ty:5?!sJ$?O1S8!#x2:5B!sJ$@O1S8!#U+:5E!sJ$AO1S8!#xH:5H!sJ$BO1S8!#U7:5K!sJ$CO1S8!#x^:5N!sJ$DO1S8!#UB:5Q!sJ$EO1S8!#U+:7!wR%FO1S8!#Tn:7!wR%GO1S8!#TX:7!wR%HO1S8!#TB:7!wR%IO1S8!#T+:7>!sJ$JO1S8!#Sn:7@!sJ$KO1S8!#SX:7!wv%LO1S8!#SB:7D!sJ$M!%;&$9Q13O1O3!s$~!s$~!s$~!s$~!s$~!s$~!s$@2g005gQ14g006Ag007`Q2H!s=$9MO3do").
Qed.

Lemma zrf_forallb_ext : forall (A : Type) (f g : A -> bool) (l : list A),
  (forall a, f a = g a) -> forallb f l = forallb g l.
Proof.
  intros A f g l H; induction l as [|x l IH]; cbn [forallb];
    [reflexivity | now rewrite H, IH].
Qed.

(* ==========================================================================
   2.  The checkers, in the final three-class form.
   ========================================================================== *)

Definition zr_len_pair_ok (E : Code) (sym : nat) : bool :=
  if (sym <? 256)%nat then (c_op E =? 0) && (c_val E =? Z.of_nat sym)
  else if (sym =? 256)%nat then false  (* EOB belongs to the op-96 class *)
  else match nth_error length_base (sym - 257)%nat,
             nth_error length_extra (sym - 257)%nat with
       | Some b0, Some e0 =>
           (c_val E =? Z.of_nat b0) && (c_op E =? 16 + Z.of_nat e0)
       | _, _ => false
       end.

Definition zr_lenfix_ok_at (i : nat) : bool :=
  let idx := Z.of_nat i in
  let E := lenfix idx in
  if Z.land (c_op E) 64 =? 0 then
    (1 <=? c_bits E) && (c_bits E <=? 9)
    && match zr_tbl_find (zr_cw E idx)
               (code_table fixed_lit_lengths 15%nat) with
       | Some sym => zr_len_pair_ok E sym
       | None => false
       end
  else if (c_op E =? 96) && (c_val E =? 0) then
    (1 <=? c_bits E) && (c_bits E <=? 9)
    && match zr_tbl_find (zr_cw E idx)
               (code_table fixed_lit_lengths 15%nat) with
       | Some sym => (sym =? 256)%nat
       | None => false
       end
  else true.

Definition zr_dist_pair_ok (E : Code) (sym : nat) : bool :=
  match nth_error dist_base sym, nth_error dist_extra sym with
  | Some b0, Some e0 =>
      (c_val E =? Z.of_nat b0) && (c_op E =? 16 + Z.of_nat e0)
  | _, _ => false
  end.

Definition zr_distfix_ok_at (i : nat) : bool :=
  let idx := Z.of_nat i in
  let E := distfix idx in
  if Z.land (c_op E) 64 =? 0 then
    (1 <=? c_bits E) && (c_bits E <=? 5)
    && match zr_tbl_find (zr_cw E idx)
               (code_table fixed_dist_lengths 15%nat) with
       | Some sym => zr_dist_pair_ok E sym
       | None => false
       end
  else true.  (* distfix has no EOB class; its two op-64 slots are excluded *)

(* FAST-SHADOW twin (lenfix only — the census's two hot commands both live in
   [zr_lenfix_all]; the distfix decision is sub-second and stays untouched):
   byte-identical body except the two [code_table fixed_lit_lengths 15]
   occurrences are the hoisted literal constant. *)
Definition zrf_lenfix_ok_at (i : nat) : bool :=
  let idx := Z.of_nat i in
  let E := lenfix idx in
  if Z.land (c_op E) 64 =? 0 then
    (1 <=? c_bits E) && (c_bits E <=? 9)
    && match zr_tbl_find (zr_cw E idx) zrf_lit_table with
       | Some sym => zr_len_pair_ok E sym
       | None => false
       end
  else if (c_op E =? 96) && (c_val E =? 0) then
    (1 <=? c_bits E) && (c_bits E <=? 9)
    && match zr_tbl_find (zr_cw E idx) zrf_lit_table with
       | Some sym => (sym =? 256)%nat
       | None => false
       end
  else true.

Lemma zrf_lenfix_ok_at_eq : forall i, zr_lenfix_ok_at i = zrf_lenfix_ok_at i.
Proof.
  intro i. unfold zr_lenfix_ok_at, zrf_lenfix_ok_at. cbv zeta.
  now rewrite zrf_lit_table_eq.
Qed.

(** THE two decisions. *)
Lemma zr_lenfix_all : forallb zr_lenfix_ok_at (seq 0 512) = true.
Proof.
  transitivity (forallb zrf_lenfix_ok_at (seq 0 512)).
  - exact (zrf_forallb_ext nat zr_lenfix_ok_at zrf_lenfix_ok_at
             (seq 0 512) zrf_lenfix_ok_at_eq).
  - vm_compute. reflexivity.
Qed.

Lemma zr_distfix_all : forallb zr_distfix_ok_at (seq 0 32) = true.
Proof. vm_compute. reflexivity. Qed.

(* ==========================================================================
   3.  Consumer-shaped extraction.
   ========================================================================== *)

Lemma zr_lenfix_canon : forall idx,
  0 <= idx < 512 ->
  (Z.land (c_op (lenfix idx)) 64 = 0 ->
     1 <= c_bits (lenfix idx) <= 9
     /\ exists sym,
          In (zr_cw (lenfix idx) idx, sym)
             (code_table fixed_lit_lengths 15%nat)
          /\ zr_len_pair_ok (lenfix idx) sym = true)
  /\ (c_op (lenfix idx) = 96 ->
     c_val (lenfix idx) = 0
     /\ 1 <= c_bits (lenfix idx) <= 9
     /\ In (zr_cw (lenfix idx) idx, 256%nat)
           (code_table fixed_lit_lengths 15%nat)).
Proof.
  intros idx Hidx.
  pose proof (proj1 (forallb_forall zr_lenfix_ok_at (seq 0 512))
                zr_lenfix_all (Z.to_nat idx)) as HF.
  rewrite in_seq in HF.
  specialize (HF ltac:(lia)).
  unfold zr_lenfix_ok_at in HF. cbv zeta in HF.
  rewrite Z2Nat.id in HF by lia.
  split.
  - intro Hop. rewrite (proj2 (Z.eqb_eq _ _) Hop) in HF.
    apply andb_prop in HF as [HB HT].
    apply andb_prop in HB as [HB1 HB2].
    apply Z.leb_le in HB1. apply Z.leb_le in HB2.
    split; [lia|].
    destruct (zr_tbl_find (zr_cw (lenfix idx) idx)
                (code_table fixed_lit_lengths 15%nat)) as [sym|] eqn:EF;
      [|discriminate].
    exists sym. split; [now apply zr_tbl_find_in | exact HT].
  - intro Hop.
    (* val = 0 first, by its own reflection pass *)
    assert (HV : c_val (lenfix idx) = 0).
    { assert (HD : forallb (fun i =>
                if c_op (lenfix (Z.of_nat i)) =? 96
                then c_val (lenfix (Z.of_nat i)) =? 0 else true)
                (seq 0 512) = true) by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ (seq 0 512)) HD (Z.to_nat idx))
        as HD1.
      rewrite in_seq in HD1. specialize (HD1 ltac:(lia)).
      rewrite Z2Nat.id in HD1 by lia.
      rewrite (proj2 (Z.eqb_eq _ _) Hop) in HD1.
      now apply Z.eqb_eq. }
    assert (H64 : (Z.land (c_op (lenfix idx)) 64 =? 0) = false)
      by (rewrite Hop; reflexivity).
    rewrite H64 in HF. cbv beta iota in HF.
    rewrite Hop, HV in HF.
    change ((96 =? 96) && (0 =? 0)) with true in HF.
    cbv beta iota in HF.
    apply andb_prop in HF as [HB HT].
    apply andb_prop in HB as [HB1 HB2].
    apply Z.leb_le in HB1. apply Z.leb_le in HB2.
    split; [exact HV|]. split; [lia|].
    destruct (zr_tbl_find (zr_cw (lenfix idx) idx)
                (code_table fixed_lit_lengths 15%nat)) as [sym|] eqn:EF;
      [|discriminate].
    apply Nat.eqb_eq in HT. subst sym.
    now apply zr_tbl_find_in.
Qed.

Lemma zr_distfix_canon : forall idx,
  0 <= idx < 32 ->
  Z.land (c_op (distfix idx)) 64 = 0 ->
  1 <= c_bits (distfix idx) <= 5
  /\ exists sym,
       In (zr_cw (distfix idx) idx, sym)
          (code_table fixed_dist_lengths 15%nat)
       /\ zr_dist_pair_ok (distfix idx) sym = true.
Proof.
  intros idx Hidx Hop.
  pose proof (proj1 (forallb_forall zr_distfix_ok_at (seq 0 32))
                zr_distfix_all (Z.to_nat idx)) as HF.
  rewrite in_seq in HF.
  specialize (HF ltac:(lia)).
  unfold zr_distfix_ok_at in HF. cbv zeta in HF.
  rewrite Z2Nat.id in HF by lia.
  rewrite (proj2 (Z.eqb_eq _ _) Hop) in HF.
  apply andb_prop in HF as [HB HT].
  apply andb_prop in HB as [HB1 HB2].
  apply Z.leb_le in HB1. apply Z.leb_le in HB2.
  split; [lia|].
  destruct (zr_tbl_find (zr_cw (distfix idx) idx)
              (code_table fixed_dist_lengths 15%nat)) as [sym|] eqn:EF;
    [|discriminate].
  exists sym. split; [now apply zr_tbl_find_in | exact HT].
Qed.

Print Assumptions zr_lenfix_canon.
Print Assumptions zr_distfix_canon.
